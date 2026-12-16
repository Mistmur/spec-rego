// L033-recursion: the recursion compile stage (DESIGN.md "Compile stages"). Every rule and
// else clause is a node of a dependency graph built from the data refs of its body and head,
// dynamic segments narrowed by what the body makes known ahead of them; a node that reaches
// itself is recursive, or may be when only a dynamic ref closes the cycle, with the cause
// OPA names. Adapted from Open Policy Agent v1.23.0 (v1/ast/compile.go and v1/util/graph.go),
// Copyright The OPA Authors, licensed under the Apache License, Version 2.0 (see NOTICE.md);
// changed to this program's AST. The helpers beside this file hold the rewrites OPA runs
// before its graph (locals.js, normalize.js), the graph itself (graph.js) and the cause of a
// dynamic cycle (cause.js).

import { onStageError } from '../core/compile.js';
import { CODES, compileErrors } from '../core/errors.js';
import { defineStage } from '../core/registry.js';
import { compareStrings } from '../core/value.js';
import { dynamicCause, dynamicCauseOf, label } from './recursion/cause.js';
import { buildGraph } from './recursion/graph.js';
import { renameChain, ruleNodes } from './recursion/locals.js';
import { expandNode } from './recursion/normalize.js';

const byLocation = (a, b) => compareStrings(a.file, b.file) || a.line - b.line || a.seq - b.seq;

// A depth-first path from `start` back to itself over the edges `keep` allows, or null.
// OPA reads its edges from a map; here they go in location order, so a choice is steady.
function selfPath(start, keep) {
  const visited = new Set();
  const dfs = (u) => {
    if (visited.has(u)) return null;
    visited.add(u);
    for (const v of [...u.edges].filter((n) => keep(u, n)).sort(byLocation)) {
      if (v === start) return [u, start];
      const path = dfs(v);
      if (path !== null) return [u, ...path];
    }
    return null;
  };
  return dfs(start);
}

function messageOf(node) {
  let path = selfPath(node, () => true);
  if (path === null) return null;
  let kind = 'is recursive';
  let cause = '';
  if (path.some((n, i) => i > 0 && dynamicCauseOf(path[i - 1], n) !== null)) {
    // The first search may have found a dynamic cycle ahead of a static one.
    const statik = selfPath(node, (u, v) => dynamicCauseOf(u, v) === null);
    if (statik !== null) path = statik;
    else {
      kind = 'may be recursive';
      cause = dynamicCause(path);
    }
  }
  return `rule ${label(node)} ${kind}: ${path.map(label).join(' -> ')}${cause}`;
}

/** checkRecursion(program): the `recursion` stage: every rule that reaches itself reported. */
export function checkRecursion(program) {
  if (program.tree === null || program.tree === undefined) return;
  const { nodes, fresh } = ruleNodes(program);
  const chains = nodes.filter((n) => n.chain.length > 0).map((n) => n.chain);
  chains.forEach((chain) => renameChain(chain, fresh));
  for (const chain of chains) {
    chain.forEach((node, i) => {
      if (i > 0) node.args = chain[0].args;
      expandNode(node, fresh, i === 0);
    });
  }
  buildGraph(nodes, program.modules.map((m) => m.package.path.map((s) => s.value)));
  const errors = nodes
    .map((node) => ({ node, message: messageOf(node) }))
    .filter((e) => e.message !== null)
    .sort((a, b) => byLocation(a.node, b.node) || compareStrings(a.message, b.message))
    .map((e) => ({ code: CODES.recursion, message: e.message }));
  if (errors.length > 0) throw compileErrors(errors);
}

defineStage('recursion', checkRecursion);

// The modules stage carries a reduced recursion refusal from before this leaf landed, one
// family of its checks and nothing else in the error. OPA judges recursion in its own stage,
// after locals, declarations, conflicts, functions and safety, so that refusal is set aside
// and the stage above makes the judgement with the finished program.
onStageError((stage, error, program) => stage === 'modules'
  && program.tree !== null && program.tree !== undefined
  && Array.isArray(error?.errors) && error.errors.length > 0
  && error.errors.every((e) => e.code === CODES.recursion));
