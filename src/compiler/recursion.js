// L033-recursion: the recursion compile stage (DESIGN.md "Compile stages"). A graph is built over rule
// definitions: a data reference depends on every document rule it may read (an ancestor, the rule itself or a
// document under it), and a call depends on the function definitions it targets. Dynamic reference segments are
// narrowed by values the rule itself makes known; a cycle through a segment that is still dynamic is reported as
// "may be recursive", with the reference and the values that would close the cycle, as OPA v1.23.0 reports it.

import { children } from '../core/ast-walk.js';
import { onStageError } from '../core/compile.js';
import { CODES, compileErrors } from '../core/errors.js';
import { defineStage } from '../core/registry.js';
import { refPathText, textOf } from '../core/text.js';
import { arrayOf, equal, objectOf, setOf } from '../core/value.js';

const isNode = (v) => v !== null && typeof v === 'object' && typeof v.kind === 'string';
const display = (name) => (name.startsWith('_$') ? '_' : name);
const scalar = (value) => ({ kind: 'Scalar', value, text: textOf(value) });

function ground(term) {
  if (!isNode(term)) return undefined;
  if (term.kind === 'Scalar') return term.value;
  if (term.kind === 'ArrayTerm' || term.kind === 'SetTerm') {
    const items = term.items.map(ground);
    if (items.includes(undefined)) return undefined;
    return term.kind === 'ArrayTerm' ? arrayOf(items) : setOf(items);
  }
  if (term.kind === 'ObjectTerm') {
    const pairs = term.entries.map(([k, v]) => [ground(k), ground(v)]);
    return pairs.some(([k, v]) => k === undefined || v === undefined) ? undefined : objectOf(pairs);
  }
  return undefined;
}

function termText(term) {
  if (term.kind === 'Var') return display(term.name);
  if (term.kind === 'Ref' && term.head.kind === 'Var') {
    let out = display(term.head.name);
    for (const seg of term.path) {
      const v = ground(seg);
      out += typeof v === 'string' && /^[a-zA-Z_][a-zA-Z0-9_]*$/.test(v) && refPathText([v]) === `data.${v}`
        ? `.${v}` : `[${termText(seg)}]`;
    }
    return out;
  }
  const v = ground(term);
  return v === undefined ? term.text : textOf(v);
}

// The values a term may take when the rule makes them known, or null. A list keeps the text it came from.
function knownOf(term, known) {
  const v = ground(term);
  if (v !== undefined) return { values: [v], from: null };
  if (term.kind === 'Var') return known.get(term.name) ?? null;
  return null;
}

function elements(term) {
  if (term?.kind === 'ArrayTerm' || term?.kind === 'SetTerm') {
    const values = term.items.map(ground);
    return values.includes(undefined) ? null : { values, from: textOf(ground(term)) };
  }
  if (term?.kind === 'ObjectTerm') {
    const values = term.entries.map(([, v]) => ground(v));
    return values.includes(undefined) ? null : { values, from: null };
  }
  return null;
}

function bindKnown(known, name, entry) {
  if (entry === null || known.get(name) === null) {
    if (entry === null) known.set(name, null);
    return;
  }
  const old = known.get(name);
  if (old === undefined) known.set(name, entry);
  else known.set(name, { values: old.values.filter((v) => entry.values.some((w) => equal(v, w))), from: old.from ?? entry.from });
}

function patternKnown(known, pattern, term) {
  if (pattern?.kind === 'Var') {
    let entry = knownOf(term, known);
    if (entry === null && term?.kind === 'Ref' && term.path.length === 1) entry = elements(term.head);
    bindKnown(known, pattern.name, entry);
  } else if (pattern?.kind === 'ArrayTerm' && term?.kind === 'ArrayTerm') {
    pattern.items.forEach((item, i) => patternKnown(known, item, term.items[i]));
  }
}

function collectKnown(rule) {
  const known = new Map();
  const visit = (node) => {
    if (!isNode(node)) return;
    if (node.kind === 'SomeIn') {
      if (node.value.kind === 'Var') bindKnown(known, node.value.name, elements(node.domain));
      if (node.key?.kind === 'Var' && node.domain.kind === 'ObjectTerm') {
        const values = node.domain.entries.map(([k]) => ground(k));
        bindKnown(known, node.key.name, values.includes(undefined) ? null : { values, from: null });
      }
    }
    if (node.kind === 'Call' && node.target?.kind === 'builtin') {
      const [a, b, c] = node.args;
      if (['assign', 'eq'].includes(node.target.name)) {
        patternKnown(known, a, b);
        if (a.kind !== 'Var') patternKnown(known, b, a);
      } else if (node.target.name === 'internal.member_2' && a.kind === 'Var') bindKnown(known, a.name, elements(b));
      else if (node.target.name === 'internal.member_3' && b.kind === 'Var') bindKnown(known, b.name, elements(c));
    }
    children(node).forEach(visit);
  };
  for (let r = rule; r; r = r.else) [...(r.body ?? [])].forEach(visit);
  return known;
}

function ruleNodes(program) {
  const sets = new Map();
  const walkTree = (node) => {
    if (node.rules) for (const r of [...node.rules.rules, node.rules.default].filter(Boolean)) sets.set(r, node.rules);
    [...node.children.values()].forEach(walkTree);
  };
  if (program.tree) walkTree(program.tree);
  const file = (i) => `module-${i}.rego`;
  const order = program.modules.map((_, i) => i).sort((a, b) => (file(a) < file(b) ? -1 : 1));
  const nodes = [];
  for (const i of order) {
    const mod = program.modules[i];
    for (const rule of mod.rules) {
      const set = sets.get(rule);
      if (!set) continue;
      const pattern = [...mod.package.path, scalar(rule.ref.head.name), ...rule.ref.path];
      nodes.push({ rule, set, pattern, label: termText({ kind: 'Ref', head: { kind: 'Var', name: 'data' }, path: pattern }), edges: [] });
    }
  }
  return nodes;
}

function matchEdge(segments, node, known, ref) {
  const conditions = [];
  let dynamic = false;
  for (let i = 0; i < Math.min(segments.length, node.pattern.length); i += 1) {
    const mine = knownOf(segments[i], known);
    const theirs = knownOf(node.pattern[i], new Map());
    if (mine && theirs && !mine.values.some((v) => theirs.values.some((w) => equal(v, w)))) return null;
    const sameVar = segments[i].kind === 'Var' && node.pattern[i].kind === 'Var'
      && segments[i].name === node.pattern[i].name;
    if (ground(segments[i]) === undefined && !sameVar) {
      dynamic = true;
      if (theirs) {
        conditions.push({
          term: termText(segments[i]),
          value: theirs.values[0],
          from: mine?.values.length > 1 ? mine.from : null,
          name: segments[i].kind === 'Var' ? display(segments[i].name) : null,
        });
      }
    } else if (!theirs) dynamic = true;
  }
  return { to: node, ref, conditions, dynamic };
}

function addEdge(from, edge) {
  if (!edge) return;
  const old = from.edges.findIndex((e) => e.to === edge.to);
  if (old === -1) from.edges.push(edge);
  else if (from.edges[old].dynamic && !edge.dynamic) from.edges[old] = edge;
}

function covered(segments, targets) {
  return targets.some((t) => t.length <= segments.length
    && t.every((seg, i) => ground(seg) !== undefined && equal(ground(seg), ground(segments[i]))));
}

function collectRefs(node, nodes) {
  const known = collectKnown(node.rule);
  const visit = (term, targets = []) => {
    if (!isNode(term)) return;
    if (Array.isArray(term.with) && term.with.length > 0) {
      term.with.forEach((m) => visit(m.value, targets));
      const mine = term.with.filter((m) => m.target.head?.name === 'data').map((m) => m.target.path);
      const { with: _with, ...rest } = term;
      Object.values(rest).flatMap((v) => (Array.isArray(v) ? v : [v])).forEach((v) => visit(v, [...targets, ...mine]));
      return;
    }
    if (term.kind === 'Call') {
      if (term.target?.kind === 'function') {
        for (const to of nodes.filter((n) => n.set.kind === 'function')) {
          addEdge(node, matchEdge(term.target.path.map(scalar), to, known, refPathText(term.target.path)));
        }
      }
      term.args.forEach((a) => visit(a, targets));
      return;
    }
    if (term.kind === 'Ref' && term.head.kind === 'Var' && term.head.name === 'data') {
      if (!covered(term.path, targets)) {
        for (const to of nodes.filter((n) => n.set.kind !== 'function')) {
          addEdge(node, matchEdge(term.path, to, known, termText(term)));
        }
      }
      term.path.forEach((seg) => visit(seg, targets));
      return;
    }
    children(term).forEach((c) => visit(c, targets));
  };
  for (let r = node.rule; r; r = r.else) {
    [...r.ref.path, ...(r.args ?? []), r.key, r.value, ...(r.body ?? [])].filter(Boolean).forEach((t) => visit(t));
  }
}

function cycleMessage(cycle, edges, start) {
  const rotated = cycle.map((_, i) => cycle[(start + i) % cycle.length]);
  const mine = edges.map((_, i) => edges[(start + i) % edges.length]);
  const chain = [...rotated, rotated[0]].map((n) => n.label).join(' -> ');
  const dynamic = mine.filter((e) => e.dynamic);
  if (dynamic.length === 0) return `rule ${rotated[0].label} is recursive: ${chain}`;
  const cause = mine[mine.length - 1].dynamic ? mine[mine.length - 1] : dynamic[0];
  const conds = cause.conditions.map((c) => `${c.term} is ${textOf(c.value)}${c.from && c.name ? ` (${c.name} is one of ${c.from})` : ''}`);
  const why = conds.length > 0 ? ` if ${conds.join(' and ')}` : '';
  return `rule ${rotated[0].label} may be recursive: ${chain} (${cause.ref} refers to ${cause.to.label}${why})`;
}

/** checkRecursion(program): the `recursion` stage: every cycle of the rule graph reported. */
export function checkRecursion(program) {
  if (!program.tree) return;
  const nodes = ruleNodes(program);
  nodes.forEach((n) => collectRefs(n, nodes));
  const state = new Map();
  const reported = new Set();
  const errors = [];
  const stack = [];
  const via = [];
  const visit = (node) => {
    state.set(node, 'open');
    stack.push(node);
    for (const edge of node.edges) {
      if (state.get(edge.to) === 'open') {
        const at = stack.indexOf(edge.to);
        const cycle = stack.slice(at);
        const edges = [...via.slice(at), edge];
        for (let i = cycle.length - 1; i >= 0; i -= 1) {
          if (reported.has(cycle[i])) continue;
          reported.add(cycle[i]);
          errors.push({ code: CODES.recursion, message: cycleMessage(cycle, edges, i) });
        }
      } else if (!state.has(edge.to)) {
        via.push(edge);
        visit(edge.to);
        via.pop();
      }
    }
    stack.pop();
    state.set(node, 'done');
  };
  nodes.forEach((n) => { if (!state.has(n)) visit(n); });
  if (errors.length > 0) throw compileErrors(errors);
}

defineStage('recursion', checkRecursion);

// The modules stage carries a reduced recursion refusal from before this leaf landed. OPA judges recursion in
// its own stage, after locals, declarations, conflicts, functions and safety, so that refusal is set aside and
// the stage above makes the judgement with the finished program.
onStageError((stage, error, program) => stage === 'modules'
  && error?.code === CODES.recursion && program.tree !== null && program.tree !== undefined);
