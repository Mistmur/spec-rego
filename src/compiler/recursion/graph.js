// The dependency graph: the rule tree, the rules a dynamic ref may select, the values a body
// makes known ahead of a ref, and which edges no ref selects outright. Adapted from Open
// Policy Agent v1.23.0 (v1/ast/compile.go: GetRulesDynamicWithOpts, NewGraph and the narrowing
// under it), Copyright The OPA Authors, licensed under the Apache License, Version 2.0 (see
// NOTICE.md); changed to this program's AST, with map orders made deterministic.

import { compare, equal, isNumber, keyOf } from '../../core/value.js';
import { builtinOf, constantOf, getMember, membersOf, walkRefs, walkVars } from './terms.js';

const MAX_EXPANSION = 64;
const childKey = (v) => (isNumber(v) ? `n:${v.text}` : keyOf(v));

function ruleTree(nodes, packages) {
  const root = { key: null, children: new Map(), values: [] };
  const insert = (path, node) => {
    let at = root;
    for (const key of path) {
      if (!at.children.has(childKey(key))) at.children.set(childKey(key), { key, children: new Map(), values: [] });
      at = at.children.get(childKey(key));
    }
    if (node !== null) at.values.push(node);
  };
  packages.forEach((path) => insert(path, null));
  for (const node of nodes.filter((n) => n.chain.length > 0)) {
    const ground = [];
    for (const seg of node.refPath) {
      const v = constantOf(seg);
      if (v === undefined) break;
      ground.push(v);
    }
    insert(ground, node);
  }
  return root;
}

function mayIntersect(a, b, from) {
  for (let i = from; i < Math.min(a.length, b.length); i += 1) {
    const [x, y] = [constantOf(a[i]), constantOf(b[i])];
    if (x !== undefined && y !== undefined && !equal(x, y)) return false;
  }
  return true;
}

// The rules a data ref could refer to: a constant segment takes the one child, a dynamic one
// every child, the end of the ref everything below, and a rule met on the way only when the
// rest of its ref could still intersect the ref.
function rulesDynamic(root, ref) {
  const set = new Set();
  const intersecting = (values, i) => values.forEach((n) => { if (mayIntersect(n.refPath, ref, i)) set.add(n); });
  const below = (node) => {
    node.values.forEach((n) => set.add(n));
    [...node.children.values()].sort((a, b) => compare(a.key, b.key)).forEach(below);
  };
  const walk = (node, i) => {
    if (i >= ref.length) {
      below(node);
      return;
    }
    const v = constantOf(ref[i]);
    if (v !== undefined) {
      const child = node.children.get(childKey(v));
      if (child !== undefined) {
        intersecting(child.values, i + 1);
        walk(child, i + 1);
      }
      return;
    }
    for (const child of [...node.children.values()].sort((a, b) => compare(a.key, b.key))) {
      intersecting(child.values, i + 1);
      walk(child, i + 1);
    }
  };
  walk(root, 0);
  return [...set];
}

function termValues(term, known) {
  if (term.kind === 'Var') return known.get(term.name) ?? null;
  if (term.kind === 'Ref') {
    let values = termValues(term.head, known);
    if (values === null) return null;
    for (const seg of term.path) {
      const v = constantOf(seg);
      const next = [];
      for (const value of values) {
        if (v !== undefined) {
          const member = getMember(value, v);
          if (member !== undefined) next.push(member);
        } else {
          const members = membersOf(value);
          if (members === null) return null;
          next.push(...members);
        }
      }
      if (next.length > MAX_EXPANSION) return null;
      values = next;
    }
    return values;
  }
  const v = constantOf(term);
  return v === undefined ? null : [v];
}

// The variables a body binds to finite constant values, in body order: top-level equalities
// only, the first binding per variable, and only what is already known ahead of it.
function orderedBindings(body) {
  const bindings = [];
  const known = new Map();
  body.forEach((literal, index) => {
    if (builtinOf(literal) !== 'eq' || literal.negated || (literal.with ?? []).length > 0) return;
    const [a, b] = literal.term.args;
    for (const [v, term] of [[a, b], [b, a]]) {
      if (v?.kind !== 'Var') continue;
      const values = termValues(term, known);
      if (values === null) continue;
      if (!known.has(v.name)) {
        known.set(v.name, values);
        bindings.push({ index, name: v.name, values });
      }
      break;
    }
  });
  return bindings;
}

const knownBefore = (bindings, index) => new Map(
  bindings.filter((b) => b.index < index).map((b) => [b.name, b.values]),
);

// The variables that may have a value at a body index: the head's (arguments, key and value,
// not its ref segments) and those of the literals ahead of it.
function varsBefore(node, index) {
  const vars = new Set([node.name]);
  [...(node.args ?? []), node.key, node.value].forEach((t) => walkVars(t, vars));
  node.body.slice(0, index).forEach((l) => walkVars(l, vars));
  return vars;
}

/**
 * Whether `ref` selects `target` whatever its dynamic terms hold: a variable not in `bound`
 * that occurs once enumerates like a wildcard, and the target's own dynamic segments match
 * anything. `positions`, when given, collects the terms that must equal the target's.
 */
export function refSelectsRule(ref, target, bound, positions = null) {
  let statik = true;
  for (let i = 0; i < Math.min(ref.length, target.refPath.length); i += 1) {
    const theirs = constantOf(target.refPath[i]);
    if (theirs === undefined) continue;
    const seg = ref[i];
    if (seg.kind === 'Var' && !bound.has(seg.name)
      && ref.filter((t) => t.kind === 'Var' && t.name === seg.name).length === 1) continue;
    const mine = constantOf(seg);
    if (mine !== undefined) {
      if (!equal(mine, theirs)) return false;
      continue;
    }
    if (positions === null) return false;
    statik = false;
    positions.push(i);
  }
  return statik;
}

function expandRefVars(ref, known) {
  let expanded = [ref];
  for (let i = 0; i < ref.length; i += 1) {
    if (constantOf(ref[i]) !== undefined) continue;
    const values = termValues(ref[i], known);
    if (values === null || values.length === 0 || expanded.length * values.length > MAX_EXPANSION) continue;
    expanded = expanded.flatMap((prefix) => values.map((v) => {
      const copy = [...prefix];
      copy[i] = { kind: 'Scalar', value: v, text: '' };
      return copy;
    }));
  }
  return expanded;
}

function addDynamic(node, deps) {
  const statik = new Set(deps.filter((d) => d.statik).map((d) => d.rule));
  for (const dep of deps) {
    if (statik.has(dep.rule)) continue;
    const last = node.dynamicRefs.at(-1);
    if (last === undefined || last.srcRef !== dep.srcRef) {
      node.dynamicRefs.push({ srcRef: dep.srcRef, ref: dep.src, sel: dep.sel, at: dep.at, bound: dep.bound, rules: [] });
    }
    node.dynamicRefs.at(-1).rules.push(dep.rule);
  }
}

function dependencies(node, root) {
  const deps = [];
  let bindings = null;
  const caches = { known: [-1, new Map()], bound: [-1, new Set()] };
  const cached = (which, at, make) => {
    if (caches[which][0] !== at) caches[which] = [at, make()];
    return caches[which][1];
  };
  const visit = (ref, at) => {
    if (ref.head.kind !== 'Var' || ref.head.name !== 'data') return;
    const src = ref.path;
    const hasVar = src.some((seg) => constantOf(seg) === undefined);
    const bound = hasVar ? cached('bound', at, () => varsBefore(node, at)) : new Set();
    const add = (sel, lookup) => {
      for (const rule of rulesDynamic(root, lookup)) {
        rule.chain.forEach((n) => node.edges.add(n));
        const statik = !hasVar || refSelectsRule(sel, rule, bound);
        deps.push({ srcRef: ref, src, sel, at, bound, rule, statik });
      }
    };
    if (!hasVar) {
      add(src, src);
      return;
    }
    bindings = bindings ?? orderedBindings(node.body);
    const known = cached('known', at, () => knownBefore(bindings, at));
    if (known.size === 0) {
      add(src, src);
      return;
    }
    const expanded = expandRefVars(src, known);
    const sel = expanded.length === 1 ? expanded[0] : src;
    expanded.forEach((e) => add(sel, e));
  };
  node.body.forEach((literal, i) => walkRefs(literal, (ref) => visit(ref, i)));
  [...(node.args ?? []), node.key, node.value].forEach((t) => walkRefs(t, (ref) => visit(ref, node.body.length)));
  if (deps.some((d) => !d.statik)) addDynamic(node, deps);
}

/** Builds every node's edges and dynamic refs over the rule tree of `nodes` and `packages`. */
export function buildGraph(nodes, packages) {
  const root = ruleTree(nodes, packages);
  nodes.forEach((node) => dependencies(node, root));
}
