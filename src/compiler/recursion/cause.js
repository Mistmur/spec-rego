// Why a dynamic cycle may close: the first dynamic edge, the values its terms would need,
// and where those variables get their values. Adapted from Open Policy Agent v1.23.0
// (v1/ast/compile.go: dynamicCause, varOrigins and the notes under them), Copyright The OPA
// Authors, licensed under the Apache License, Version 2.0 (see NOTICE.md); changed to this
// program's AST and catalogue.

import { catalogueEntry } from '../../core/catalogue.js';
import { textOf } from '../../core/text.js';
import { equal, typeName } from '../../core/value.js';
import { refSelectsRule } from './graph.js';
import { builtinOf, constantOf, membersOf, refText, termEqual, termText } from './terms.js';

/** A rule node as a message names it: its whole ref under data. */
export const label = (node) => refText('data', node.refPath);

/** The first dynamic ref of `u` that may select `v`, or null when the edge is static. */
export function dynamicCauseOf(u, v) {
  return u.dynamicRefs.find((r) => r.rules.some((rule) => rule.chain.includes(v))) ?? null;
}

function constantPrefix(ref) {
  const path = [];
  for (const seg of ref.path) {
    if (constantOf(seg) === undefined) break;
    path.push(seg);
  }
  return refText(ref.head.name, path);
}

function collectionValue(term, bindings, depth) {
  let at = term;
  for (let d = depth; d <= bindings.size && at?.kind === 'Var'; d += 1) {
    at = bindings.get(at.name);
    if (at === undefined) return null;
  }
  const v = constantOf(at);
  return v !== undefined && membersOf(v) !== null ? v : null;
}

// The equalities and builtin outputs of the literals ahead of a ref: a first
// equality per variable, and which builtin computed each output variable.
function bodyBindings(node, edge) {
  const bindings = new Map();
  const outputs = new Map();
  for (const literal of node.body.slice(0, edge.at)) {
    if (literal.negated || (literal.with ?? []).length > 0) continue;
    const name = builtinOf(literal);
    if (name === 'eq') {
      const [a, b] = literal.term.args;
      if (a?.kind === 'Var' && !bindings.has(a.name)) bindings.set(a.name, b);
      if (b?.kind === 'Var' && !bindings.has(b.name)) bindings.set(b.name, a);
    } else if (name !== null && literal.term.args.length === catalogueEntry(name).arity + 1) {
      const out = literal.term.args.at(-1);
      if (out?.kind === 'Var') outputs.set(out.name, name);
    }
  }
  return { bindings, outputs };
}

function headVars(node) {
  const head = new Map();
  node.segments.forEach((t) => { if (t.kind === 'Var') head.set(t.name, 'headKey'); });
  if (node.key?.kind === 'Var') head.set(node.key.name, 'headKey');
  (node.args ?? []).forEach((t) => { if (t.kind === 'Var') head.set(t.name, 'headArg'); });
  return head;
}

// Where the variables of a dynamic ref get their values: the head, or the literals
// ahead of the ref.
function varOrigins(node, edge) {
  const { bindings, outputs } = bodyBindings(node, edge);
  const head = headVars(node);
  const resolve = (name, depth) => {
    if (depth > node.body.length) return null;
    if (outputs.has(name)) return { kind: 'builtin', builtin: outputs.get(name) };
    const term = bindings.get(name);
    if (term?.kind === 'Var') return resolve(term.name, depth + 1);
    if (term?.kind === 'Ref' && term.head.kind === 'Var') {
      if (term.head.name === 'input') return { kind: 'input', ref: constantPrefix(term) };
      if (term.head.name === 'data') return { kind: 'rule', ref: constantPrefix(term) };
      if (term.path.length === 1 && constantOf(term.path[0]) === undefined) {
        const c = collectionValue(term.head, bindings, depth);
        if (c !== null) return { kind: 'collection', collection: c };
      }
    }
    return head.has(name) ? { kind: head.get(name) } : null;
  };
  const origins = new Map();
  for (const seg of edge.sel) {
    if (seg.kind !== 'Var') continue;
    const origin = resolve(seg.name, 0);
    if (origin !== null) origins.set(seg.name, origin);
  }
  return origins;
}

function originNote(edge, node, cond, origins) {
  const seg = edge.ref[cond.pos];
  const term = termText(cond.term);
  if (seg.kind === 'Ref') return seg.head?.name === 'data' ? "rule values aren't known at compile time" : '';
  if (seg.kind !== 'Var') return '';
  const o = origins.get(seg.name);
  if (o === undefined) return '';
  if (o.kind === 'input') return `${term} comes from ${o.ref}`;
  if (o.kind === 'rule') return `${term} comes from rule ${o.ref}, whose value isn't known at compile time`;
  if (o.kind === 'collection') {
    const members = membersOf(o.collection);
    return members.length > 5 ? `${term} is one of ${members.length} values` : `${term} is one of ${textOf(o.collection)}`;
  }
  if (o.kind === 'builtin') return `${term} is computed by ${o.builtin}`;
  return o.kind === 'headKey' ? `${term} is a key of ${label(node)}` : `${term} is an argument of ${label(node)}`;
}

function typeAdmits(type, kind) {
  if (type.kind === 'any') return type.of.length === 0 || type.of.some((t) => typeAdmits(t, kind));
  return type.kind === kind;
}

// A condition that cannot hold as stated: a collection without the value (narrowing gave up
// on it), or a builtin whose result type rules it out.
function unchecked(edge, conds, origins) {
  return conds.some((cond) => {
    const seg = edge.ref[cond.pos];
    const o = seg.kind === 'Var' ? origins.get(seg.name) : undefined;
    const value = constantOf(cond.value);
    if (o?.kind === 'collection') return !membersOf(o.collection).some((m) => equal(m, value));
    if (o?.kind !== 'builtin') return false;
    const kind = typeName(value);
    const entry = catalogueEntry(o.builtin);
    return entry !== undefined && ['null', 'boolean', 'number', 'string'].includes(kind)
      && !typeAdmits(entry.decl.result, kind);
  });
}

function causeConditions(ref, target, positions) {
  const conds = [];
  for (const pos of positions) {
    const old = conds.find((c) => termEqual(c.term, ref[pos]));
    if (old === undefined) conds.push({ pos, term: ref[pos], value: target.refPath[pos] });
    else if (!termEqual(old.value, target.refPath[pos])) return null;
  }
  return conds;
}

/** The parenthesised cause of the first dynamic edge on `path`, or an empty string. */
export function dynamicCause(path) {
  for (let i = 1; i < path.length; i += 1) {
    const edge = dynamicCauseOf(path[i - 1], path[i]);
    if (edge === null) continue;
    const target = path[i];
    const ref = edge.ref.slice(0, Math.min(edge.ref.length, target.refPath.length));
    const positions = [];
    refSelectsRule(edge.sel, target, edge.bound, positions);
    const conds = causeConditions(ref, target, positions);
    const origins = varOrigins(path[i - 1], edge);
    let out = ` (${refText('data', ref)}${i > 1 ? ` in ${label(path[i - 1])}` : ''}`;
    if (conds === null || conds.length === 0 || conds.length > 2 || unchecked(edge, conds, origins)) {
      return `${out} could refer to ${label(target)})`;
    }
    out += ` refers to ${label(target)}`;
    conds.forEach((cond, j) => {
      out += `${j === 0 ? ' if ' : ' and '}${termText(cond.term)} is ${termText(cond.value)}`;
      const note = originNote(edge, path[i - 1], cond, origins);
      if (note !== '') out += ` (${note})`;
    });
    return `${out})`;
  }
  return '';
}
