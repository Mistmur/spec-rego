// Terms as the recursion graph reads them. Adapted from Open Policy Agent v1.23.0
// (v1/ast/compile.go, term.go and visit.go), Copyright The OPA Authors, licensed under the
// Apache License, Version 2.0 (see NOTICE.md); changed to this program's AST and values.

import { toBigInt } from '../../core/number.js';
import { compareTerms, entriesInOrder, inOrder } from '../../core/term-order.js';
import { refPathText, textOf } from '../../core/text.js';
import { arrayOf, isNumber, isObject, isSet, objectOf, setOf } from '../../core/value.js';

export const isNode = (v) => v !== null && typeof v === 'object' && typeof v.kind === 'string';
export const varTerm = (name, shown = name) => ({ kind: 'Var', name, shown, text: shown });
export const scalarTerm = (value) => ({ kind: 'Scalar', value, text: textOf(value) });

/** A variable's name in a message: its source name, or `_` for a wildcard. */
export function shownName(term) {
  if (term.shown !== undefined) return term.shown;
  return term.name.startsWith('_$') ? '_' : term.name;
}

/** The constant value of `term` (OPA's IsConstant), or undefined when it has none. */
export function constantOf(term) {
  if (!isNode(term)) return undefined;
  if (term.kind === 'Scalar') return term.value;
  if (term.kind === 'ArrayTerm' || term.kind === 'SetTerm') {
    const items = term.items.map(constantOf);
    if (items.includes(undefined)) return undefined;
    return term.kind === 'ArrayTerm' ? arrayOf(items) : setOf(items);
  }
  if (term.kind === 'ObjectTerm') {
    const pairs = term.entries.map(([k, v]) => [constantOf(k), constantOf(v)]);
    return pairs.some(([k, v]) => k === undefined || v === undefined) ? undefined : objectOf(pairs);
  }
  return undefined;
}

export const termEqual = (a, b) => a === b || (isNode(a) && isNode(b) && compareTerms(a, b) === 0);

function collectionText(term) {
  if (term.kind === 'ArrayTerm') return `[${term.items.map(termText).join(', ')}]`;
  if (term.kind === 'SetTerm') {
    const items = inOrder(term.items);
    return items.length === 0 ? 'set()' : `{${items.map(termText).join(', ')}}`;
  }
  const pairs = entriesInOrder(term.entries).map(([k, v]) => `${termText(k)}: ${termText(v)}`);
  return `{${pairs.join(', ')}}`;
}

/** The text of a ref with head `head` and segments `path`, as OPA's Ref String() writes it. */
export function refText(head, path) {
  let out = head;
  for (const seg of path) {
    const v = constantOf(seg);
    const dotted = typeof v === 'string' && refPathText([v]) === `data.${v}`;
    // OPA's Ref String() leaves a string segment's own double quotes unescaped.
    const shown = typeof v === 'string' ? textOf(v).replaceAll('\\"', '"') : termText(seg);
    out += dotted ? `.${v}` : `[${shown}]`;
  }
  return out;
}

/** The Rego text of a term of the normalized AST (rewritten variables by their source names). */
export function termText(term) {
  if (!isNode(term)) return String(term);
  const value = constantOf(term);
  if (value !== undefined) return textOf(value);
  if (term.kind === 'Var') return shownName(term);
  if (term.kind === 'Ref') {
    const head = term.head.kind === 'Var' ? shownName(term.head) : termText(term.head);
    return refText(head, term.path);
  }
  if (term.kind === 'Call') return `${termText(term.fn)}(${term.args.map(termText).join(', ')})`;
  if (['ArrayTerm', 'SetTerm', 'ObjectTerm'].includes(term.kind)) return collectionText(term);
  return term.text ?? term.kind;
}

/** Every member of a constant collection: array or set elements, object values; else null. */
export function membersOf(value) {
  if (Array.isArray(value)) return [...value];
  if (isSet(value)) return [...value.values()];
  if (isObject(value)) return value.entries().map(([, v]) => v);
  return null;
}

/** OPA's Value Get: `value` at constant `key`, or undefined. */
export function getMember(value, key) {
  if (Array.isArray(value)) {
    if (!isNumber(key) || /[eE]/.test(key.text)) return undefined;
    const i = toBigInt(key);
    return i === null || i < 0n || i >= BigInt(value.length) ? undefined : value[Number(i)];
  }
  if (isObject(value)) return value.get(key);
  if (isSet(value)) return value.has(key) ? key : undefined;
  return undefined;
}

function termKids(node) {
  switch (node.kind) {
    case 'Ref': return [node.head, ...node.path];
    case 'Call': return [node.fn, ...node.args];
    case 'ArrayTerm': return node.items;
    case 'SetTerm': return inOrder(node.items);
    case 'ObjectTerm': return entriesInOrder(node.entries).flat();
    case 'ArrayCompr': case 'SetCompr': return [node.term, ...node.body];
    case 'ObjectCompr': return [node.key, node.value, ...node.body];
    case 'Template': return node.parts.filter(isNode);
    default: return [];
  }
}

function literalKids(node) {
  switch (node.kind) {
    case 'Expr': return [node.term];
    case 'Some': return node.vars;
    case 'SomeIn': return [node.key, node.value, node.domain].filter(isNode);
    case 'Every': return [node.key, node.value, node.domain, ...node.body].filter(isNode);
    case 'And': case 'Or': return [...node.left, ...node.right];
    default: return termKids(node);
  }
}

// The nodes under `node` in OPA's visitor order: a literal's terms, then each with modifier's
// target and value (the graph is built before with modifiers are rewritten away, so a replaced
// document and its replacement both count).
function kids(node) {
  const withs = (node.with ?? []).flatMap((m) => [m.target, m.value]);
  return [...literalKids(node), ...withs].filter(isNode);
}

/** Calls `fn` on every ref under `node`, a ref before the refs inside it (OPA's WalkRefs). */
export function walkRefs(node, fn) {
  if (!isNode(node)) return;
  if (node.kind === 'Ref') fn(node);
  kids(node).forEach((kid) => walkRefs(kid, fn));
}

/** Adds every variable name under `node` to `out` (OPA's WalkVars). */
export function walkVars(node, out = new Set()) {
  if (!isNode(node)) return out;
  if (node.kind === 'Var') out.add(node.name);
  kids(node).forEach((kid) => walkVars(kid, out));
  return out;
}

/** A plain literal holding `term`, with `withs` as its with modifiers. */
export const exprOf = (term, withs = []) => ({ kind: 'Expr', term, negated: false, with: withs, text: term.text ?? '' });

/** An equality literal `a = b`, the shape OPA's rewrites generate. */
export function eqExpr(a, b) {
  const fn = { kind: 'Ref', head: varTerm('eq'), path: [], text: 'eq' };
  return exprOf({ kind: 'Call', fn, args: [a, b], target: { kind: 'builtin', name: 'eq' }, infix: '=', text: '' });
}

/** The builtin name a literal calls at its top, or null. */
export function builtinOf(literal) {
  const term = literal?.kind === 'Expr' ? literal.term : null;
  return term?.kind === 'Call' && term.target?.kind === 'builtin' ? term.target.name : null;
}
