// OPA's expression-term rewrite, which the graph is built after: a call inside a term becomes
// a call literal of its own ahead of it, its output a fresh local; a collection heading a ref
// is bound to a local first; an `every` domain likewise; and the calls in a head are appended
// to the body. Adapted from Open Policy Agent v1.23.0 (v1/ast/compile.go), Copyright The OPA
// Authors, licensed under the Apache License, Version 2.0 (see NOTICE.md); changed to this
// program's AST.

import { entriesInOrder, inOrder } from '../../core/term-order.js';
import { eqExpr, exprOf, isNode, varTerm } from './terms.js';

const SUBJECTS = new Set(['ArrayTerm', 'SetTerm', 'ObjectTerm', 'ArrayCompr', 'SetCompr', 'ObjectCompr']);

function expandAll(terms, fresh) {
  const support = [];
  const out = terms.map((term) => {
    const done = expandTerm(term, fresh);
    support.push(...done.support);
    return done.term;
  });
  return { support, terms: out };
}

function expandCompr(term, fresh) {
  let body = term.body;
  for (const field of term.kind === 'ObjectCompr' ? ['key', 'value'] : ['term']) {
    const done = expandTerm(term[field], fresh);
    term[field] = done.term;
    body = [...body, ...done.support];
  }
  term.body = expandBody(body, fresh);
  return { support: [], term };
}

function expandTerm(term, fresh) {
  if (!isNode(term)) return { support: [], term };
  if (term.kind === 'Call') {
    const args = expandAll(term.args, fresh);
    const output = varTerm(fresh());
    const call = exprOf({ ...term, args: [...args.terms, output] });
    return { support: [...args.support, call], term: output };
  }
  if (term.kind.endsWith('Compr')) return expandCompr(term, fresh);
  if (term.kind === 'Ref') {
    const parts = expandAll([term.head, ...term.path], fresh);
    let [head] = parts.terms;
    if (SUBJECTS.has(head.kind)) {
      const local = varTerm(fresh());
      parts.support.push(eqExpr(local, head));
      head = local;
    }
    return { support: parts.support, term: { ...term, head, path: parts.terms.slice(1) } };
  }
  if (term.kind === 'ObjectTerm') {
    const flat = expandAll(entriesInOrder(term.entries).flat(), fresh);
    const entries = [];
    for (let i = 0; i < flat.terms.length; i += 2) entries.push([flat.terms[i], flat.terms[i + 1]]);
    return { support: flat.support, term: { ...term, entries } };
  }
  if (term.kind === 'Template') {
    const support = [];
    const parts = term.parts.map((p) => {
      if (!isNode(p)) return p;
      const done = expandTerm(p, fresh);
      support.push(...done.support);
      return done.term;
    });
    return { support, term: { ...term, parts } };
  }
  if (term.items !== undefined) {
    const items = expandAll(term.kind === 'SetTerm' ? inOrder(term.items) : term.items, fresh);
    return { support: items.support, term: { ...term, items: items.terms } };
  }
  return { support: [], term };
}

function expandLiteral(literal, fresh) {
  const before = [];
  for (const m of literal.with ?? []) {
    const done = expandTerm(m.value, fresh);
    m.value = done.term;
    before.push(...done.support);
  }
  const withs = literal.with ?? [];
  const carry = (support) => support.map((l) => (withs.length > 0 ? { ...l, with: withs } : l));
  if (literal.kind === 'Every') {
    const domain = varTerm(fresh());
    const eq = eqExpr(domain, literal.domain);
    const done = expandAll(eq.term.args, fresh);
    eq.term = { ...eq.term, args: done.terms };
    literal.domain = domain;
    literal.body = expandBody(literal.body, fresh);
    return [...before, ...carry([...done.support, eq]), literal];
  }
  if (literal.kind === 'And' || literal.kind === 'Or') {
    literal.left = expandBody(literal.left, fresh);
    literal.right = expandBody(literal.right, fresh);
    return [...before, literal];
  }
  if (literal.kind !== 'Expr') return [...before, literal];
  if (literal.term.kind === 'Call') {
    const args = expandAll(literal.term.args, fresh);
    literal.term = { ...literal.term, args: args.terms };
    return [...before, ...carry(args.support), literal];
  }
  const done = expandTerm(literal.term, fresh);
  literal.term = done.term;
  return [...before, ...carry(done.support), literal];
}

function expandBody(body, fresh) {
  return (body ?? []).flatMap((l) => expandLiteral(l, fresh));
}

/** Expands one rule node's head calls into its body, then the body itself. */
export function expandNode(node, fresh, isBase) {
  const support = [];
  const take = (term) => {
    if (!isNode(term)) return term;
    const done = expandTerm(term, fresh);
    support.push(...done.support);
    return done.term;
  };
  if (isBase && node.args !== null) node.args = node.args.map(take);
  if (node.kind !== 'object') node.key = take(node.key);
  node.value = take(node.value);
  node.body = expandBody([...node.body, ...support], fresh);
}
