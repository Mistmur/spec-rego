// Rule nodes and declared variables, as OPA's graph meets them: head ref segments that are
// neither variables nor scalars already locals with their equalities at the body's end,
// assignments equalities, `some` declarations gone, `some x in xs` an equality against a ref,
// and every declared variable renamed apart (its source name kept for messages). Adapted from
// Open Policy Agent v1.23.0 (v1/ast/compile.go), Copyright The OPA Authors, licensed under
// the Apache License, Version 2.0 (see NOTICE.md); changed to this program's AST, which has
// already been through safety (see sourceOrder and restoreHoists).

import { clone } from '../../core/ast-walk.js';
import { headLocals, keptSegment } from '../../core/head-locals.js';
import { builtinOf, eqExpr, isNode, scalarTerm, varTerm } from './terms.js';

const fileOf = (i) => `module-${i}.rego`;

/** The indexes of `modules` in file-name order, as OPA sorts them. */
export function fileOrder(modules) {
  return modules.map((_, i) => i).sort((a, b) => (fileOf(a) < fileOf(b) ? -1 : fileOf(a) > fileOf(b) ? 1 : a - b));
}

// Safety may have reordered a body, but OPA builds its graph before safety, in source order:
// a binding behind a ref must not narrow it. The AST keeps no literal locations, so the order
// is read back from the literals' places in the rule's own text; when that cannot be read
// (a text that does not occur), the body stands as safety left it.
function sourceOrder(body, text) {
  if (body.length < 2 || typeof text !== 'string') return body;
  const at = text.search(/\bif\b/);
  const from = at < 0 ? 0 : at;
  const used = new Map();
  const placed = [];
  for (const literal of body) {
    if (!literal.text) return body;
    let pos = from;
    for (let n = used.get(literal.text) ?? 0; n >= 0; n -= 1) {
      pos = text.indexOf(literal.text, pos);
      if (pos < 0) return body;
      if (n > 0) pos += 1;
    }
    used.set(literal.text, (used.get(literal.text) ?? 0) + 1);
    placed.push([pos, literal]);
  }
  return placed.sort((a, b) => a[0] - b[0]).map(([, literal]) => literal);
}

// Safety hoists a dynamic head term into the body as `__local_r<n>__ = term`; OPA's graph
// meets the term in the head, after the body, so it is put back.
function restoreHoists(rule) {
  const hoists = new Map();
  for (const literal of rule.body ?? []) {
    const [a, b] = builtinOf(literal) === 'eq' ? literal.term.args : [];
    if (a?.kind === 'Var' && /^__local_r\d+__$/.test(a.name)) hoists.set(a.name, { literal, term: b });
  }
  const back = (term) => {
    const hoist = term?.kind === 'Var' ? hoists.get(term.name) : undefined;
    if (hoist === undefined) return term;
    hoist.used = true;
    return hoist.term;
  };
  rule.ref.path = rule.ref.path.map(back);
  rule.key = back(rule.key);
  rule.value = back(rule.value);
  rule.body = (rule.body ?? []).filter((l) => ![...hoists.values()].some((h) => h.used && h.literal === l));
}

function nodeOf(module, index, rule, base, locals, fresh, seq) {
  const copied = clone({ ...rule, else: null });
  restoreHoists(copied);
  const isElse = base !== null;
  const segmentEqs = [];
  const segments = isElse ? base.segments : copied.ref.path.map((seg, i) => {
    if (keptSegment(seg)) return seg;
    const local = varTerm(locals[i] ?? fresh());
    segmentEqs.push(eqExpr(local, seg));
    return local;
  });
  const node = {
    index, file: fileOf(index), line: isElse ? base.line : rule.line, seq,
    kind: rule.kind, isDefault: rule.default === true, name: rule.ref.head.name,
    segments, args: isElse ? base.args : copied.args, value: copied.value,
    key: rule.kind === 'object' ? segments.at(-1) : copied.key,
    body: [...sourceOrder(copied.body ?? [], rule.text), ...segmentEqs],
    chain: [], edges: new Set(), dynamicRefs: [], pkg: module.package.path.map((x) => x.value),
  };
  node.refPath = [...module.package.path.map((s) => scalarTerm(s.value)), scalarTerm(node.name), ...segments];
  return node;
}

/**
 * Every rule and else clause of `program` as a node, in file then source order, with the
 * generator of fresh locals OPA's later rewrites go on drawing from. A node's `chain` is its
 * whole else chain when it heads one.
 */
export function ruleNodes(program) {
  const { names, fresh } = headLocals(program.modules);
  const nodes = [];
  for (const index of fileOrder(program.modules)) {
    const module = program.modules[index];
    let seq = 0;
    for (const rule of module.rules) {
      const locals = rule.ref.path.map((seg) => names.get(seg));
      const base = nodeOf(module, index, rule, null, locals, fresh, seq);
      seq += 1;
      base.chain = [base];
      nodes.push(base);
      for (let r = rule.else; r !== null && r !== undefined; r = r.else) {
        const node = nodeOf(module, index, r, base, locals, fresh, seq);
        seq += 1;
        base.chain.push(node);
        nodes.push(node);
      }
    }
  }
  return { nodes, fresh };
}

const isWildcard = (name) => name.startsWith('_$');

function declare(scope, term, fresh, keep = false) {
  if (term.kind !== 'Var' || isWildcard(term.name)) return;
  if (!keep || !scope.has(term.name)) scope.set(term.name, fresh());
  term.shown = term.name;
  term.name = scope.get(term.shown);
}

function applyScope(term, scope) {
  if (scope.has(term.name)) {
    term.shown = term.name;
    term.name = scope.get(term.shown);
  }
}

function patternVars(term) {
  if (!isNode(term)) return [];
  if (term.kind === 'Var') return [term];
  if (term.kind === 'ArrayTerm') return term.items.flatMap(patternVars);
  if (term.kind === 'ObjectTerm') return term.entries.flatMap(([, v]) => patternVars(v));
  return [];
}

function renameTerm(term, scope, fresh) {
  if (!isNode(term)) return;
  if (term.kind === 'Var') applyScope(term, scope);
  else if (term.kind === 'Ref') {
    if (term.head.kind === 'Var' && term.head.name !== 'data') applyScope(term.head, scope);
    else renameTerm(term.head, scope, fresh);
    term.path.forEach((seg) => renameTerm(seg, scope, fresh));
  } else if (term.kind === 'Call') term.args.forEach((a) => renameTerm(a, scope, fresh));
  else if (term.kind.endsWith('Compr')) {
    const child = new Map(scope);
    term.body = renameBody(term.body, child, fresh);
    [term.term, term.key, term.value].forEach((t) => renameTerm(t, child, fresh));
  } else if (term.kind === 'Template') term.parts.forEach((p) => renameTerm(p, scope, fresh));
  else if (term.kind === 'ObjectTerm') term.entries.flat().forEach((t) => renameTerm(t, scope, fresh));
  else if (term.items !== undefined) term.items.forEach((t) => renameTerm(t, scope, fresh));
}

function renameWiths(literal, scope, fresh) {
  for (const m of literal.with ?? []) {
    m.target.path.forEach((seg) => renameTerm(seg, scope, fresh));
    renameTerm(m.value, scope, fresh);
  }
}

function renameSomeIn(literal, scope, fresh) {
  renameTerm(literal.domain, scope, fresh);
  const key = literal.key ?? varTerm(fresh());
  patternVars(key).forEach((v) => declare(scope, v, fresh));
  patternVars(literal.value).forEach((v) => declare(scope, v, fresh));
  renameWiths(literal, scope, fresh);
  const domain = literal.domain;
  const ref = domain.kind === 'Ref'
    ? { ...domain, path: [...domain.path, key] }
    : { kind: 'Ref', head: domain, path: [key], text: domain.text ?? '' };
  const eq = eqExpr(literal.value, ref);
  eq.with = literal.with ?? [];
  eq.text = literal.text ?? '';
  return eq;
}

function renameLiteral(literal, scope, fresh) {
  if (literal.kind === 'Some') {
    literal.vars.forEach((v) => declare(scope, v, fresh));
    return null;
  }
  if (literal.kind === 'SomeIn') return renameSomeIn(literal, scope, fresh);
  if (literal.kind === 'Every') {
    renameTerm(literal.domain, scope, fresh);
    const child = new Map(scope);
    literal.key = literal.key ?? varTerm(fresh());
    patternVars(literal.key).forEach((v) => declare(child, v, fresh));
    patternVars(literal.value).forEach((v) => declare(child, v, fresh));
    literal.body = renameBody(literal.body, child, fresh);
  } else if (literal.kind === 'And' || literal.kind === 'Or') {
    literal.left = renameBody(literal.left, new Map(scope), fresh);
    literal.right = renameBody(literal.right, new Map(scope), fresh);
  } else if (builtinOf(literal) === 'assign') {
    renameTerm(literal.term.args[1], scope, fresh);
    renameWiths(literal, scope, fresh);
    patternVars(literal.term.args[0]).forEach((v) => declare(scope, v, fresh));
    literal.term.target = { kind: 'builtin', name: 'eq' };
    literal.term.fn.head.name = 'eq';
    return literal;
  } else renameTerm(literal.term, scope, fresh);
  renameWiths(literal, scope, fresh);
  return literal;
}

function renameBody(body, scope, fresh) {
  return (body ?? []).map((l) => renameLiteral(l, scope, fresh)).filter((l) => l !== null);
}

/** Renames the declared variables of one else chain, arguments first, as OPA does. */
export function renameChain(chain, fresh) {
  const args = new Map();
  for (const arg of chain[0].args ?? []) patternVars(arg).forEach((v) => declare(args, v, fresh, true));
  for (const node of chain) {
    const scope = new Map(args);
    node.body = renameBody(node.body, scope, fresh);
    node.segments.forEach((seg) => renameTerm(seg, scope, fresh));
    if (node.kind !== 'object') renameTerm(node.key, scope, fresh);
    renameTerm(node.value, scope, fresh);
  }
}
