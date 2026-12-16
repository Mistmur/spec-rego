// L033-recursion: rules and functions that depend on themselves (DESIGN.md "Compile stages").
// Original boundary cases for the graph semantics of OPA v1.23.0: per-rule self paths, dynamic
// refs narrowed by what a body makes known ahead of them, and the cause a dynamic cycle names.

import assert from 'node:assert/strict';
import { test } from 'node:test';
import { checkRecursion } from '../src/compiler/recursion.js';
import { rego } from '../src/index.js';

function errors(modules, query = 'x := 1') {
  try {
    rego({ modules: Array.isArray(modules) ? modules : [modules], query });
  } catch (err) {
    assert.equal(err.code, 'rego_recursion_error');
    return err.errors.map((e) => e.message);
  }
  assert.fail('expected a recursion error');
}

const ok = (modules) => rego({ modules: Array.isArray(modules) ? modules : [modules], query: 'x := 1' });

test('direct, ancestor and descendant references', () => {
  assert.equal(typeof checkRecursion, 'function');
  assert.deepEqual(errors('package t\np := p'), ['rule data.t.p is recursive: data.t.p -> data.t.p']);
  assert.deepEqual(errors('package t\np := data'), ['rule data.t.p is recursive: data.t.p -> data.t.p']);
  assert.deepEqual(errors('package t\np := data.t.p.x'), ['rule data.t.p is recursive: data.t.p -> data.t.p']);
  assert.deepEqual(errors('package t\np.q := data.t.p'), ['rule data.t.p.q is recursive: data.t.p.q -> data.t.p.q']);
  ok('package t\np := data.t.q\nq := 1');
  ok('package t\np[1] := data.t.p[1.0]');
});

test('every rule of a cycle, errors in location order', () => {
  assert.deepEqual(errors('package t\na := b\nb := c\nc := a'), [
    'rule data.t.a is recursive: data.t.a -> data.t.b -> data.t.c -> data.t.a',
    'rule data.t.b is recursive: data.t.b -> data.t.c -> data.t.a -> data.t.b',
    'rule data.t.c is recursive: data.t.c -> data.t.a -> data.t.b -> data.t.c',
  ]);
  assert.equal(errors(['package b\nq := data.a.p', 'package a\np := data.b.q'])[0],
    'rule data.b.q is recursive: data.b.q -> data.a.p -> data.b.q');
  assert.equal(errors('package t\np := 1\np := p if { input.x }').length, 1);
});

test('an unbound variable that occurs once enumerates, so the edge is static', () => {
  assert.deepEqual(errors('package t\np := 1 if { data[x].p }'),
    ['rule data.t.p is recursive: data.t.p -> data.t.p']);
  assert.deepEqual(errors('package t\np := 1 if { some x; data[x].p }'),
    ['rule data.t.p is recursive: data.t.p -> data.t.p']);
  // In the head the variable is one the head mentions, so it may or may not select the rule.
  assert.deepEqual(errors('package t\np := data[x].p'),
    ['rule data.t.p may be recursive: data.t.p -> data.t.p (data[x].p refers to data.t.p if x is "t")']);
  assert.match(errors('package t\np := 1 if { data[x][x] }')[0], /could refer to data\.t\.p\)$/);
});

test('where a dynamic variable gets its value', () => {
  assert.match(errors('package t\np := 1 if { x := input.x; data[x].p }')[0],
    /if x is "t" \(x comes from input\.x\)\)$/);
  assert.match(errors('package t\np := 1 if { some x in ["t", "u"]; data[x].p }')[0],
    /\(x is one of \["t", "u"\]\)\)$/);
  assert.match(errors('package t\np := 1 if { some x in ["a", "b", "c", "d", "e", "t"]; data[x].p }')[0],
    /\(x is one of 6 values\)\)$/);
  assert.match(errors('package t\np := 1 if { x := data.t.q; data[x].p }\nq := "t"')[0],
    /\(x comes from rule data\.t\.q, whose value isn't known at compile time\)\)$/);
  assert.match(errors('package t\np := 1 if { data[data.t.q].p }\nq := "t"')[0],
    /if data\.t\.q is "t" \(rule values aren't known at compile time\)\)$/);
  assert.match(errors('package t\np := 1 if { x := lower(input.x); data[x].p }')[0],
    /\(x is computed by lower\)\)$/);
  assert.match(errors('package t\nf(a) := data[a].p\np := f("t")')[0], /\(a is an argument of data\.t\.f\)\)$/);
  assert.deepEqual(errors('package t\np[k] := 1 if { data[k].p }'), [
    'rule data.t.p[k] may be recursive: data.t.p[k] -> data.t.p[k] '
    + '(data[k].p refers to data.t.p[k] if k is "t" (k is a key of data.t.p[k]))',
  ]);
});

test('the first dynamic edge, in its rule, and causes too long or impossible to state', () => {
  assert.deepEqual(errors('package t\np := q\nq := 1 if { x := input.x; data[x].p }')[0],
    'rule data.t.p may be recursive: data.t.p -> data.t.q -> data.t.p '
    + '(data[x].p in data.t.q refers to data.t.p if x is "t" (x comes from input.x))');
  assert.match(errors('package a.b.c\np := 1 if { data[input.a][input.b][input.c].p }')[0],
    /could refer to data\.a\.b\.c\.p\)$/);
  assert.match(errors('package a.b\np := 1 if { x := input.x; data[x][x].p }')[0], /could refer to/);
  assert.match(errors('package t\np := 1 if { x := count(input.x); data[x].p }')[0], /could refer to/);
  const many = Array.from({ length: 65 }, (_, i) => `"a${i}"`).join(', ');
  assert.match(errors(`package t\np := 1 if { some x in [${many}]; data[x].p }`)[0], /could refer to/);
  // Past the target's length the ref only reads from the rule's value.
  assert.match(errors('package t\np := data[input.a][input.b][input.c]')[0],
    /\(data\[input\.a\]\[input\.b\] refers to data\.t\.p if input\.a is "t" and input\.b is "p"\)$/);
});

test('a static cycle ahead of a dynamic one, and the first dynamic ref', () => {
  assert.deepEqual(errors('package t\np := 1 if { x := input.x; data[x].q; data.t.r }\nq := data.t.p\nr := data.t.p')[0],
    'rule data.t.p is recursive: data.t.p -> data.t.r -> data.t.p');
  assert.deepEqual(errors('package t\np := 1 if { x := input.x; data[x].p; data.t.p }'),
    ['rule data.t.p is recursive: data.t.p -> data.t.p']);
  assert.match(errors('package t\np := 1 if { x := input.x; y := input.y; data[x].p; data[y].p }')[0],
    /data\[x\]\.p refers/);
});

test('known values narrow only ahead of the ref, and only as OPA reads them', () => {
  ok('package t\np := 1 if { some x in ["other"]; data[x].p }');
  ok('package t\np := 1 if { x = "other"; data[x].p }');
  assert.deepEqual(errors('package t\np := 1 if { x = "t"; data[x].p }'),
    ['rule data.t.p is recursive: data.t.p -> data.t.p']);
  // A chain that reads backwards is not followed, and plain `in` binds nothing known.
  assert.match(errors('package t\np := 1 if { x = xs[_]; data[x].p; xs = ["other"] }')[0], /may be recursive/);
  assert.match(errors('package t\np := 1 if { x in ["other"]; data[x].p }')[0], /may be recursive/);
  assert.match(errors('package t\np := 1 if { x := "t"; y := input.y; data[x][y] }')[0],
    /refers to data\.t\.p if y is "p"/);
  assert.deepEqual(errors('package t\np := 1 if { xs := ["t", "u"]; x = xs[0]; data[x].p }'),
    ['rule data.t.p is recursive: data.t.p -> data.t.p']);
});

test('functions, else, partial and ref heads, defaults and nested refs', () => {
  assert.deepEqual(errors('package t\nf(x) := f(x)'), ['rule data.t.f is recursive: data.t.f -> data.t.f']);
  assert.equal(errors('package t\np := data.t.f\nf(x) := data.t.p').length, 2);
  assert.equal(errors('package t\np := 1 if { input.x } else := data.t.q if { true }\nq := data.t.p').length, 2);
  assert.equal(errors('package t\np contains data.t.p').length, 1);
  assert.deepEqual(errors('package t\np[x].q := 1 if { x := input.x; data.t.p }'),
    ['rule data.t.p[x].q is recursive: data.t.p[x].q -> data.t.p[x].q']);
  assert.match(errors('package t\np[input.x].q := 1 if { data.t.p }')[0], /data\.t\.p\[__local0__\]\.q/);
  ok('package t\np.q[x].r := 1 if { x := input.x }\ns := data.t.p.q[y].z');
  assert.equal(errors('package t\ndefault p := 0\np := data.t.p').length, 1);
  assert.equal(errors('package t\np := [y | y := data.t.p]').length, 1);
  // A comprehension shadowing an outer variable is not narrowed by the outer values.
  assert.equal(errors('package t\np := 1 if { x := "other"; y := [z | x := input.x; z := data[x].p]; y == y }').length, 1);
  assert.equal(errors('package t\np := 1 if { not data.t.p }').length, 1);
  assert.equal(errors('package t\np := 1 if { every x in [1] { x == data.t.p } }').length, 1);
  // The graph is built before with modifiers are rewritten away.
  assert.equal(errors('package t\np := 1 if { x := data.t.p with data.t.p as 1 }').length, 1);
});

test('recursion is judged before the query safety that follows it', () => {
  assert.deepEqual(errors('package t\np := data.t.p', 'y == 1'),
    ['rule data.t.p is recursive: data.t.p -> data.t.p']);
});

test('past ten recursive rules the refs decide which are kept, and edge and label order', () => {
  const many = `package t\n${[...'lkjihgfedcba'].map((c) => `${c} := data.t.${c}`).join('\n')}`;
  assert.equal(errors(many).length, 10);
  assert.equal(errors(many)[0], 'rule data.t.j is recursive: data.t.j -> data.t.j');
  assert.equal(errors('package t\np := [data.t.r, data.t.q]\nq := data.t.p\nr := data.t.p')[0],
    'rule data.t.p is recursive: data.t.p -> data.t.r -> data.t.p');
  assert.equal(errors('package t\np := data.t.q if { data.t.r }\nq := data.t.p\nr := data.t.p')[0],
    'rule data.t.p is recursive: data.t.p -> data.t.r -> data.t.p');
  assert.deepEqual(errors('package t\np["a\\"b"] := data.t.p["a\\"b"]'),
    ['rule data.t.p["a"b"] is recursive: data.t.p["a"b"] -> data.t.p["a"b"]']);
});
