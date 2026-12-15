// L033-recursion: rules and functions that depend on themselves (DESIGN.md "Compile stages").
// Message shapes follow OPA v1.23.0's public recursion error guide.

import assert from 'node:assert/strict';
import { test } from 'node:test';
import { checkRecursion } from '../src/compiler/recursion.js';
import { rego } from '../src/index.js';

function errors(modules) {
  try {
    rego({ modules: Array.isArray(modules) ? modules : [modules], query: 'x := 1' });
  } catch (err) {
    assert.equal(err.code, 'rego_recursion_error');
    return err.errors.map((e) => e.message);
  }
  assert.fail('expected a recursion error');
}

const ok = (modules) => rego({ modules: Array.isArray(modules) ? modules : [modules], query: 'x := 1' });

test('direct, ancestor and descendant references', () => {
  assert.equal(typeof checkRecursion, 'function');
  assert.deepEqual(errors('package policy\nrule_a := rule_a'),
    ['rule data.policy.rule_a is recursive: data.policy.rule_a -> data.policy.rule_a']);
  assert.deepEqual(errors('package policy\nrule := data'),
    ['rule data.policy.rule is recursive: data.policy.rule -> data.policy.rule']);
  assert.deepEqual(errors('package t\np := data.t'), ['rule data.t.p is recursive: data.t.p -> data.t.p']);
  assert.deepEqual(errors('package t\np := data.t.p.x'), ['rule data.t.p is recursive: data.t.p -> data.t.p']);
  assert.deepEqual(errors('package t\np.q := data.t.p'), ['rule data.t.p.q is recursive: data.t.p.q -> data.t.p.q']);
});

test('mutual and longer cycles report every rule, closing rule first', () => {
  assert.deepEqual(errors('package policy\nrule_a := rule_b\nrule_b := rule_a'), [
    'rule data.policy.rule_b is recursive: data.policy.rule_b -> data.policy.rule_a -> data.policy.rule_b',
    'rule data.policy.rule_a is recursive: data.policy.rule_a -> data.policy.rule_b -> data.policy.rule_a',
  ]);
  assert.equal(errors('package t\na := b\nb := c\nc := a').length, 3);
  assert.equal(errors(['package a\np := data.b.q', 'package b\nq := data.a.p']).length, 2);
});

test('functions, definitions, else, comprehensions and negation', () => {
  assert.deepEqual(errors('package t\nf(x) := f(x)'), ['rule data.t.f is recursive: data.t.f -> data.t.f']);
  assert.equal(errors('package t\np := f(1)\nf(x) := data.t.p').length, 2);
  assert.equal(errors('package t\np := 1\np := p if { input.x }').length, 1);
  assert.equal(errors('package t\np := 1 if { input.x } else := p if { true }').length, 1);
  assert.equal(errors('package t\np := [x | x := data.t.p]').length, 1);
  assert.equal(errors('package t\np if { not data.t.p }').length, 1);
});

test('dynamic references may be recursive, with the closing values', () => {
  assert.deepEqual(errors('package policy\nrule := data[input.path]'), [
    'rule data.policy.rule may be recursive: data.policy.rule -> data.policy.rule '
    + '(data[input.path] refers to data.policy.rule if input.path is "policy")',
  ]);
  assert.deepEqual(
    errors('package policy\ndeny contains message if { some name in ["policy", "other"]; some message in data[name].deny }'),
    ['rule data.policy.deny may be recursive: data.policy.deny -> data.policy.deny '
    + '(data[name].deny refers to data.policy.deny if name is "policy" (name is one of ["policy", "other"]))'],
  );
  assert.match(errors('package t\np := data[input.a][input.b]')[0], /if input\.a is "t" and input\.b is "p"/);
});

test('known values and static prefixes that cannot close a cycle', () => {
  ok('package t\np := data.children[input.path]');
  ok('package t\np := x if { x := "other"; y := data[x].p }');
  ok('package t\np := x if { some x in ["other", "more"]; y := data[x].p }');
  ok('package t\np := data.t.q\nq := 1');
  ok('package t\np := x if { x := data.t.p with data.t.p as 1 }');
});
