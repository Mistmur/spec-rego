# L033-recursion

The `recursion` compile stage, adapted from Open Policy Agent v1.23.0's graph and recursion
check (`v1/ast/compile.go`), Copyright The OPA Authors, Apache License, Version 2.0 (the
notices are with the code and in NOTICE.md).

Every rule and else clause is a node. Because OPA builds its graph before safety and before
with modifiers are rewritten away, the stage first puts a program back into that shape: body
literals in source order (read from their places in the rule's text, the AST keeping no literal
locations), safety's hoisted head terms back in the head, non-scalar head segments locals with
their equalities, assignments equalities, `some` gone, `some x in xs` an equality against a
ref, declared variables renamed apart with their source names kept, and calls inside terms
hoisted to literals of their own.

A data ref depends on the rules OPA's dynamic lookup selects over the rule tree: a constant
segment the one child (a number by its spelling), a dynamic one every child, the end of the
ref everything below, and a rule met on the way only when the rest of its ref could intersect.
Functions are rules of the tree like any other, a call's function ref counts, and so do refs in
negations, comprehensions, `every`, templates and with targets and values. Variable terms are
narrowed by the finite constant values top-level equalities ahead of the ref make known (the
first binding per variable, backwards chains not followed, expansions bounded at 64). A
variable with no value yet that occurs once enumerates like a wildcard, so its edge is static;
another ref selecting a rule outright also makes the edge static, and the first dynamic ref
wins the cause.

Each node is searched for a path back to itself, a static cycle ahead of a dynamic one. A
dynamic cycle names its first dynamic edge: the ref cut to the target's length, `in` its rule
when it is not the first step, and either the values its terms would need (at most two, with
where each variable gets its value: input, a rule, a collection, a builtin, a head key or an
argument) or `could refer to` when that cannot be stated. Errors go in file, line and source
order; an else clause has no line of its own in this AST, so it keeps its rule's.

What cannot be recovered exactly: OPA reads graph edges from a Go map, so a node with several
cycles of one kind has no one path (here edges go in location order); generated local numbers
follow OPA's rewrites only as far as this AST still shows them (builtin-name shadowing and
template rewrites are not drawn); and a body whose literal texts do not occur in the rule's
text stands as safety left it.

The reduced recursion refusal inside the earlier `modules` stage is set aside through
`onStageError` only when the whole error is recursion, so recursion is judged in its own
stage, after safety, as in OPA.
