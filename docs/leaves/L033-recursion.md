# L033-recursion

The `recursion` compile stage. It builds a graph over rule definitions: a `data` reference depends on every
document rule it may read (an ancestor document, the rule itself, or a document under it), and a call depends on
the function definitions it targets. References in heads, bodies, `else` chains, comprehensions and negated
literals count; a reference replaced by a `with` modifier does not, while the modifier's value does.

Dynamic reference segments are narrowed by values the rule itself makes known (assignments, unification with
ground terms, and iteration over ground collections), and general ref heads are compared past their ground
prefix. A definite cycle is `rule … is recursive: …`; a cycle through a still-dynamic segment is
`rule … may be recursive: …`, naming the reference and the values that would close the cycle, following OPA
v1.23.0's public recursion error guide. Every rule in a cycle is reported, the rule whose reference closes the
cycle first.

The reduced recursion refusal inside the earlier `modules` stage is set aside through `onStageError`, so
recursion is judged in its own stage, after safety, as in OPA.
