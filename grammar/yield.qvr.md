# How many intervals does a constituent occupy?

Two discontinuous constituents can combine to form a continuous one. To see how,
we need to distinguish the *rank* of a rule, the number of nonterminals on its
right-hand side, from the *fan-out* of a nonterminal, the number of components
in its yield (see [van Cranenburgh 2012,
§2](https://aclanthology.org/E12-1047/)). A rule of rank two can, for instance,
interleave the two components of each of its daughters to form a single string.

We write `pair(I, J, K, L, X)` for a constituent of category `X` whose two
components occupy [I, J) and [K, L). Grammars that differ in how they combine
the two components can inherit the same signature.

```qvr
import grammar as G

export deduction signature TwoSpans
    extends G.Chart
    atoms pair
```

## Adjacent components

If the first component ends where the second begins, their concatenation
occupies a single interval. We express this adjacency requirement by using `K`
for both boundaries in the premise.

```qvr
export deduction signature Concatenate
    extends TwoSpans
    rule concatenate : pair(I, K, K, J, X) |- span(I, J, X)
```

## Alternating components

Now consider two constituents with yields ⟨*p*, *r*⟩ and ⟨*q*, *s*⟩. To derive
*p q r s*, the first component of the second constituent must occur between the
two components of the first. We use `Around(X, Y)` for the category of the first
constituent when combining it with a constituent of category `Y` yields one of
category `X`.

The repeated endpoints in `interleave` determine the order of the four
components, each of which occurs exactly once. The [worked
grammar](examples/interleaving.qvr.md) adds lexical entries and a rule that
derives the two premises.

```qvr
export deduction signature Interleave
    extends TwoSpans
    atoms Around
    rule interleave : pair(I, J, K, L, Around(X, Y)), pair(J, K, L, M, Y) |- span(I, M, X)
```
