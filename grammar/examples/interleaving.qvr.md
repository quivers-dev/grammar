# Interleaving two constituents

Suppose that the two occurrences of *a* in *a b a b* constitute a single
expression, as do the two occurrences of *b*. How would we state a rule that
licenses this order of the four components while excluding both *a b b a* and *a
a b b*? The [yield signature](../yield.qvr.md) gives us a chart item with two
intervals for each constituent.

## Stating the lexical restriction

We assign `Mark(Around(S, B))` to each occurrence of *a* and `Mark(B)` to each
occurrence of *b*. The asymmetry in these assignments determines which of the
two constituents can contribute the first component of the sentence.

```qvr
import grammar.yield as Y
import std.semiring

object Word : FinSet 2
object Mass : Real 1

deduction signature Letters
    extends Y.Interleave
    atoms B, Mark

lexicon Words for Letters
    atoms a, b
    "a" : Mark(Around(S, B)) = a
    "b" : Mark(B) = b
```

## Adding one rule

The rule `repeat_letter` requires that the two occurrences have the same value
of `X`, leaving open what intervenes between them. To see how the inherited rule
`interleave` constrains their positions, consider a pairing in which the two
occurrences of *a* occupy [0, 1) and [2, 3). The two occurrences of *b* must
then occupy [1, 2) and [3, 4), respectively.

```qvr
deduction Copy[W = std.semiring.Counting] : Word -> Word [start=S, depth=4]
    extends Letters
    lexicon Words
    rule repeat_letter : span(I, J, Mark(X)), span(K, L, Mark(X)) |- pair(I, J, K, L, X)

program copies : Word -> Mass
    let chart = parse(Copy, sentence)
    score count = chart.goal_weight()
    return count
```

## Holding the multiplicities fixed

We hold the number of occurrences of each letter fixed and vary their order.
Only *a b a b* allows us to satisfy all five boundary conditions, and there is
exactly one way of doing so.

```qvr
test "interleaving uses each component exactly once" [numbers=float64] =
    expect copies(sentence=["a", "b", "a", "b"]) == 1 within 1e-9
    expect copies(sentence=["a", "b", "b", "a"]) == 0 within 1e-9
    expect copies(sentence=["a", "a", "b", "b"]) == 0 within 1e-9
```
