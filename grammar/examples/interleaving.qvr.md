# Interleaving two constituents

Suppose that the two occurrences of *a* in *a b a b* constitute a single
expression, as do the two occurrences of *b*. This is the pattern of
[cross-serial
dependencies](https://en.wikipedia.org/wiki/Cross-serial_dependencies) in
miniature: each *a* is paired with the *b* that occupies the same position
in its own sequence. How would we state a rule that licenses this order of
the four components while excluding both *a b b a* and *a a b b*?

The [yield signature](../yield.qvr.md) gives us a chart item with two
intervals for each constituent and the rule

$$
\frac{[i, j;\ k, l;\ \mathtt{Around}(X, Y)] \qquad [j, k;\ l, m;\ Y]}{[i, m, X]}\ \textit{interleave}
$$

Here we add a lexicon and one rule that builds the premises, and we count
the derivations of each order.

## Stating the lexical restriction

We assign `Mark(Around(S, B))` to each occurrence of *a* and `Mark(B)` to
each occurrence of *b*. The asymmetry in these assignments determines which
of the two constituents can contribute the first component of the sentence:
only the pair of *a*s has a category of the form that `interleave` requires
of its first premise.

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

The rule `repeat_letter` pairs two spans that bear the same marked category.

$$
\frac{[i, j, \mathtt{Mark}(X)] \qquad [k, l, \mathtt{Mark}(X)]}{[i, j;\ k, l;\ X]}\ \textit{repeat-letter}
$$

It requires that the two occurrences have the same value of `X`, leaving open
what intervenes between them and even which comes first. To see how the
inherited rule `interleave` constrains their positions, consider a pairing in
which the two occurrences of *a* occupy $[0, 1)$ and $[2, 3)$. The two
occurrences of *b* must then occupy $[1, 2)$ and $[3, 4)$, respectively,
which gives the derivation below.

$$
\frac{\dfrac{[0, 1, \mathtt{Mark}(\mathtt{Around}(S, B))] \qquad [2, 3, \mathtt{Mark}(\mathtt{Around}(S, B))]}{[0, 1;\ 2, 3;\ \mathtt{Around}(S, B)]} \qquad \dfrac{[1, 2, \mathtt{Mark}(B)] \qquad [3, 4, \mathtt{Mark}(B)]}{[1, 2;\ 3, 4;\ B]}}{[0, 4, S]}
$$

We interpret the deduction in the counting
[semiring](https://quivers.dev/reference/qvr/semirings/), in which the weight
of the goal item is the number of its derivations.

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
Only *a b a b* allows us to satisfy the five endpoint identities of
`interleave`, with $i, j, k, l, m = 0, 1, 2, 3, 4$, and there is exactly one
way of doing so. In *a b b a*, the two *a*s occupy $[0, 1)$ and $[3, 4)$, so
the *b*s would need to occupy $[1, 3)$ and a second interval that begins at
$4$, and in *a a b b* the first component of the *b*s would need to be the
empty interval $[1, 1)$.

```qvr
test "interleaving uses each component exactly once" [numbers=float64] =
    expect copies(sentence=["a", "b", "a", "b"]) == 1 within 1e-9
    expect copies(sentence=["a", "b", "b", "a"]) == 0 within 1e-9
    expect copies(sentence=["a", "a", "b", "b"]) == 0 within 1e-9
```

The counts thus separate the interleaved order from the nested and the
concatenated orders of the same four words. For the complexity of rules with
this many endpoints, see the discussion of [rank and
fan-out](../yield.qvr.md), and for the single-interval items that the
premises of `repeat_letter` use, see [the chart signature](../../grammar.qvr.md).
