# How many intervals does a constituent occupy?

In Dutch embedded clauses such as *dat Jo Bo Mo zag helpen zwemmen* 'that Jo
saw Bo help Mo swim', each verb is separated from its own subject by the
subjects and verbs of the other clauses. These [cross-serial
dependencies](https://en.wikipedia.org/wiki/Cross-serial_dependencies) suggest
that a constituent need not occupy a single interval of the input: the
embedded clause *Bo ... helpen* is interrupted by material that belongs to
another constituent.

This module extends [the chart signature](../grammar.qvr.md) with an item for
constituents that occupy two intervals, together with two rules that turn such
constituents back into continuous ones: concatenation of adjacent components
and interleaving of two discontinuous constituents.

## Rank and fan-out

Formalisms that derive discontinuous constituents, such as [linear
context-free rewriting
systems](https://en.wikipedia.org/wiki/Linear_context-free_rewriting_system)
([Vijay-Shanker, Weir, and Joshi, 1987](https://doi.org/10.3115/981175.981190))
and the weakly equivalent multiple context-free grammars ([Seki, Matsumura, Fujii,
and Kasami, 1991](https://doi.org/10.1016/0304-3975%2891%2990374-B)), let a
nonterminal derive a tuple of strings and not a single string. Two quantities
measure such a grammar. The *fan-out* of a nonterminal is the number of
components in its yield, and the *rank* of a rule is the number of
nonterminals on its right-hand side (see [van Cranenburgh, 2012,
§2](https://aclanthology.org/E12-1047/)). A context-free grammar has fan-out
one, and the signatures in this module have fan-out two.

A constituent of fan-out two with yield $\langle x_1, x_2 \rangle$ is
represented by the item

$$
[i, j;\ k, l;\ X] \qquad x_1 = w_{i+1} \cdots w_j,\quad x_2 = w_{k+1} \cdots w_l
$$

which we write `pair(I, J, K, L, X)`. Its two components occupy the half-open
intervals $[i, j)$ and $[k, l)$. Grammars that differ in how they combine the
two components can inherit the same signature.

```qvr
import grammar as G

export deduction signature TwoSpans
    extends G.Chart
    atoms pair
```

Note that the signature does not itself require $j \le k$. The order of the
two components is imposed by the rules that consume the item, each of which
identifies some endpoint of one component with an endpoint of another.

## Adjacent components

If the first component ends where the second begins, their concatenation
occupies a single interval. The corresponding yield function is $f(\langle
x_1, x_2 \rangle) = x_1 x_2$, and the rule is

$$
\frac{[i, k;\ k, j;\ X]}{[i, j, X]}\ \textit{concatenate}
$$

We express the adjacency requirement by using `K` for both inner endpoints in
the premise.

```qvr
export deduction signature Concatenate
    extends TwoSpans
    rule concatenate : pair(I, K, K, J, X) |- span(I, J, X)
```

## Alternating components

Consider two constituents with yields $\langle p, r \rangle$ and $\langle q, s
\rangle$. To derive *p q r s*, the first component of the second constituent
must occur between the two components of the first. The yield function is

$$
f(\langle x_1, x_2 \rangle, \langle y_1, y_2 \rangle) = x_1 \ y_1 \ x_2 \ y_2
$$

which is linear and nonerasing: each component of each argument occurs exactly
once in the result. We use `Around(X, Y)` for the category of the first
constituent when combining it with a constituent of category `Y` yields one of
category `X`. The rule is then

$$
\frac{[i, j;\ k, l;\ \mathtt{Around}(X, Y)] \qquad [j, k;\ l, m;\ Y]}{[i, m, X]}\ \textit{interleave}
$$

The repeated endpoints determine the order of the four components. The first
component of the functor ends at $j$, where the first component of the
argument begins, and so on through $k$ and $l$.

```qvr
export deduction signature Interleave
    extends TwoSpans
    atoms Around
    rule interleave : pair(I, J, K, L, Around(X, Y)), pair(J, K, L, M, Y) |- span(I, M, X)
```

## The cost of discontinuity

The number of distinct endpoints in a rule bounds the work that a chart parser
does for it. For an input of length $n$, there are $O(n^4)$ instances of a
`pair` item with a fixed category, and `interleave` mentions five endpoints,
so it has $O(n^5)$ instances. A rule that combined two discontinuous
constituents into a third without identifying any endpoints would have
$O(n^8)$ instances. This is one reason to state `interleave` as a single rule
of rank two with a continuous conclusion, though a grammar that needs
discontinuous conclusions can add its own rules over `pair`.

The [interleaving example](examples/interleaving.qvr.md) adds lexical entries
and a rule that derives the two premises, and it counts the derivations of
three orders of the same four words. For the positions that the leaves of a
completed proof occupy in the input, as opposed to the intervals of items
during deduction, see [derivation trees](derivation.qvr.md).

## References

- Seki, H., Matsumura, T., Fujii, M., & Kasami, T. (1991). On multiple context-free grammars. *Theoretical Computer Science*, 88(2), 191–229. [doi:10.1016/0304-3975(91)90374-B](https://doi.org/10.1016/0304-3975%2891%2990374-B)
- van Cranenburgh, A. (2012). Efficient parsing with linear context-free rewriting systems. *Proceedings of the 13th Conference of the European Chapter of the Association for Computational Linguistics*, 460–470. [aclanthology.org/E12-1047](https://aclanthology.org/E12-1047/)
- Vijay-Shanker, K., Weir, D. J., & Joshi, A. K. (1987). Characterizing structural descriptions produced by various grammatical formalisms. *Proceedings of the 25th Annual Meeting of the Association for Computational Linguistics*, 104–111. [doi:10.3115/981175.981190](https://doi.org/10.3115/981175.981190)
