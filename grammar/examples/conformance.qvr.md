# What does a successful unification preserve?

Two daughters may agree without sharing a head. In *the dog barks*, the
subject and the predicate have the same value for agreement, but the head of
the sentence is the head of the predicate alone. To state a rule of this
kind, we need to distinguish two paths that have the same value from two
paths that have values of the same sort.

The sections below test eight properties of [feature
structures](../structures.qvr.md), beginning with this distinction, each on
the smallest graph that exhibits it: (i) sharing across the roots of a rule; (ii) the difference
between sharing and cycles; (iii) functionality below an identification;
(iv) subsumption and generalization under control; (v) subsumption between
cyclic graphs; (vi) inherited appropriateness; (vii) unbounded paths; and
(viii) meets of more than two sorts.

## A rule with three roots

Consider a variant of the analysis in [Wintner and Francez (1995, Appendix
A)](https://aclanthology.org/1995.iwpt-1.33/). A [multirooted feature
structure](../structures.qvr.md) with roots $q_0$, $q_1$, and $q_2$
represents a rule with two daughters and a mother, and it imposes two path
equations.

$$
q_2 \cdot \mathtt{head} \doteq q_1 \cdot \mathtt{head}
\qquad\qquad
q_0 \cdot \mathtt{head}\ \mathtt{agr} \doteq q_1 \cdot \mathtt{head}\ \mathtt{agr}
$$

The first identifies the mother's head with the head of the second daughter.
The second identifies only the values of `agr` on the two daughters' heads,
leaving the heads themselves distinct. A lexical entry, built by `inflected`,
is a single-rooted graph that specifies a number at the end of the path
`head agr number`.

```qvr
import grammar.structures as G
import grammar.sorts as S
import grammar.paths as P
import grammar.appropriateness as A
import grammar.comparison as B
import std.data as D

# Roots 0 and 1 correspond to the daughters and root 2 to their mother. Both
# paths through head and agr end at node 5.
define rule_graph() : G.Graph !{} =
    let roots = D.Cons(0, D.Cons(1, D.Cons(2, D.Nil)))
    let agreement = D.Cons(G.Arc(3, "agr", 5), D.Cons(G.Arc(4, "agr", 5), D.Nil))
    let heads = D.Cons(G.Arc(0, "head", 3), D.Cons(G.Arc(1, "head", 4), D.Cons(G.Arc(2, "head", 4), agreement)))
    return G.Roots(roots, heads)

define inflected(number : String) : G.Graph !{} =
    let num = D.Cons(G.Arc(1, "number", 2), D.Cons(G.Typed(2, S.Symbol(number)), D.Nil))
    return G.Roots(D.Cons(4, D.Nil), D.Cons(G.Arc(4, "head", 0), D.Cons(G.Arc(0, "agr", 1), num)))
```

## Unifying one daughter at a time

To see what the identification of the two agreement values predicts, we first
specify that the subject is singular, [unifying](../structures.qvr.md) its
entry with the root at position $0$. Unifying the predicate with the root at
position $1$ should then succeed just in case the predicate is compatible
with singular number, since the number values of the two entries are
identified by way of the shared `agr` node. If it succeeds, following `head
agr number` from the subject and from the mother should take us to the same
node. This is the prediction for *the dog barks*, and the failure of the
second unification is the prediction for *the dog bark*.

```qvr
define agree(first : String, second : String) : Bool !{} =
    let rule <- rule_graph()
    let subject <- inflected(first)
    let predicate <- inflected(second)
    let partial <- G.unify_at(S.Flat, G.Acyclic, rule, 0, subject)
    case partial
        D.Some(active) =>
            let done <- G.unify_at(S.Flat, G.Acyclic, active, 1, predicate)
            case done
                D.Some(g) =>
                    let path = D.Cons("head", D.Cons("agr", D.Cons("number", D.Nil)))
                    G.shared(g, 0, path, 2, path)
                D.None =>
                    return false
        D.None =>
            return false

test "path sharing across daughters and mother" =
    expect agree("sg", "sg")
    expect not agree("sg", "pl")
```

## Identifications and cycles

A path that takes us back to the node at which we started induces a cycle.
Having two paths that end at the same node need not induce one. We can thus
distinguish the two [policies on cycles](../structures.qvr.md) by equating a
node with the value of its own `next` attribute: `Rational` accepts the
resulting graph and `Acyclic` rejects it, while both accept a graph in which
two attributes of one node share a value.

Both policies also require every node to be reachable from a root, node
identifiers to be nonnegative, and atomic symbols to be leaves. The last
three expectations test these requirements in turn.

```qvr
define feasible(policy : G.Cycles, facts : D.List[G.Fact]) : Bool !{} =
    let input <- G.rooted(facts)
    let result <- G.solve(S.Flat, policy, input)
    D.is_some[G.Graph](result)

test "a cycle is distinct from structure sharing" =
    expect feasible(G.Rational, D.Cons(G.Arc(0, "next", 1), D.Cons(G.Same(1, 0), D.Nil)))
    expect not feasible(G.Acyclic, D.Cons(G.Arc(0, "next", 1), D.Cons(G.Same(1, 0), D.Nil)))
    expect feasible(G.Acyclic, D.Cons(G.Arc(0, "i", 1), D.Cons(G.Arc(0, "j", 1), D.Nil)))
    expect not feasible(G.Acyclic, D.Cons(G.Typed(1, S.Kind("unreachable")), D.Nil))
    expect not feasible(G.Acyclic, D.Cons(G.Same(0, -1), D.Nil))
    expect not feasible(G.Rational, D.Cons(G.Typed(0, S.Symbol("x")), D.Cons(G.Arc(0, "a", 1), D.Nil)))
```

## Functionality below the point of identification

Since `p` is a function, the two `p` arcs out of node $0$ force us to
identify nodes $1$ and $2$. Applying the same reasoning to `v` forces us in
turn to identify a singular value with a plural one, and no sort is below
both symbols.

$$
\frac{0 \approx 0 \qquad \delta(0, \mathtt{p}) = 1 \qquad \delta(0, \mathtt{p}) = 2}{1 \approx 2}
\qquad\qquad
\frac{1 \approx 2 \qquad \delta(1, \mathtt{v}) = 3 \qquad \delta(2, \mathtt{v}) = 4}{3 \approx 4}
$$

A procedure that stopped after identifying the parents would thus
incorrectly accept this description. The test confirms that the closure is
computed to a fixed point.

```qvr
test "unique values are enforced after equating parents" =
    expect not feasible(G.Acyclic, D.Cons(G.Arc(0, "p", 1), D.Cons(G.Arc(0, "p", 2), D.Cons(G.Arc(1, "v", 3), D.Cons(G.Arc(2, "v", 4), D.Cons(G.Typed(3, S.Symbol("sg")), D.Cons(G.Typed(4, S.Symbol("pl")), D.Nil)))))))
```

## Control and shared paths

In the analysis in [Yasukawa (1984, Fig.
6)](https://doi.org/10.3115/980491.980565), the matrix object also serves as
the subject of the embedded predicate, as in *Jo persuaded Bo to leave*. The
graph `coindexed(i, j)` has an `obj` arc to node $i$ and an `xcomp subj` path
to node $j$, so that the two paths converge just in case $i = j$.

The node identifiers can vary independently of whether the two paths
converge, so we use [subsumption and generalization](../comparison.qvr.md)
to compare what the paths require. A graph that keeps the paths apart
subsumes one that identifies them, and not conversely. And if only one
description requires that the two paths converge, we should lose this
requirement in generalizing the descriptions, whichever of the two comes
first.

```qvr
define coindexed(i : Int, j : Int) : G.Graph !{} =
    G.rooted(D.Cons(G.Arc(0, "obj", i), D.Cons(G.Arc(0, "xcomp", 1), D.Cons(G.Arc(1, "subj", j), D.Nil))))

define retained(a : G.Graph, b : G.Graph) : Bool !{} =
    let common <- B.generalize(S.Flat, G.Acyclic, a, b)
    case common
        D.Some(g) =>
            G.shared(g, 0, D.Cons("obj", D.Nil), 0, D.Cons("xcomp", D.Cons("subj", D.Nil)))
        D.None =>
            return false

test "a shared object also serves as the embedded subject" =
    expect B.subsumes(S.Flat, G.Acyclic, coindexed(2, 3), coindexed(5, 5))
    expect not B.subsumes(S.Flat, G.Acyclic, coindexed(2, 2), coindexed(5, 6))
    expect retained(coindexed(2, 2), coindexed(5, 5))
    expect not retained(coindexed(2, 2), coindexed(5, 6))
    expect not retained(coindexed(2, 3), coindexed(5, 5))
```

## A cycle at the root

The first graph requires that following `f` from the root take us back to the
root. A graph in which `f` takes us to a second node that bears this relation
to itself also contains a cycle. But we cannot map the root of the first
graph to the root of the second while preserving the `f` arc: the morphism
$h$ would need to satisfy both $h(0) = 0$, since roots map to roots, and
$h(0) = h(\delta(0, \mathtt{f})) = \delta'(0, \mathtt{f}) = 1$. Subsumption
thus fails, though each graph subsumes itself.

```qvr
test "a finite map witnesses subsumption on cyclic graphs" =
    expect B.subsumes(S.Flat, G.Rational, G.rooted(D.Cons(G.Arc(0, "f", 0), D.Nil)), G.rooted(D.Cons(G.Arc(0, "f", 0), D.Nil)))
    expect not B.subsumes(S.Flat, G.Rational, G.rooted(D.Cons(G.Arc(0, "f", 0), D.Nil)), G.rooted(D.Cons(G.Arc(0, "f", 1), D.Cons(G.Arc(1, "f", 1), D.Nil))))
```

## Checking inherited constraints at a leaf

Does a word satisfy the requirement it inherits from *sign* if we leave `agr`
unspecified? Under the [partial policy](../appropriateness.qvr.md) it does,
while the total policy requires a value. The two policies agree on which
values `agr` can take and which other attributes a word can bear: a value of
the undeclared sort *case* is rejected, as is an attribute that no
declaration introduces.

```qvr
define agreement(typing : A.Typing, arcs : D.List[G.Fact]) : Bool !{} =
    let h = S.Below("word", "sign", S.Below("singular", "number", S.Flat))
    let schema = A.Field(S.Kind("sign"), "agr", S.Kind("number"), A.End)
    let g <- G.rooted(D.Cons(G.Typed(0, S.Kind("word")), arcs))
    A.well_typed(h, G.Acyclic, schema, typing, g)

test "appropriateness is inherited and covers terminal nodes" =
    expect agreement(A.Partial, D.Nil)
    expect not agreement(A.Total, D.Nil)
    expect agreement(A.Total, D.Cons(G.Arc(0, "agr", 1), D.Cons(G.Typed(1, S.Kind("singular")), D.Nil)))
    expect not agreement(A.Partial, D.Cons(G.Arc(0, "agr", 1), D.Cons(G.Typed(1, S.Kind("case")), D.Nil)))
    expect not agreement(A.Partial, D.Cons(G.Arc(0, "unknown", 1), D.Nil))
```

## Following arbitrarily many complements

In *the song, Bo thinks Jo sang*, the topic is the object of an embedded
complement. We model the embedding with a graph in which following `comp`
twice takes us back to the root. The object we reach after any odd number of
`comp` steps is thus the same object, which also happens to be the topic.
The [path expression](../paths.qvr.md) $\mathtt{comp}^{\ast}\, \mathtt{obj}$
matches infinitely many paths in this graph, and the test establishes that
one of them shares its endpoint with `topic`.

Allowing the empty path as an alternative to `comp` at each step, as in
$(\varepsilon + \mathtt{comp})^{\ast}\, \mathtt{obj}$, should preserve this
identity, even though the body of the star can then be traversed without
making progress. The two negative expectations show that the star is needed,
since the root itself has no `obj`, and that the final step is checked,
since no node has a `subj`.

```qvr
define topic(path : P.Path) : Bool !{} =
    let links = D.Cons(G.Arc(0, "comp", 1), D.Cons(G.Arc(1, "comp", 0), D.Nil))
    let graph <- G.rooted(D.Cons(G.Arc(0, "topic", 2), D.Cons(G.Arc(1, "obj", 2), links)))
    P.coincides(graph, 0, P.Step("topic"), 0, path)

test "unbounded functional paths over a cyclic graph" =
    expect topic(P.Then(P.Star(P.Step("comp")), P.Step("obj")))
    expect not topic(P.Step("obj"))
    expect not topic(P.Then(P.Star(P.Step("comp")), P.Step("subj")))
    expect topic(P.Then(P.Star(P.Either(P.Epsilon, P.Step("comp"))), P.Step("obj")))
```

## Combining all the restrictions on a node

A node of both sort $a$ and sort $b$ could be of sort $c$ or sort $d$,
neither of which is a subtype of the other. If we further require that the
node be of sort $c$, the description has a unique solution, since
$\bigwedge \lbrace a, b, c \rbrace = c$ in the [sort
hierarchy](../sorts.qvr.md). We should obtain this solution whether we
impose the last requirement before or after the other two.

```qvr
test "a third sort can resolve an ambiguous pair in either order" =
    let h = S.Below("c", "a", S.Below("c", "b", S.Below("d", "a", S.Below("d", "b", S.Flat))))
    let a = G.Typed(0, S.Kind("a"))
    let b = G.Typed(0, S.Kind("b"))
    let c = G.Typed(0, S.Kind("c"))
    let x = G.rooted(D.Cons(a, D.Cons(b, D.Cons(c, D.Nil))))
    let y = G.rooted(D.Cons(c, D.Cons(b, D.Cons(a, D.Nil))))
    let z = G.rooted(D.Cons(c, D.Nil))
    expect G.solve(h, G.Acyclic, x) == D.Some(z)
    expect G.solve(h, G.Acyclic, y) == D.Some(z)
```

These tests fix the behavior of the graph operations on the cases where an
incomplete implementation would be most likely to go wrong. For the
corresponding properties of descriptions without shared values, see the
[agreement example](attributes.qvr.md).

## References

- Wintner, S., & Francez, N. (1995). Parsing with typed feature structures. *Proceedings of the Fourth International Workshop on Parsing Technologies*, 273–287. [aclanthology.org/1995.iwpt-1.33](https://aclanthology.org/1995.iwpt-1.33/)
- Yasukawa, H. (1984). LFG system in Prolog. *Proceedings of the 10th International Conference on Computational Linguistics and 22nd Annual Meeting of the Association for Computational Linguistics*, 358–361. [doi:10.3115/980491.980565](https://doi.org/10.3115/980491.980565)
