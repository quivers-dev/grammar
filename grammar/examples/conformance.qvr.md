# What does a successful unification preserve?

Two daughters may agree without sharing a head. To see how, consider a variant
of the analysis in [Wintner and Francez (1995, Appendix
A)](https://aclanthology.org/1995.iwpt-1.33/). We identify the mother’s head
with the head of the second daughter. We identify only the values of `agr` on
the two daughters’ heads, leaving the heads themselves distinct. A
[multirooted feature structure](../structures.qvr.md) records these equations.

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
specify that the subject is singular. Unifying the predicate with the second
daughter should then succeed just in case the predicate is compatible with
singular number. If it succeeds, following `head.agr.number` from the subject
and from the mother should take us to the same node.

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
distinguish the two policies on cycles by equating a node with the value of its
own `next` attribute.

Both policies require reachability from a root, nonnegative node identifiers,
and atomic symbols at leaves.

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

Since `p` is a function, the two `p` arcs out of node 0 force us to identify
nodes 1 and 2. Applying the same reasoning to `v` now forces us to identify a
singular value with a plural one. A procedure that stopped after identifying the
parents would thus incorrectly accept this description.

```qvr
test "unique values are enforced after equating parents" =
    expect not feasible(G.Acyclic, D.Cons(G.Arc(0, "p", 1), D.Cons(G.Arc(0, "p", 2), D.Cons(G.Arc(1, "v", 3), D.Cons(G.Arc(2, "v", 4), D.Cons(G.Typed(3, S.Symbol("sg")), D.Cons(G.Typed(4, S.Symbol("pl")), D.Nil)))))))
```

## Control and shared paths

In the analysis in [Yasukawa (1984, Fig.
6)](https://aclanthology.org/P84-1074/), the matrix object also serves as the
subject of the embedded predicate. The node identifiers can vary independently
of whether the two paths converge, so we use [graph
generalization](../comparison.qvr.md) to compare what the paths require. If only one
description requires that the two paths converge, we should lose this
requirement in generalizing the descriptions.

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
root. A graph in which `f` takes us to a second node that bears this relation to
itself also contains a cycle. But we cannot map the root of the first graph to
the root of the second while preserving the `f` arc.

```qvr
test "a finite map witnesses subsumption on cyclic graphs" =
    expect B.subsumes(S.Flat, G.Rational, G.rooted(D.Cons(G.Arc(0, "f", 0), D.Nil)), G.rooted(D.Cons(G.Arc(0, "f", 0), D.Nil)))
    expect not B.subsumes(S.Flat, G.Rational, G.rooted(D.Cons(G.Arc(0, "f", 0), D.Nil)), G.rooted(D.Cons(G.Arc(0, "f", 1), D.Cons(G.Arc(1, "f", 1), D.Nil))))
```

## Checking inherited constraints at a leaf

Does a word satisfy the requirement it inherits from *sign* if we leave `agr`
unspecified? A partial description allows us to do so, while a total description
requires a value. The two policies agree on which values `agr` can take and
which other attributes a word can bear.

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

Following `comp` twice takes us back to the root. The object we reach after any
odd number of `comp` steps is thus the same object, which also happens to be the
topic. Allowing the empty path as an alternative to `comp` at each step should
preserve this identity, even though there are now arbitrarily many ways to reach
the object.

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

A node of both sort *a* and sort *b* could be of sort *c* or sort *d*, neither
of which is a subtype of the other. If we further require that the node be of
sort *c*, the description has a unique solution. We should obtain this solution
whether we impose the last requirement before or after the other two.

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
