# What information do two descriptions share?

Consider two descriptions of *Jo persuaded Bo to leave*. Both specify a matrix
object and an embedded subject, but only the second requires that the object
be the subject. To capture the sense in which the second description is more
informative, we need to compare the two descriptions independently of the
identifiers used in the two [feature structures](structures.qvr.md).

This module provides the two comparisons that the information order supports:
(i) *subsumption*, which decides whether one graph is at least as informative
as another, and (ii) *generalization*, which constructs the most informative
graph that subsumes two given graphs. Generalization is the dual of
[unification](structures.qvr.md) and is also known as
[anti-unification](https://en.wikipedia.org/wiki/Anti-unification).

## Subsumption as a morphism

Let $F = (Q, \bar{q}, \theta, \delta)$ and $F' = (Q', \bar{q}', \theta',
\delta')$ be solved graphs with the same number of roots. Following
[Carpenter (1992)](https://doi.org/10.1017/CBO9780511530098), $F$ *subsumes*
$F'$, written $F \sqsubseteq F'$, just in case there is a function $h : Q \to
Q'$ that satisfies three conditions.

$$
h(q_i) = q_i'
\qquad\qquad
h(\delta(q, k)) = \delta'(h(q), k) \text{ whenever } \delta(q, k) \text{ is defined}
\qquad\qquad
\theta'(h(q)) \le \theta(q)
$$

That is, $h$ takes each root to the corresponding root, preserves arcs, and
maps each node to a node whose sort is at least as specific. Two distinct
nodes may have the same image. But because $h$ is a function, if we reach the
same node along two paths in $F$, we must reach the same node along those
paths in $F'$. Subsumption thus preserves structure sharing in one direction
only: the more specific graph may identify paths that the more general graph
keeps apart.

Since every node of $F$ is reachable from a root and $\delta'$ is a function,
there is at most one candidate for $h$, and we can construct it by traversing
$F$ from its roots. The search state records, for each node of $F$ visited so
far, its image. The internal types below represent the pending pairs of
nodes, the parameters of a search, and its accumulated output.

```qvr
import std.data as D
import grammar.sorts as S
import grammar.structures as G

family Task : Type
    constructor PairRoots : Int * Int -> Task
    constructor PairArc : Int * String * Int * Int -> Task

family Search : Type
    constructor Compare : S.Hierarchy * Bool * G.Graph * G.Graph -> Search

family Output : Type
    constructor Product : D.List[Int * Int * Int] * D.List[Int] * D.List[G.Fact] -> Output
```

## Remembering a correspondence

Both comparisons traverse pairs $(q, q')$ of nodes, one from each graph,
beginning with the pairs of corresponding roots. They differ in what they do
when a node of $F$ is paired a second time.

For subsumption, a node $q$ that has been paired with $q'$ must not be paired
with any other node, since $h$ is a function. The table lookup `prior`
signals this failure with a negative index when `check` is set.

For generalization, each distinct pair $(q, q')$ becomes a node of the
result. Two paths thus lead to the same node in the generalization just in
case they do so in both graphs.

```qvr
define prior(table : D.List[Int * Int * Int], check : Bool, a : Int, b : Int) : D.Option[Int] !{} =
    case table
        D.Nil =>
            return D.None
        D.Cons((x, y, i), tail) =>
            if x == a && y == b then
                return D.Some(i)
            else
                if check && x == a then
                    return D.Some(-1)
                else
                    prior(tail, check, a, b)

define roots(xs : D.List[Int], ys : D.List[Int]) : D.Option[D.List[Task]] !{} =
    case (xs, ys)
        (D.Nil, D.Nil) =>
            return D.Some(D.Nil)
        (D.Cons(x, xx), D.Cons(y, yy)) =>
            let more <- roots(xx, yy)
            case more
                D.Some(rest) =>
                    return D.Some(D.Cons(PairRoots(x, y), rest))
                D.None =>
                    return D.None
        _ =>
            return D.None
```

## Following attributes

Suppose that only the first graph specifies the number of the subject. This
graph cannot subsume the second, since we lose the specification for number in
going from the first to the second: the second condition on $h$ requires
every arc of $F$ to have a counterpart in $F'$. In generalizing the two
graphs, we retain only the attributes they share, comparing the two values of
each such attribute in turn.

```qvr
define children(search : Search, i : Int, b : Int, edges : D.List[String * Int], pending : D.List[Task]) : D.Option[D.List[Task]] !{} =
    let Compare(_, check, _, right) = search
    case edges
        D.Nil =>
            return D.Some(pending)
        D.Cons((k, x), rest) =>
            let target <- G.follow(right, b, k)
            case target
                D.Some(y) =>
                    children(search, i, b, rest, D.Cons(PairArc(i, k, x, y), pending))
                D.None =>
                    if check then
                        return D.None
                    else
                        children(search, i, b, rest, pending)

define record_link(task : Task, i : Int, output : Output) : Output !{} =
    let Product(table, rs, fs) = output
    case task
        PairRoots(_, _) =>
            return Product(table, D.Cons(i, rs), fs)
        PairArc(n, k, _, _) =>
            return Product(table, rs, D.Cons(G.Arc(n, k, i), fs))

define pair(task : Task) : Int * Int !{} =
    case task
        PairRoots(a, b) =>
            return (a, b)
        PairArc(_, _, a, b) =>
            return (a, b)
```

## Comparing sorts

For subsumption to hold, the sort of the second node must be a
[subtype](sorts.qvr.md) of the sort of the first. In the generalization we
want the least upper bound of the two sorts, that is, their
[join](sorts.qvr.md). We record each pair of nodes before following any of
its outgoing arcs, so that a path back to this pair takes us to the node we
have already constructed. This is what lets both comparisons terminate on
cyclic graphs: there are at most $|Q| \cdot |Q'|$ pairs, and each is expanded
once.

```qvr
define common(h : S.Hierarchy, check : Bool, a : S.Sort, b : S.Sort) : D.Option[S.Sort] !{} =
    if check then
        let ok <- S.subtype(h, b, a)
        if ok then
            return D.Some(a)
        else
            return D.None
    else
        S.join(h, a, b)

define compare_pairs(search : Search, todo : D.List[Task], output : Output) : D.Option[G.Graph] !{} =
    let Product(table, rs, fs) = output
    let Compare(h, check, left, right) = search
    case todo
        D.Nil =>
            let ordered <- D.reverse[Int](rs)
            return D.Some(G.Roots(ordered, fs))
        D.Cons(task, rest) =>
            let ids <- pair(task)
            let found <- prior(table, check, ids[0], ids[1])
            case found
                D.Some(i) if i < 0 =>
                    return D.None
                D.Some(i) =>
                    let next <- record_link(task, i, output)
                    compare_pairs(search, rest, next)
                D.None =>
                    let a <- G.label(left, ids[0])
                    let b <- G.label(right, ids[1])
                    let kind <- common(h, check, a, b)
                    let i <- D.length[Int * Int * Int](table)
                    let arcs <- G.outgoing(left, ids[0])
                    let more <- children(search, i, ids[1], arcs, rest)
                    case (kind, more)
                        (D.Some(t), D.Some(pending)) =>
                            let seen = D.Cons((ids[0], ids[1], i), table)
                            let next <- record_link(task, i, Product(seen, rs, D.Cons(G.Typed(i, t), fs)))
                            compare_pairs(search, pending, next)
                        _ =>
                            return D.None
```

## Generalization as a product

The generalization $F \sqcap F'$ is the graph whose nodes are the pairs
reachable from the pairs of corresponding roots.

$$
\delta_\sqcap((q, q'), k) = (\delta(q, k),\ \delta'(q', k)) \text{ when both are defined}
\qquad\qquad
\theta_\sqcap(q, q') = \theta(q) \vee \theta'(q')
$$

This is the reachable part of the product of the two graphs, viewed as
deterministic automata over attributes. The projections onto the two
components are morphisms in the sense above, and so $F \sqcap F'$ subsumes
both $F$ and $F'$. It is the greatest lower bound of the two graphs in the
subsumption order, up to the renaming of nodes, provided that every join of
sorts it requires exists. If some pair of sorts has several minimal upper
bounds and thus no join, `generalize` returns `D.None`.

A potential worry about this last case is that a generalization always
exists in principle, since the graph with unconstrained roots subsumes
everything. While returning that graph, or using $\top$ in place of a missing
join, would make the operation total, the result would no longer be the
greatest lower bound, and a caller could not tell the two situations apart.
We thus fail, which leaves the caller free to make the hierarchy [bounded
complete](https://en.wikipedia.org/wiki/Bounded_complete_poset) for joins.

## Aligning the roots

We compare corresponding roots in the order in which they occur in each
description. Both operations first [solve](structures.qvr.md) their inputs
under the given hierarchy and policy on cycles, and both fail if either input
lacks a solution or if the two have different numbers of roots. The [examples
involving control](examples/conformance.qvr.md) illustrate how the comparison
can come out differently even when we hold the sorts fixed, and how a finite
map can witness subsumption between cyclic graphs.

```qvr
define compare_graphs(h : S.Hierarchy, cycles : G.Cycles, left : G.Graph, right : G.Graph, check : Bool) : D.Option[G.Graph] !{} =
    let x <- G.solve(h, cycles, left)
    let y <- G.solve(h, cycles, right)
    case (x, y)
        (D.Some(a), D.Some(b)) =>
            let G.Roots(xs, _) = a
            let G.Roots(ys, _) = b
            let todo <- roots(xs, ys)
            case todo
                D.Some(tasks) =>
                    compare_pairs(Compare(h, check, a, b), tasks, Product(D.Nil, D.Nil, D.Nil))
                D.None =>
                    return D.None
        _ =>
            return D.None

#! The first graph subsumes the second iff a map taking each root to the
#! corresponding root preserves arcs, structure sharing, and sort constraints.
export define subsumes(h : S.Hierarchy, cycles : G.Cycles, general : G.Graph, specific : G.Graph) : Bool !{} =
    let mapping <- compare_graphs(h, cycles, general, specific, true)
    D.is_some[G.Graph](mapping)

#! Return the least general generalization up to renaming, provided that the
#! necessary joins exist in the sort hierarchy.
export define generalize(h : S.Hierarchy, cycles : G.Cycles, left : G.Graph, right : G.Graph) : D.Option[G.Graph] !{} =
    compare_graphs(h, cycles, left, right, false)
```

Subsumption, unification, and generalization are thus the order, the join,
and the meet of a single structure on feature graphs, as they are for the
flat descriptions of [feature bundles](features.qvr.md). For constraints on
which attributes a graph may contain at all, see
[appropriateness](appropriateness.qvr.md).

## References

- Carpenter, B. (1992). *The logic of typed feature structures*. Cambridge University Press. [doi:10.1017/CBO9780511530098](https://doi.org/10.1017/CBO9780511530098)
