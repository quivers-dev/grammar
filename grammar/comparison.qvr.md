# What information do two descriptions share?

Consider two descriptions of a sentence with an embedded predicate. Both specify
a matrix object and an embedded subject, but only the second requires that the
object be the subject. To capture the sense in which the second description is
more informative, we need to be able to compare the two descriptions
independently of the identifiers used in the two [feature
structures](structures.qvr.md).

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

The first graph *subsumes* the second if we can map the nodes of the first to
those of the second in a way that preserves the relevant constraints. Two
distinct nodes may have the same image. But if we reach the same node along two
paths in the first graph, we must reach the same node along those paths in the
second.

To construct a generalization, we associate each path with the pair of nodes it
reaches in the two graphs. Two paths thus lead to the same node in the
generalization just in case they do so in both graphs.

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
going from the first to the second. In generalizing the two graphs, we retain
only the attributes they share, comparing the two values of each such attribute
in turn.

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

For subsumption to hold, the sort of the second node must be at least as
specific as that of the first. In the generalization we want the least upper
bound of the two sorts. We record each pair of nodes before following any of its
outgoing arcs, so that a path back to this pair takes us to the node we have
already constructed.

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

## Aligning the roots

We compare corresponding roots in the order in which they occur in each
description. This presupposes that the descriptions have the same number of
roots and that both have solutions under the same assumptions about cyclicity.
The [examples involving control](examples/conformance.qvr.md) illustrate how the
comparison can come out differently even when we hold the sorts fixed.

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
