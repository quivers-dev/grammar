# How far away can an object be?

A topic might be the object of the matrix predicate, the object of its
complement, the object of that complement’s complement, etc. How can we state
what these dependencies have in common without specifying how deeply the object
is embedded?

Following [Kaplan and Maxwell (1988,
§§1–2)](https://aclanthology.org/C88-1060/), we can use a regular expression
over attributes. In this case, the relevant paths consist of zero or more
occurrences of `comp` followed by a single occurrence of `obj`.

We ask whether a path satisfying this description exists in a finite [feature
structure](structures.qvr.md) whose equations we have already solved. Constructing a graph that satisfies a set of
functional uncertainty equations is a separate problem.

```qvr
import grammar.structures as G
import std.data as D

export family Path : Type deriving (Eq, Show)
    constructor Epsilon : Path
    constructor Step : String -> Path
    constructor Either : Path * Path -> Path
    constructor Then : Path * Path -> Path
    constructor Star : Path -> Path
```

## A single step

Each node at which we start determines at most one value for a given attribute.
Since distinct nodes may share this value, the set of nodes we reach may be
smaller than the set we started with.

```qvr
define advance(g : G.Graph, k : String, todo : D.Set[Int], targets : D.Set[Int]) : D.Set[Int] !{} =
    case todo
        D.SetNil =>
            return targets
        D.SetCons(i, rest) =>
            let next <- G.follow(g, i, k)
            case next
                D.None =>
                    advance(g, k, rest, targets)
                D.Some(j) =>
                    let more <- D.set_insert[Int](D.ord_int, j, targets)
                    advance(g, k, rest, more)
```

## Iteration

To interpret `Then(p, q)`, we follow `q` from each node we can reach by
following `p`. For `Either(p, q)`, we follow both paths from the same set of
nodes and take the union of the results.

In the case of `Star(p)`, we can always take zero steps, so the starting nodes
themselves belong to the result. We then follow `p` from each node as we add it
to the result. This procedure terminates on a finite graph even if `p` itself
admits the empty path.

```qvr
define run(g : G.Graph, path : Path, sources : D.Set[Int]) : D.Set[Int] !{} =
    case path
        Epsilon =>
            return sources
        Step(k) =>
            advance(g, k, sources, D.SetNil)
        Either(a, b) =>
            let left <- run(g, a, sources)
            let right <- run(g, b, sources)
            D.set_union[Int](D.ord_int, left, right)
        Then(a, b) =>
            let middle <- run(g, a, sources)
            run(g, b, middle)
        Star(p) =>
            saturate(p, sources, sources)
where
    define saturate(body : Path, fringe : D.Set[Int], seen : D.Set[Int]) : D.Set[Int] !{} =
        case fringe
            D.SetNil =>
                return seen
            _ =>
                let reached <- run(g, body, fringe)
                let fresh <- D.set_difference[Int](D.ord_int, reached, seen)
                let known <- D.set_union[Int](D.ord_int, fresh, seen)
                saturate(body, fresh, known)
```

## Testing an identity

On the existential reading of the equation, it suffices that one of the paths
matching `comp* obj` and one of the paths matching the description of the topic
lead to the same node. The [example with a cycle](examples/conformance.qvr.md)
illustrates how we can establish this identity even when infinitely many paths
match the first expression.

```qvr
#! Return the set of endpoints reachable along a matching path from the root at
#! the given position. The set is empty if the position is out of range.
export define endpoints(g : G.Graph, position : Int, path : Path) : D.Set[Int] !{} =
    let root <- G.at(g, position, D.Nil)
    case root
        D.None =>
            return D.SetNil
        D.Some(i) =>
            run(g, path, D.SetCons(i, D.SetNil))

#! Check whether the two path expressions have at least one endpoint in common.
export define coincides(g : G.Graph, a : Int, left : Path, b : Int, right : Path) : Bool !{} =
    let from_a <- endpoints(g, a, left)
    let from_b <- endpoints(g, b, right)
    let common <- D.set_intersection[Int](D.ord_int, from_a, from_b)
    case common
        D.SetNil =>
            return false
        _ =>
            return true
```
