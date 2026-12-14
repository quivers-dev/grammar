# How far away can an object be?

In *the song, Jo sang*, the topic is the object of the matrix predicate. In
*the song, Bo thinks Jo sang*, it is the object of the complement, and in
*the song, Mo said Bo thinks Jo sang*, the object of that complement's
complement. How can we state what these dependencies have in common without
specifying how deeply the object is embedded?

Following [Kaplan and Maxwell (1988,
§§1–2)](https://doi.org/10.3115/991635.991695), we can use a [regular
expression](https://en.wikipedia.org/wiki/Regular_expression) over
attributes, an approach known as *functional uncertainty*. In this case, the
relevant paths consist of zero or more occurrences of `comp` followed by a
single occurrence of `obj`.

This module provides regular path expressions and their evaluation on a
finite [feature structure](structures.qvr.md) whose equations we have already
solved. That is, we ask whether a path that matches an expression exists in a
given graph. Constructing a graph that satisfies a set of functional
uncertainty equations is a separate problem, which this module does not
address.

## Path expressions

A path expression is a term of the following grammar, where $k$ ranges over
attributes.

$$
\rho \ ::= \ \varepsilon \quad | \quad k \quad | \quad \rho + \rho \quad | \quad \rho\,\rho \quad | \quad \rho^{\ast}
$$

Each expression denotes a set of paths $L(\rho) \subseteq
\mathrm{Attr}^{\ast}$ in the usual way: $L(\varepsilon)$ contains only the
empty path, $L(k)$ only the one-step path $k$, and sum, concatenation, and
[star](https://en.wikipedia.org/wiki/Kleene_star) denote union,
concatenation, and iteration. The constructors `Epsilon`, `Step`, `Either`,
`Then`, and `Star` correspond to the five productions. The dependency above
is the expression $\mathtt{comp}^{\ast}\, \mathtt{obj}$.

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

We evaluate an expression on a set of nodes and not on a single node, since
alternatives and iteration can lead from one node to several. For a set $S
\subseteq Q$, let $R_\rho(S)$ be the set of nodes reachable from some node of
$S$ along some path in $L(\rho)$.

$$
R_\rho(S) = \lbrace \delta^{\ast}(q, \pi) : q \in S,\ \pi \in L(\rho),\ \delta^{\ast}(q, \pi) \text{ is defined} \rbrace
$$

For a single attribute, each node at which we start determines at most one
value. Since distinct nodes may share this value, the set of nodes we reach
may be smaller than the set we started with.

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

The set $R_\rho(S)$ can be computed by recursion on $\rho$ without
enumerating $L(\rho)$, which may be infinite.

$$
\begin{aligned}
R_\varepsilon(S) &= S &
R_k(S) &= \lbrace \delta(q, k) : q \in S \rbrace \\
R_{\rho + \sigma}(S) &= R_\rho(S) \cup R_\sigma(S) &
R_{\rho\sigma}(S) &= R_\sigma(R_\rho(S)) \\
R_{\rho^{\ast}}(S) &= \bigcup_{n \ge 0} R_\rho^{\,n}(S)
\end{aligned}
$$

To interpret `Then(p, q)`, we follow `q` from each node we can reach by
following `p`. For `Either(p, q)`, we follow both from the same set of nodes
and take the union of the results.

In the case of `Star(p)`, we can always take zero steps, so the starting
nodes themselves belong to the result. We then follow `p` from the nodes
added in the previous round and add whichever of the results are not yet
present, stopping when a round adds nothing. Because the result only grows
and is bounded by the finite set $Q$, this computes the union above in at
most $|Q|$ rounds. The procedure terminates on a cyclic graph, and it
terminates even if `p` itself admits the empty path.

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

A functional uncertainty equation relates the value of an uncertain path to
another value. On the existential reading of the equation, it suffices that
one of the paths matching $\mathtt{comp}^{\ast}\, \mathtt{obj}$ and one of
the paths matching the description of the topic lead to the same node. For
roots $q_a$ and $q_b$ and expressions $\rho$ and $\sigma$, the test is

$$
R_\rho(\lbrace q_a \rbrace) \cap R_\sigma(\lbrace q_b \rbrace) \ne \varnothing
$$

The operation `endpoints` computes $R_\rho(\lbrace q_a \rbrace)$ for the root
at a given position, and `coincides` decides the test. The [example with a
cycle](examples/conformance.qvr.md) illustrates how we can establish this
identity even when infinitely many paths match the first expression.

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

The test generalizes [`shared`](structures.qvr.md), which decides the same
question for two fixed paths: a fixed path is the concatenation of its steps,
and its set of endpoints has at most one member. For the comparison of whole
graphs, as opposed to the values of particular paths, see [graph
comparison](comparison.qvr.md).

## References

- Kaplan, R. M., & Maxwell, J. T., III. (1988). An algorithm for functional uncertainty. *Proceedings of the 12th International Conference on Computational Linguistics*, 1, 297–302. [doi:10.3115/991635.991695](https://doi.org/10.3115/991635.991695)
