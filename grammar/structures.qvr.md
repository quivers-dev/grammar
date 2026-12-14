# Which paths have the same value?

Suppose that the object of a matrix predicate also serves as the subject of an
embedded predicate, as in *Jo persuaded Bo to leave*. Specifying that both
arguments are third person leaves open whether they are the same argument.
Identifying the two paths in a [feature
structure](https://en.wikipedia.org/wiki/Feature_structure) makes a stronger
prediction: any further constraint we impose on the object must also hold of
the embedded subject.

This module represents feature structures as rooted, labeled graphs and
provides (i) a description language of sort, arc, and identity facts, (ii) a
solver that turns a description into the graph it describes or reports that
there is none, (iii) unification at a root or at the value of a path, and
(iv) projection onto the part of a graph reachable from a node.

## Graphs and descriptions

Following [Kasper and Rounds (1986)](https://doi.org/10.3115/981131.981166)
and [Carpenter (1992)](https://doi.org/10.1017/CBO9780511530098), we take a
feature structure over attributes $\mathrm{Attr}$ and
[sorts](sorts.qvr.md) $\mathrm{Sort}$ to be a tuple

$$
F = (Q,\ \bar{q},\ \theta,\ \delta)
\qquad \theta : Q \to \mathrm{Sort}
\qquad \delta : Q \times \mathrm{Attr} \rightharpoonup Q
$$

wherein $Q$ is a finite set of nodes, $\bar{q} = \langle q_0, \ldots, q_{m-1}
\rangle$ is a nonempty sequence of roots, $\theta$ assigns each node a sort,
and $\delta$ is a partial function that gives the value of an attribute at a
node. Every node must be reachable from some root. Because $\delta$ is a
function of the node and the attribute, the graph is deterministic: a node
has at most one value for each attribute.

We allow several roots, following [Wintner and Francez (1995,
§§2–3)](https://aclanthology.org/1995.iwpt-1.33/), so that a single
*multirooted* structure can represent a rule. We order the roots so that we
can refer separately to each daughter and to the mother, and structure shared
between two roots expresses what the rule requires them to have in common.

A description of a graph is a list of facts about nodes, which are named by
integers local to the description.

- `Typed(i, s)` requires that $\theta(i) \le s$.
- `Arc(i, k, j)` requires that $\delta(i, k) = j$.
- `Same(i, j)` requires that $i$ and $j$ be the same node.

A `Graph` pairs a list of roots with a list of facts, and `rooted` builds a
graph with the single root $0$. The type `Cycles` names the two policies on
cyclic graphs that we discuss [below](#cycles-and-sharing).

```qvr
import std.data as D
import grammar.sorts as S

export family Fact : Type deriving (Eq, Show)
    constructor Typed : Int * S.Sort -> Fact
    constructor Arc : Int * String * Int -> Fact
    constructor Same : Int * Int -> Fact

export family Graph : Type deriving (Eq, Show)
    constructor Roots : D.List[Int] * D.List[Fact] -> Graph

export family Cycles : Type deriving (Eq, Show)
    constructor Acyclic : Cycles
    constructor Rational : Cycles

export define rooted(facts : D.List[Fact]) : Graph !{} =
    return Roots(D.Cons(0, D.Nil), facts)
```

## Reading a solved graph

The value of a path $\pi = k_1 \cdots k_n$ from a node $q$ is obtained by
iterating $\delta$.

$$
\delta^{\ast}(q, \varepsilon) = q
\qquad\qquad
\delta^{\ast}(q, k\pi) = \delta^{\ast}(\delta(q, k), \pi)
$$

The operations `label`, `follow`, and `walk` compute $\theta$, $\delta$, and
$\delta^{\ast}$ on a graph whose description has been solved. If we leave a
node's sort unspecified, the node is still available as a value of sort
$\top$. But if we leave an attribute unspecified, a path through that
attribute is undefined. Thus, finding that two paths are both undefined does
not establish that they have the same value.

```qvr
export define label(g : Graph, id : Int) : S.Sort !{} =
    let Roots(_, facts) = g
    find_sort(id, facts)

define find_sort(id : Int, xs : D.List[Fact]) : S.Sort !{} =
    case xs
        D.Nil =>
            return S.AnySort
        D.Cons(Typed(n, t), _) if n == id =>
            return t
        D.Cons(_, rest) =>
            find_sort(id, rest)

export define follow(g : Graph, id : Int, attribute : String) : D.Option[Int] !{} =
    let Roots(_, facts) = g
    find_arc(id, attribute, facts)

define find_arc(id : Int, key : String, facts : D.List[Fact]) : D.Option[Int] !{} =
    case facts
        D.Nil =>
            return D.None
        D.Cons(Arc(n, k, target), _) if n == id && k == key =>
            return D.Some(target)
        D.Cons(_, rest) =>
            find_arc(id, key, rest)

export define walk(g : Graph, id : Int, path : D.List[String]) : D.Option[Int] !{} =
    case path
        D.Nil =>
            return D.Some(id)
        D.Cons(k, rest) =>
            let step <- follow(g, id, k)
            case step
                D.None =>
                    return D.None
                D.Some(target) =>
                    walk(g, target, rest)
```

## Root positions and node names

Solving an equation may change the name of a node serving as a root. Since we
keep the roots in the same order, we can still refer to the second daughter by
its position after unifying the first with a lexical entry. The operation
`at` evaluates $\delta^{\ast}(q_p, \pi)$ for the root at position $p$, and
`shared` decides the path equation

$$
q_a \cdot \pi \doteq q_b \cdot \pi'
\iff
\delta^{\ast}(q_a, \pi) \text{ and } \delta^{\ast}(q_b, \pi') \text{ are defined and equal}
$$

which is the sense in which two paths have the same value, as opposed to two
values of the same sort. The operation `outgoing` lists the attributes
defined at a node together with their values.

```qvr
#! Look up a root by its position in the description, which is invariant under
#! renaming.
export define at(g : Graph, position : Int, path : D.List[String]) : D.Option[Int] !{} =
    let Roots(roots, _) = g
    let start <- D.nth[Int](roots, position)
    case start
        D.None =>
            return D.None
        D.Some(id) =>
            walk(g, id, path)

export define shared(g : Graph, a : Int, p : D.List[String], b : Int, q : D.List[String]) : Bool !{} =
    let x <- at(g, a, p)
    let y <- at(g, b, q)
    case (x, y)
        (D.Some(i), D.Some(j)) =>
            return i == j
        _ =>
            return false

# Even when the graph contains a cycle, we can enumerate the vertices reachable
# from the roots.
export define outgoing(g : Graph, id : Int) : D.List[String * Int] !{} =
    let Roots(_, facts) = g
    fields(id, facts)
where
    define fields(n : Int, xs : D.List[Fact]) : D.List[String * Int] !{} =
        case xs
            D.Nil =>
                return D.Nil
            D.Cons(Arc(i, k, j), rest) if n == i =>
                let more <- fields(n, rest)
                return D.Cons((k, j), more)
            D.Cons(_, rest) =>
                fields(n, rest)
```

## Identifying nodes

Node identifiers are local to a description. To combine two descriptions, we
shift the identifiers in one beyond the range used by the other, so that the
two sets of names are disjoint. When an equation requires two nodes to be
identical, we replace the second identifier with the first throughout the
graph, including in the list of roots.

```qvr
family Renaming : Type
    constructor Shift : Int -> Renaming
    constructor Identify : Int * Int -> Renaming

define rename(r : Renaming, i : Int) : Int !{} =
    case r
        Shift(delta) =>
            return i + delta
        Identify(a, b) if i == a =>
            return b
        _ =>
            return i

define rename_roots(r : Renaming, xs : D.List[Int]) : D.List[Int] !{} =
    case xs
        D.Nil =>
            return D.Nil
        D.Cons(i, rest) =>
            let x <- rename(r, i)
            let more <- rename_roots(r, rest)
            return D.Cons(x, more)

define rename_facts(r : Renaming, xs : D.List[Fact]) : D.List[Fact] !{} =
    case xs
        D.Nil =>
            return D.Nil
        D.Cons(f, rest) =>
            let more <- rename_facts(r, rest)
            case f
                Typed(i, t) =>
                    let n <- rename(r, i)
                    return D.Cons(Typed(n, t), more)
                Arc(i, k, j) =>
                    let a <- rename(r, i)
                    let b <- rename(r, j)
                    return D.Cons(Arc(a, k, b), more)
                Same(i, j) =>
                    let a <- rename(r, i)
                    let b <- rename(r, j)
                    return D.Cons(Same(a, b), more)
```

## Functionality

If we identify $i$ and $j$, what happens to the values of `head` at $i$ and
$j$? Since $\delta$ is a function, we must identify these values as well. The
nodes that a description forces to be identical are thus given by the least
equivalence relation $\approx$ that contains the `Same` facts and is closed
under the following rule.

$$
\frac{i \approx i' \qquad \delta(i, k) = j \qquad \delta(i', k) = j'}{j \approx j'}
$$

This is the least [congruence](https://en.wikipedia.org/wiki/Congruence_relation)
generated by the equations, and the solved graph is the quotient of the
description by it. The operation `quotient` computes it by rewriting. It
applies one identification at a time, renaming throughout, and whenever a
node has two arcs for the same attribute with distinct targets it adds the
identification of those targets. Each identification of distinct nodes
reduces the number of nodes in the graph, so the procedure terminates even
if the graph contains a cycle.

```qvr
define quotient(roots : D.List[Int], facts : D.List[Fact], todo : D.List[Fact]) : Graph !{} =
    case todo
        D.Nil =>
            return Roots(roots, facts)
        D.Cons(Same(i, j), _) if i != j =>
            let ns <- rename_roots(Identify(j, i), roots)
            let fs <- rename_facts(Identify(j, i), facts)
            quotient(ns, fs, fs)
        D.Cons(Arc(i, k, j), rest) =>
            let other <- find_arc(i, k, rest)
            case other
                D.Some(n) if j != n =>
                    quotient(roots, facts, D.Cons(Same(j, n), rest))
                _ =>
                    quotient(roots, facts, rest)
        D.Cons(_, rest) =>
            quotient(roots, facts, rest)
```

## Collecting sort requirements

Once we have closed the equations under functionality, we know which sort
requirements apply to the same node. The sort of a node in the solved graph is
the [meet](sorts.qvr.md) of all the sorts that the description requires of
the nodes identified with it.

$$
\theta([i]) = \bigwedge \lbrace s : \mathtt{Typed}(j, s) \text{ is a fact and } j \approx i \rbrace
$$

The description has no solution if this meet does not exist. We compute the
meet of all the requirements at once and not pairwise, since a set of sorts
can have a meet though some pair of its members does not. The same pass
retains a single copy of each arc and discards the identity facts, which the
quotient has already applied.

```qvr
define gather(i : Int, facts : D.List[Fact], requirements : D.List[S.Sort]) : D.List[S.Sort] * D.List[Fact] !{} =
    case facts
        D.Nil =>
            let empty : D.List[Fact] = D.Nil
            return (requirements, empty)
        D.Cons(Typed(j, u), tail) if i == j =>
            gather(i, tail, D.Cons(u, requirements))
        D.Cons(f, tail) =>
            let (types, rest) <- gather(i, tail, requirements)
            return (types, D.Cons(f, rest))

define coalesce(h : S.Hierarchy, todo : D.List[Fact], facts : D.List[Fact]) : D.Option[D.List[Fact]] !{} =
    case todo
        D.Nil =>
            return D.Some(facts)
        D.Cons(Typed(i, t), rest) =>
            let (types, others) <- gather(i, rest, D.Cons(t, D.Nil))
            let combined <- S.meet_all(h, types)
            case combined
                D.Some(u) =>
                    coalesce(h, others, D.Cons(Typed(i, u), facts))
                D.None =>
                    return D.None
        D.Cons(Arc(i, k, j), rest) =>
            let prior <- find_arc(i, k, facts)
            case prior
                D.Some(_) =>
                    coalesce(h, rest, facts)
                D.None =>
                    coalesce(h, rest, D.Cons(Arc(i, k, j), facts))
        D.Cons(Same(_, _), rest) =>
            coalesce(h, rest, facts)
```

## Cycles and sharing

If two daughters agree, following `head.agr` from either daughter may take us
to the same node. This is an instance of
*reentrancy*, wherein two distinct paths have the same value. Reentrancy
makes the graph a directed acyclic graph that is not a tree, but it does not
by itself make the graph cyclic. A cycle arises only when some nonempty path
leads from a node back to that node.

$$
\delta^{\ast}(q, \pi) = q \quad \text{for some } q \in Q \text{ and } \pi \ne \varepsilon
$$

To establish that a graph contains a cycle, we must thus reach a node twice
along a single path. We keep track separately of the nodes on the current
path and the nodes we have visited anywhere in the graph, and only the former
signal a cycle.

The two policies differ in whether a cycle is an error. `Acyclic` rejects any
graph with a cycle. `Rational` accepts it, where the name reflects the fact
that a cyclic graph unfolds into an infinite tree with finitely many distinct
subtrees. Both policies require atomic symbols to be leaves: a node of sort
`Symbol(a)` has no outgoing arcs.

```qvr
define identifiers(xs : D.List[Fact], ids : D.List[Int]) : D.List[Int] !{} =
    case xs
        D.Nil =>
            return ids
        D.Cons(Arc(i, _, j), rest) =>
            identifiers(rest, D.Cons(i, D.Cons(j, ids)))
        D.Cons(Same(i, j), rest) =>
            identifiers(rest, D.Cons(i, D.Cons(j, ids)))
        D.Cons(Typed(i, _), rest) =>
            identifiers(rest, D.Cons(i, ids))

define nonnegative(i : Int) : Bool !{} =
    return i >= 0

define visit(g : Graph, cycles : Cycles, todo : D.List[Int], stack : D.List[Int], seen : D.Set[Int]) : D.Option[D.Set[Int]] !{} =
    case todo
        D.Nil =>
            return D.Some(seen)
        D.Cons(i, rest) =>
            let cycle <- D.member[Int](D.eq_int, i, stack)
            let finite <- Cycles.eq(cycles, Acyclic)
            let old <- D.set_member[Int](D.ord_int, i, seen)
            if finite && cycle then
                return D.None
            else
                if old then
                    visit(g, cycles, rest, stack, seen)
                else
                    let edges <- outgoing(g, i)
                    let kind <- label(g, i)
                    case (kind, edges)
                        (S.Symbol(_), D.Cons(_, _)) =>
                            return D.None
                        _ =>
                            let children <- D.List.map[String * Int, Int](target, edges)
                            let known <- D.set_insert[Int](D.ord_int, i, seen)
                            let below <- visit(g, cycles, children, D.Cons(i, stack), known)
                            case below
                                D.None =>
                                    return D.None
                                D.Some(done) =>
                                    visit(g, cycles, rest, stack, done)
where
    define target(pair : String * Int) : Int !{} =
        return pair[1]
```

## Solving a description

A description $\Phi$ with roots $\bar{q}$ has a solution under a hierarchy
and a policy on cycles just in case the following conditions hold.

1. The list of roots is nonempty, the hierarchy is
   [valid](sorts.qvr.md), and every node identifier is nonnegative.
2. The meet of the sort requirements exists at every node of the quotient.
3. No symbol has an outgoing arc, and under `Acyclic` no cycle is reachable
   from a root.
4. Every node that the description mentions is reachable from a root.

When they hold, `solve` returns the quotient graph, in which each node bears
at most one sort fact and at most one arc for each attribute. This graph is
the least informative graph that satisfies $\Phi$, in the sense of the
subsumption order defined in [graph comparison](comparison.qvr.md). Which
attributes a node of a particular sort can bear is a further question,
addressed in the discussion of [appropriateness](appropriateness.qvr.md).

```qvr
#! Close the equations under functionality and check reachability, sort
#! compatibility, and the policy on cycles. An atomic symbol must be a leaf.
export define solve(h : S.Hierarchy, cycles : Cycles, g : Graph) : D.Option[Graph] !{} =
    let Roots(roots, facts) = g
    let ids <- identifiers(facts, roots)
    let positive <- D.all[Int](nonnegative, ids)
    let ok <- S.valid(h)
    case roots
        D.Cons(_, _) if ok && positive =>
            let Roots(rs, fs) <- quotient(roots, facts, facts)
            let result <- coalesce(h, fs, D.Nil)
            case result
                D.None =>
                    return D.None
                D.Some(xs) =>
                    let graph = Roots(rs, xs)
                    let visited <- visit(graph, cycles, rs, D.Nil, D.SetNil)
                    case visited
                        D.None =>
                            return D.None
                        D.Some(seen) =>
                            let ids_seen <- nodes(graph)
                            let all <- D.set_subset[Int](D.ord_int, ids_seen, seen)
                            if all then
                                return D.Some(graph)
                            else
                                return D.None
        _ =>
            return D.None
```

## Unification at a root or a path

The unification $F \sqcup G$ of two feature structures is the least
informative structure that both subsume. It can be computed by solving the
union of their descriptions together with one further fact, which identifies
the root of one with a node of the other.

$$
F \sqcup_{p, \pi} G = \mathrm{solve}\bigl(\Phi_F \cup \Phi_G' \cup \lbrace \mathtt{Same}(\delta_F^{\ast}(q_p, \pi),\ r_G') \rbrace\bigr)
$$

Here $\Phi_G'$ is the description of $G$ with its node names shifted past
those of $F$, and $r_G'$ is its single root. To combine a lexical description
with a rule, we can identify its root with a particular daughter using
`unify_at`, which takes $\pi = \varepsilon$. We can also identify it with the
value of a path starting at that daughter using `unify_path`, provided that
the path is already defined in $F$. Both operations fail if either input
lacks a solution, if the input $G$ has more than one root, or if the combined
description lacks a solution.

In either case, the refinement applies to all paths that end at the same
node, and the roots of $F$ keep their positions. The [agreement
example](examples/conformance.qvr.md) illustrates how a constraint on the
subject can thereby constrain the predicate. The operation `unify` is the
special case in which $F$ too has a single root.

```qvr
#! Unify the input with the selected root of the rule, preserving the other
#! roots and any structure they share with it.
export define unify_at(h : S.Hierarchy, cycles : Cycles, context : Graph, position : Int, input : Graph) : D.Option[Graph] !{} =
    unify_path(h, cycles, context, position, D.Nil, input)

#! Unify the input with the value of a path from the selected root, preserving
#! reentrancies.
export define unify_path(h : S.Hierarchy, cycles : Cycles, context : Graph, position : Int, path : D.List[String], input : Graph) : D.Option[Graph] !{} =
    let left <- solve(h, cycles, context)
    let right <- solve(h, cycles, input)
    case (left, right)
        (D.Some(Roots(rs, fs)), D.Some(Roots(D.Cons(j, D.Nil), gs))) =>
            let first <- at(Roots(rs, fs), position, path)
            let ids <- identifiers(fs, rs)
            let maximum <- D.maximum[Int](D.ord_int, ids)
            case (first, maximum)
                (D.Some(i), D.Some(n)) =>
                    let fresh <- rename_facts(Shift(n + 1), gs)
                    let facts <- D.append[Fact](fs, fresh)
                    solve(h, cycles, Roots(rs, D.Cons(Same(i, j + n + 1), facts)))
                _ =>
                    return D.None
        _ =>
            return D.None

export define unify(h : S.Hierarchy, cycles : Cycles, left : Graph, right : Graph) : D.Option[Graph] !{} =
    let Roots(rs, _) = left
    case rs
        D.Cons(_, D.Nil) =>
            unify_at(h, cycles, left, 0, right)
        _ =>
            return D.None
```

## Projecting the result

Having combined a functor with its argument, we may be interested only in the
description of the result. The projection of a solved graph onto a node $q$
retains precisely the nodes reachable from $q$, including any of these nodes
that the result shares with the argument.

$$
\mathrm{proj}(F, q) = \bigl(\lbrace \delta^{\ast}(q, \pi) : \pi \in \mathrm{Attr}^{\ast} \rbrace,\ \langle q \rangle,\ \theta,\ \delta\bigr)
$$

The operation `project` returns `D.None` if the graph does not mention $q$,
and `nodes` returns the set of all node names in a graph.

```qvr
#! Project a solved graph onto the subgraph reachable from one node.
export define project(g : Graph, id : Int) : D.Option[Graph] !{} =
    let Roots(rs, fs) = g
    let ids <- identifiers(fs, rs)
    let exists <- D.member[Int](D.eq_int, id, ids)
    if exists then
        let roots = D.Cons(id, D.Nil)
        let visited <- visit(g, Rational, roots, D.Nil, D.SetNil)
        case visited
            D.Some(known) =>
                let subset <- restrict(known, fs)
                return D.Some(Roots(roots, subset))
            D.None =>
                return D.None
    else
        return D.None
where
    define restrict(seen : D.Set[Int], xs : D.List[Fact]) : D.List[Fact] !{} =
        case xs
            D.Nil =>
                return D.Nil
            D.Cons(f, rest) =>
                let tail <- restrict(seen, rest)
                let source <- origin(f)
                let live <- D.set_member[Int](D.ord_int, source, seen)
                if live then
                    return D.Cons(f, tail)
                else
                    return tail
    define origin(f : Fact) : Int !{} =
        case f
            Typed(i, _) =>
                return i
            Arc(i, _, _) =>
                return i
            Same(i, _) =>
                return i

#! Return all the vertices of a solved graph, including any roots that are
#! leaves.
export define nodes(g : Graph) : D.Set[Int] !{} =
    let Roots(roots, facts) = g
    let ids <- identifiers(facts, roots)
    D.set_from_list[Int](D.ord_int, ids)
```

The operations here build and combine graphs. To ask whether one graph is at
least as informative as another, or what two graphs have in common, see
[graph comparison](comparison.qvr.md). To check a graph against declarations
of which sorts bear which attributes, see
[appropriateness](appropriateness.qvr.md), and to query it with a regular
expression over attributes, see [path queries](paths.qvr.md). For
descriptions whose values are all atomic, [feature bundles](features.qvr.md)
provide the same order with less machinery.

## References

- Carpenter, B. (1992). *The logic of typed feature structures*. Cambridge University Press. [doi:10.1017/CBO9780511530098](https://doi.org/10.1017/CBO9780511530098)
- Kasper, R. T., & Rounds, W. C. (1986). A logical semantics for feature structures. *Proceedings of the 24th Annual Meeting of the Association for Computational Linguistics*, 257–266. [doi:10.3115/981131.981166](https://doi.org/10.3115/981131.981166)
- Wintner, S., & Francez, N. (1995). Parsing with typed feature structures. *Proceedings of the Fourth International Workshop on Parsing Technologies*, 273–287. [aclanthology.org/1995.iwpt-1.33](https://aclanthology.org/1995.iwpt-1.33/)
