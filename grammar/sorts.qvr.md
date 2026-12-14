# Which refinements are compatible?

Can a sign be both nominal and verbal? An English gerund such as *Jo's
singing the song* suggests that it can, since the phrase has the external
distribution of a noun phrase and the internal structure of a verb phrase. To
answer the question for a particular grammar, we need to know which sorts, if
any, the grammar allows to be subtypes of both *nominal* and *verbal*.

This module represents a sort hierarchy as a list of declared subtype
relations and provides (i) the subtype test, (ii) a check that the
declarations are acyclic, and (iii) the meet and join of sorts, which
[feature structures](structures.qvr.md) use to combine the sort requirements
on a node and [graph comparison](comparison.qvr.md) uses to generalize them.

## Sorts and declarations

There are three kinds of sort. `AnySort` is the sort of every value, which we
write $\top$. `Kind(a)` is a structured sort named $a$, and `Symbol(a)` is an
atomic value named $a$. We distinguish a structured sort from an atomic symbol
that happens to have the same name: `Kind("sg")` and `Symbol("sg")` are
distinct sorts, and only the former can have subtypes or attributes.

A `Hierarchy` is a finite list of declarations `Below(a, b)`, each of which
states that the kind $a$ is an immediate subtype of the kind $b$. A sort can
be declared below several sorts, and so the hierarchy permits [multiple
inheritance](https://en.wikipedia.org/wiki/Multiple_inheritance).

```qvr
import std.data as D

export family Sort : Type deriving (Eq, Show)
    constructor AnySort : Sort
    constructor Kind : String -> Sort
    constructor Symbol : String -> Sort

export family Hierarchy : Type deriving (Eq, Show)
    constructor Flat : Hierarchy
    constructor Below : String * String * Hierarchy -> Hierarchy
```

## The subtype order

Let $E$ be the set of declared pairs $(a, b)$ and $E^{\ast}$ its
reflexive-transitive closure on names. The subtype relation $\le$ is the least
relation on sorts that satisfies the following three clauses.

$$
x \le \top
\qquad\qquad
x \le x
\qquad\qquad
\mathtt{Kind}(a) \le \mathtt{Kind}(b) \text{ if } (a, b) \in E^{\ast}
$$

A symbol is thus a subtype only of itself and of $\top$, and a kind that no
declaration mentions is comparable only with itself and $\top$. To decide
$\mathtt{Kind}(a) \le \mathtt{Kind}(b)$, we search upward from $a$ through its
immediate supertypes, tracking the sorts already visited along the current
path so that the search terminates even on a cyclic list of declarations.

```qvr
#! Check whether `x` is a subtype of `y`, visiting each named sort at most once
#! along a path.
export define subtype(h : Hierarchy, x : Sort, y : Sort) : Bool !{} =
    case (x, y)
        (_, AnySort) =>
            return true
        (Kind(a), Kind(b)) =>
            let found <- reaches(h, a, b, D.Nil, h)
            return found
        _ =>
            let same <- Sort.eq(x, y)
            return same

define reaches(h : Hierarchy, a : String, b : String, seen : D.List[String], edges : Hierarchy) : Bool !{} =
    if a == b then
        return true
    else
        case edges
            Flat =>
                return false
            Below(child, parent, tail) =>
                let visited <- D.member[String](D.eq_string, parent, seen)
                if a == child && not visited then
                    let up <- reaches(h, parent, b, D.Cons(a, seen), h)
                    if up then
                        return true
                    else
                        reaches(h, a, b, seen, tail)
                else
                    reaches(h, a, b, seen, tail)
```

## Checking strictness

For $\le$ to be a [partial
order](https://ncatlab.org/nlab/show/partial+order), it must be antisymmetric,
and this holds just in case the declarations contain no cycle. Declaring $a$
to be an immediate subtype of $b$ commits us to excluding $b$ as a subtype of
$a$, and so `valid` checks, for each declared pair $(a, b)$, that $b \not\le
a$. Since $\le$ is reflexive and transitive, this single condition rules out
both a declaration that $a$ is below itself and a sequence of declarations
that together imply as much.

```qvr
#! Check the strict subtype declarations for cycles.
export define valid(h : Hierarchy) : Bool !{} =
    check(h, h)

define check(h : Hierarchy, edges : Hierarchy) : Bool !{} =
    case edges
        Flat =>
            return true
        Below(x, y, tail) =>
            let cycle <- subtype(h, Kind(y), Kind(x))
            if cycle then
                return false
            else
                check(h, tail)
```

## Finding a bound

In unifying two descriptions we want the most general sort that satisfies
both, that is, their greatest lower bound in the subtype order. For a finite
set $R$ of required sorts, the *meet* $\bigwedge R$ is the sort $m$ such that

$$
m \le r \text{ for all } r \in R
\qquad \text{and} \qquad
l \le m \text{ for every } l \text{ such that } l \le r \text{ for all } r \in R
$$

In generalizing two descriptions we want their least upper bound, the *join*
$\bigvee R$, which is defined by the same conditions with the order reversed.
Reversing the order thus lets us use the same search in both cases: the flag
`down` selects the direction.

The search has two steps. We first collect the lower (or upper) bounds of $R$
among a finite set of candidates, and we then look for a candidate that is
above (or below) all the others. Restricting attention to the candidates is
sound because a lower bound of two or more sorts is either one of those sorts
or strictly below one of them, and a sort that is strictly below another must
occur as the first member of a declared pair. Thus, apart from the sorts in
$R$ and $\top$, we need consider only sorts that occur in a declaration.

```qvr
define before(h : Hierarchy, down : Bool, x : Sort, y : Sort) : Bool !{} =
    if down then
        subtype(h, x, y)
    else
        subtype(h, y, x)

define bound(h : Hierarchy, down : Bool, requirements : D.List[Sort]) : D.Option[Sort] !{} =
    let names <- endpoints(down, h, D.Cons(AnySort, requirements))
    let options <- candidates(h, down, requirements, names)
    greatest(h, down, options, options)

define endpoints(down : Bool, edges : Hierarchy, names : D.List[Sort]) : D.List[Sort] !{} =
    case edges
        Flat =>
            return names
        Below(child, parent, tail) =>
            if down then
                endpoints(down, tail, D.Cons(Kind(child), names))
            else
                endpoints(down, tail, D.Cons(Kind(parent), names))

define candidates(h : Hierarchy, down : Bool, requirements : D.List[Sort], names : D.List[Sort]) : D.List[Sort] !{} =
    case names
        D.Nil =>
            return D.Nil
        D.Cons(c, tail) =>
            let more <- candidates(h, down, requirements, tail)
            let fits <- dominates(h, not down, c, requirements)
            if fits then
                return D.Cons(c, more)
            else
                return more
```

## More than two constraints

Suppose that $c$ and $d$ are incomparable and that each is a subtype of both
$a$ and $b$. If these are the only common subtypes, requiring that a node be
of sorts $a$ and $b$ leaves open whether it is of sort $c$ or sort $d$: the
set $\lbrace a, b \rbrace$ has two maximal lower bounds and thus no meet. A
further requirement that the node be of sort $c$ resolves this
indeterminacy, since $\bigwedge \lbrace a, b, c \rbrace = c$.

Meets of this kind do not decompose into binary steps: $(a \wedge b) \wedge c$
is undefined though $\bigwedge \lbrace a, b, c \rbrace$ is not. We thus
collect all the requirements on a node before looking for a unique bound.
The meet of the empty set is $\top$, and the meet of a single sort is that
sort.

```qvr
#! Find the meet of all the sorts required at a node. The meet may exist even
#! when a pair of the requirements leaves a choice between incomparable lower
#! bounds.
export define meet_all(h : Hierarchy, requirements : D.List[Sort]) : D.Option[Sort] !{} =
    case requirements
        D.Nil =>
            return D.Some(AnySort)
        D.Cons(x, D.Nil) =>
            return D.Some(x)
        _ =>
            bound(h, true, requirements)

define greatest(h : Hierarchy, down : Bool, all : D.List[Sort], rest : D.List[Sort]) : D.Option[Sort] !{} =
    case rest
        D.Nil =>
            return D.None
        D.Cons(candidate, tail) =>
            let ok <- dominates(h, down, candidate, all)
            if ok then
                return D.Some(candidate)
            else
                greatest(h, down, all, tail)

define dominates(h : Hierarchy, down : Bool, candidate : Sort, xs : D.List[Sort]) : Bool !{} =
    case xs
        D.Nil =>
            return true
        D.Cons(x, tail) =>
            let ok <- before(h, down, x, candidate)
            if ok then
                dominates(h, down, candidate, tail)
            else
                return false
```

## Failure and underspecification

Failure to find a meet has two possible sources. Either the requirements are
inconsistent, in that they have no common subtype, or they admit several
maximal common subtypes without a unique most general one. In both cases
`meet` returns `D.None`.

A hierarchy in which the second source of failure never arises is [bounded
complete](https://en.wikipedia.org/wiki/Bounded_complete_poset): every set of
sorts with a lower bound has a greatest one. This is the condition that
[Carpenter (1992)](https://doi.org/10.1017/CBO9780511530098) imposes on type
hierarchies, stated there for the dual order. One might object that the
module should enforce the condition when a hierarchy is declared. While doing
so would make unification fail only on inconsistency, it would also reject
hierarchies whose problematic pairs never co-occur on a node, and so we leave
the condition unchecked and report the failure at the point where a
description requires the missing meet. The order of the declarations cannot
resolve a choice between incomparable bounds.

Joins fail less often, because $\top$ is an upper bound of every set of
sorts. The join of two distinct symbols, for instance, is $\top$. But a join
can still be undefined: in the hierarchy above, $c$ and $d$ have the two
minimal upper bounds $a$ and $b$.

```qvr
#! Return the most general common subtype if it is unique. The order of the
#! declarations cannot resolve a choice between incomparable bounds.
#! example "multiple inheritance":
#!     expect meet(Below("c", "a", Below("c", "b", Flat)), Kind("a"), Kind("b")) == D.Some(Kind("c"))
#!     expect meet(Below("c", "a", Below("c", "b", Below("d", "a", Below("d", "b", Flat)))), Kind("a"), Kind("b")) == D.None
#!     expect meet(Flat, Symbol("a"), Kind("a")) == D.None
#!     expect not valid(Below("x", "y", Below("y", "x", Flat)))
export define meet(h : Hierarchy, x : Sort, y : Sort) : D.Option[Sort] !{} =
    meet_all(h, D.Cons(x, D.Cons(y, D.Nil)))

#! Find the least common supertype in the same hierarchy.
#! example "a common supertype":
#!     expect join(Below("a", "p", Below("b", "p", Flat)), Kind("a"), Kind("b")) == D.Some(Kind("p"))
#!     expect join(Flat, Symbol("sg"), Symbol("pl")) == D.Some(AnySort)
export define join(h : Hierarchy, x : Sort, y : Sort) : D.Option[Sort] !{} =
    bound(h, false, D.Cons(x, D.Cons(y, D.Nil)))
```

For the use of meets in solving a description, see [feature
structures](structures.qvr.md), and for the use of joins, see [graph
comparison](comparison.qvr.md). [Appropriateness](appropriateness.qvr.md)
uses the subtype test to decide which attribute declarations a node inherits.
The [structure sharing examples](examples/conformance.qvr.md) test the case
of three requirements imposed in either order.

## References

- Carpenter, B. (1992). *The logic of typed feature structures: With applications to unification grammars, logic programs and constraint resolution*. Cambridge University Press. [doi:10.1017/CBO9780511530098](https://doi.org/10.1017/CBO9780511530098)
