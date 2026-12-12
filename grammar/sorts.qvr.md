# Which refinements are compatible?

Can a sign be both nominal and verbal? To answer this question we need to know
which sorts, if any, the grammar allows to be subtypes of both *nominal* and
*verbal*. We specify a hierarchy by listing strict subtype relations,
distinguishing a structured sort from an atomic symbol that happens to have the
same name—e.g. `Kind("sg")` and `Symbol("sg")`.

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

## Following the hierarchy

Subtyping is reflexive, and `AnySort` is its greatest element. To check a
subtype relation between two declared sorts, we follow the immediate
supertypes of the first and track the sorts we have visited along the path.
[Feature structures](structures.qvr.md) use this hierarchy to combine sort
constraints on a single node.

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

Declaring *a* to be a strict subtype of *b* commits us to excluding *b* as a
subtype of *a*. Since subtyping is reflexive and transitive, this check rules
out both a declaration that *a* is strictly below itself and a sequence of
declarations that together imply as much.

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

In unifying two descriptions we want the most general sort that satisfies both,
i.e. their greatest lower bound in the subtype order. In generalizing them we
want their least upper bound. Reversing the order thus lets us use the same
search in both cases. Apart from the input sorts and `AnySort`, we need consider
only sorts that occur in a declaration.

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

Suppose that *c* and *d* are incomparable and that each is a subtype of both *a*
and *b*. If these are the only common subtypes, requiring that a node be of
sorts *a* and *b* leaves open whether it is of sort *c* or sort *d*. A further
requirement that it be of sort *c* resolves this indeterminacy. We thus collect
all the requirements on a node before looking for a unique bound.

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
inconsistent or they admit several solutions without a unique most general one.
In both cases `meet` returns `D.None`. The corresponding question about
generalization has a different answer for distinct atomic values. Their least
common supertype is `AnySort`.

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
