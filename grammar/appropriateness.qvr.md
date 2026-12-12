# Which attributes can a sign have?

Suppose that (i) the value of `agr` on a sign must be of sort *number* and (ii)
*word* is a subtype of *sign*. It follows that any value we specify for `agr` on
a word must be of sort *number*. Whether we need to specify a value at all
depends on whether we require a total description.

```qvr
import grammar.structures as G
import grammar.sorts as S
import std.data as D

export family Fields : Type deriving (Eq, Show)
    constructor End : Fields
    constructor Field : S.Sort * String * S.Sort * Fields -> Fields

export family Typing : Type deriving (Eq, Show)
    constructor Partial : Typing
    constructor Total : Typing
```

## Inherited restrictions

In declaring an attribute, we specify both the sort at which we introduce it and
the sort of its value. Since a sort may have several supertypes, a value for the
same attribute may need to satisfy several such declarations.

```qvr
define requirements(h : S.Hierarchy, g : G.Graph, i : Int, source : S.Sort, typing : Typing, fields : Fields) : Bool !{} =
    case fields
        End =>
            return true
        Field(owner, k, expected, rest) =>
            let applies <- S.subtype(h, source, owner)
            if applies then
                let edge <- G.follow(g, i, k)
                let ok <- licenses(h, g, edge, expected, typing)
                if ok then
                    requirements(h, g, i, source, typing, rest)
                else
                    return false
            else
                requirements(h, g, i, source, typing, rest)

define licenses(h : S.Hierarchy, g : G.Graph, edge : D.Option[Int], expected : S.Sort, typing : Typing) : Bool !{} =
    case edge
        D.None =>
            Typing.eq(typing, Partial)
        D.Some(j) =>
            let actual <- G.label(g, j)
            S.subtype(h, actual, expected)
```

## Unlicensed attributes

Satisfying the constraints on `agr` leaves open whether the other attributes
are licensed. We check each arc in the [feature structure](structures.qvr.md)
against the declarations for the sort of its source and its supertypes in
[the hierarchy](sorts.qvr.md).

```qvr
define introduced(h : S.Hierarchy, source : S.Sort, key : String, fields : Fields) : Bool !{} =
    case fields
        End =>
            return false
        Field(owner, k, _, rest) =>
            let applies <- S.subtype(h, source, owner)
            if k == key && applies then
                return true
            else
                introduced(h, source, key, rest)

define permitted(h : S.Hierarchy, source : S.Sort, arcs : D.List[String * Int], fields : Fields) : Bool !{} =
    case arcs
        D.Nil =>
            return true
        D.Cons((k, _), rest) =>
            let ok <- introduced(h, source, k, fields)
            if ok then
                permitted(h, source, rest, fields)
            else
                return false
```

## Checking a solution

Identifying two nodes may refine the sort of one of them, in turn changing which
attributes we require at that node. We thus solve the equations before checking
appropriateness. In a total description, for instance, even a node that was
initially a leaf must have an `agr` arc if its sort now requires one. The check
fails if that arc is missing.

```qvr
#! Check the attributes at each node against the declarations it inherits. Every
#! arc must be licensed by a declaration.
export define well_typed(h : S.Hierarchy, cycles : G.Cycles, fields : Fields, typing : Typing, description : G.Graph) : Bool !{} =
    let solved <- G.solve(h, cycles, description)
    case solved
        D.None =>
            return false
        D.Some(g) =>
            let ids <- G.nodes(g)
            validate(g, ids)
where
    define validate(graph : G.Graph, todo : D.Set[Int]) : Bool !{} =
        case todo
            D.SetNil =>
                return true
            D.SetCons(i, rest) =>
                let source <- G.label(graph, i)
                let arcs <- G.outgoing(graph, i)
                let known <- permitted(h, source, arcs, fields)
                let ok <- requirements(h, graph, i, source, typing, fields)
                if known && ok then
                    validate(graph, rest)
                else
                    return false
```
