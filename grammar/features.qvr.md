# When do two descriptions agree?

A noun phrase specified for number may be underspecified for person. If we
require this noun phrase to agree with an expression specified for person but
underspecified for number, we can infer the values of both features for both
expressions. Unifying their descriptions gives us precisely this information.
Unification fails if the two descriptions impose inconsistent requirements on
the same feature, as they would if one required singular number and the other
plural number.

We assume here that each attribute takes an atomic value. To allow that value to
have attributes of its own, or to require that two paths lead to the same value,
we can use [feature structures](structures.qvr.md).

```qvr
import std.data as D

export family Bundle : Type deriving (Eq, Ord, Show)
    constructor Empty : Bundle
    constructor Feature : String * String * Bundle -> Bundle

export define lookup(key : String, bundle : Bundle) : D.Option[String] !{} =
    case bundle
        Empty =>
            return D.None
        Feature(name, value, rest) =>
            if key == name then
                return D.Some(value)
            else
                let found <- lookup(key, rest)
                return found
```

## Repeated attributes

We could state twice that a noun phrase is singular without thereby ruling out
any further noun phrases. Stating in addition that it is plural, on the other
hand, rules out every noun phrase. We thus retain a single copy of each
attribute–value pair, sorting the pairs by attribute and checking for
inconsistent specifications even within a single description.

```qvr
define insert(key : String, value : String, into : Bundle) : D.Option[Bundle] !{} =
    case into
        Empty =>
            return D.Some(Feature(key, value, Empty))
        Feature(k, v, tail) =>
            let order <- D.ord_string(key, k)
            if order < 0 then
                return D.Some(Feature(key, value, into))
            else
                if order == 0 then
                    if value == v then
                        return D.Some(into)
                    else
                        return D.None
                else
                    let merged <- insert(key, value, tail)
                    case merged
                        D.None =>
                            return D.None
                        D.Some(rest) =>
                            return D.Some(Feature(k, v, rest))

define collect(source : Bundle, into : Bundle) : D.Option[Bundle] !{} =
    case source
        Empty =>
            return D.Some(into)
        Feature(k, v, rest) =>
            let next <- insert(k, v, into)
            case next
                D.None =>
                    return D.None
                D.Some(checked) =>
                    let result <- collect(rest, checked)
                    return result
```

## Unification

If a verb is underspecified for number, requiring it to agree with a singular
subject should leave the subject’s number unchanged. The [agreement
examples](examples/attributes.qvr.md) illustrate why we want the result to be
independent of which description we start with.

```qvr
#! Unify the two bundles. Unification fails if the constraints conflict within a
#! bundle or across bundles.
#! example "agreement":
#!     expect unify(Feature("number", "sg", Empty), Feature("number", "pl", Empty)) == D.None
#!     expect unify(Feature("number", "sg", Empty), Empty) == D.Some(Feature("number", "sg", Empty))
#!     expect unify(Empty, Feature("n", "sg", Feature("n", "pl", Empty))) == D.None
#!     expect unify(Feature("n", "sg", Feature("n", "pl", Empty)), Empty) == D.None
#!     expect unify(Feature("n", "sg", Empty), Feature("case", "acc", Feature("n", "sg", Empty))) == D.Some(Feature("case", "acc", Feature("n", "sg", Empty)))
export define unify(left : Bundle, right : Bundle) : D.Option[Bundle] !{} =
    let checked <- collect(right, Empty)
    case checked
        D.None =>
            return D.None
        D.Some(bundle) =>
            let result <- collect(left, bundle)
            return result
```

## Subsumption

A bundle `general` subsumes a bundle `specific` just in case every constraint in
the former already holds of the latter. We can thus test for subsumption by
asking whether unifying the two bundles changes `specific`, disregarding the
order and repetition of its fields. This presupposes that both bundles are
consistent.

```qvr
#! Check whether the first bundle subsumes the second.
#! example "information order":
#!     expect subsumes(Empty, Feature("n", "sg", Empty))
#!     expect not subsumes(Feature("n", "sg", Empty), Empty)
#!     expect not subsumes(Empty, Feature("n", "sg", Feature("n", "pl", Empty)))
export define subsumes(general : Bundle, specific : Bundle) : Bool !{} =
    let common <- unify(general, specific)
    let checked <- collect(specific, Empty)
    case checked
        D.Some(_) =>
            let same <- D.Option.eq[Bundle](Bundle.eq, common, checked)
            return same
        D.None =>
            return false
```

## Generalization

What can we infer about an expression if we know that it is either third person
singular or third person plural? We know that it is third person, though we
cannot infer its number. More generally, we retain an attribute in the
generalization just in case the two descriptions assign it the same value.

```qvr
#! Return the attribute–value pairs that the two consistent bundles have in
#! common.
#! example "common attributes":
#!     expect generalize(Feature("n", "sg", Feature("p", "3", Empty)), Feature("n", "pl", Feature("p", "3", Empty))) == D.Some(Feature("p", "3", Empty))
export define generalize(left : Bundle, right : Bundle) : D.Option[Bundle] !{} =
    let a <- collect(left, Empty)
    let b <- collect(right, Empty)
    case (a, b)
        (D.Some(x), D.Some(y)) =>
            let shared <- intersection(x, y)
            return D.Some(shared)
        _ =>
            return D.None
where
    define intersection(x : Bundle, y : Bundle) : Bundle !{} =
        case x
            Empty =>
                return Empty
            Feature(k, v, rest) =>
                let found <- lookup(k, y)
                let shared <- intersection(rest, y)
                let equal <- D.Option.eq[String](D.eq_string, found, D.Some(v))
                if equal then
                    return Feature(k, v, shared)
                else
                    return shared
```
