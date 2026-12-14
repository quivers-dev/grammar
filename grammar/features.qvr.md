# When do two descriptions agree?

A noun phrase specified for number may be underspecified for person. If we
require this noun phrase to agree with an expression specified for person but
underspecified for number, we can infer the values of both features for both
expressions. In *the dog barks*, for instance, the verb requires a third
person singular subject, the noun contributes singular number, and nothing
conflicts. In *the dogs barks*, the two requirements on number cannot both
hold.

[Unification](https://en.wikipedia.org/wiki/Unification_(computer_science))
makes this reasoning precise ([Kay,
1979](https://doi.org/10.3765/bls.v5i0.3262)): it combines two partial
descriptions into the least informative description that entails both, and it
fails when no such description exists. This module implements unification, the
information order it respects, and its dual for *feature bundles*, which we
take to be descriptions wherein every attribute has an atomic value. To allow
a value to have attributes of its own, or to require that two paths lead to
the same value, we can use [feature structures](structures.qvr.md).

## Bundles as partial functions

Let $\mathrm{Attr}$ and $\mathrm{Val}$ be sets of attribute names and atomic
values, both represented as strings. A `Bundle` is a finite sequence of
attribute–value pairs.

$$
B = \langle (k_1, v_1), \ldots, (k_n, v_n) \rangle
\qquad k_i \in \mathrm{Attr},\ v_i \in \mathrm{Val}
$$

A bundle is *consistent* if it assigns no attribute two distinct values, that
is, if $k_i = k_j$ implies $v_i = v_j$. A consistent bundle denotes a finite
[partial function](https://en.wikipedia.org/wiki/Partial_function)

$$
\mathrm{den}(B) : \mathrm{Attr} \rightharpoonup \mathrm{Val}
\qquad \mathrm{den}(B)(k_i) = v_i
$$

and two consistent bundles that differ only in the order or the repetition of
their pairs denote the same function. The operation `lookup` reads a bundle as
written, returning the value of the first pair for an attribute, which is
$\mathrm{den}(B)(k)$ whenever $B$ is consistent.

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

## A canonical form

Stating twice that a noun phrase is singular leaves the description equivalent
to stating it once. Adding a plural specification makes the description
inconsistent. To decide both questions, we bring a bundle into a canonical
form: its pairs sorted by attribute, with one pair for each attribute.

The operation `insert` adds one pair to a bundle already in this form. It
places a fresh attribute in order, leaves the bundle unchanged if the same
pair is present, and fails if the attribute is present with another value.
The operation `collect` inserts every pair of one bundle into another. Thus
`collect(B, Empty)` is defined just in case $B$ is consistent, and two
consistent bundles have the same canonical form just in case they denote the
same partial function.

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

Partial functions are ordered by extension. We say that $f$ *subsumes* $g$,
written $f \sqsubseteq g$, just in case $g$ is defined wherever $f$ is and
agrees with it there. This is the order of increasing information: the empty
bundle, which denotes the nowhere-defined function $\bot$, subsumes every
bundle.

$$
f \sqsubseteq g \iff \forall k \in \mathrm{dom}(f).\ k \in \mathrm{dom}(g)
\text{ and } g(k) = f(k)
$$

The unification of $f$ and $g$ is their
[join](https://en.wikipedia.org/wiki/Join_and_meet) in this order, that is,
the least $h$ such that $f \sqsubseteq h$ and $g \sqsubseteq h$. Viewing the
functions as sets of pairs, the join is their union, and it exists just in
case the union is itself a function.

$$
f \sqcup g = f \cup g
\qquad \text{if } f(k) = g(k) \text{ for all } k \in \mathrm{dom}(f) \cap \mathrm{dom}(g)
$$

If the two functions disagree on some shared attribute, $f \sqcup g$ is
undefined.

The operation `unify` computes this join by collecting the right bundle into
the empty bundle and then the left bundle into the result. It returns
`D.None` when either bundle is inconsistent or when the two conflict, and it
otherwise returns the join in canonical form. Since the canonical form does
not depend on the order of insertion, unification is commutative,
associative, and idempotent on the bundles for which it is defined. The
[agreement example](examples/attributes.qvr.md) tests commutativity for
person and number.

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

Since unification is a join, subsumption can be recovered from it.

$$
f \sqsubseteq g \iff f \sqcup g = g
$$

We thus test whether `general` subsumes `specific` by asking whether unifying
the two yields the canonical form of `specific`. An inconsistent bundle
denotes no partial function, and so it neither subsumes nor is subsumed by any
bundle.

A potential worry is that this choice departs from the convention on which an
inconsistent description is the greatest element $\top$ of the order, subsumed
by everything. While adding $\top$ would turn the order into a lattice, it
would also make `subsumes` true of a pair whose second member describes no
expression at all, and a grammar that checks subsumption before combining two
constituents would need to exclude that case separately.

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

What can we infer about an expression if we know that it is either third
person singular or third person plural? We know that it is third person,
though we cannot infer its number. The *generalization* of two bundles is the
most informative description that subsumes both, that is, their meet. Viewing
the functions as sets of pairs, the meet is their intersection.

$$
f \sqcap g = \lbrace (k, v) : f(k) = v \text{ and } g(k) = v \rbrace
$$

Unlike the join, the meet of two consistent bundles always exists, since the
intersection of two functions is a function. The operation `generalize` thus
fails only when one of its arguments is inconsistent.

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

Bundles under subsumption thus form a partial order with a least element,
total meets, and partial joins. The same three operations are defined for
graphs with shared values in [feature structures](structures.qvr.md) and
[graph comparison](comparison.qvr.md), where the order is no longer given by
set inclusion. To write bundles in a notation closer to the attribute–value
matrices of the linguistics literature, see [attribute
notation](notation.qvr.md).

## References

- Kay, M. (1979). Functional grammar. *Annual Meeting of the Berkeley Linguistics Society*, 5, 142–158. [doi:10.3765/bls.v5i0.3262](https://doi.org/10.3765/bls.v5i0.3262)
