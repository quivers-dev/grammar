# Writing a feature description

We can describe an expression as third person without specifying its number
and as singular without specifying its person. To ask whether the two
descriptions are compatible, we need a way of writing each independently of
the other, and one that is closer to the attribute–value matrices of the
linguistics literature than nested constructor calls are.

This module provides (i) an [object
language](https://quivers.dev/reference/qvr/object-languages/) of
descriptions, (ii) a
[notation](https://quivers.dev/reference/qvr/notation/) for writing its
terms, and (iii) the interpretation of a description as a [feature
bundle](features.qvr.md).

## Attribute–value pairs

A description is a term of the following grammar, where $k$ and $v$ range
over strings.

$$
d \ ::= \ \varnothing \quad \text{or} \quad k = v \mid d
$$

In `"person" = "3" | ∅`, the expression to the left of the vertical bar pairs
the name of an attribute with its value. The expression to the right gives
the remaining constraints, and `∅` indicates that we have left all other
attributes unspecified. The vertical bar thus associates to the right, and
every description ends in `∅`.

```qvr
import grammar.features as F

export syntax Description
    sorts
        Bundle : object
        Label : data
    constructors
        Empty : -> Bundle
        Field : Label, Label, Bundle -> Bundle

export notation Attributes for Description
    empty : "∅" => Empty
    field : k " = " v " | " rest => Field(k, v, rest)
```

## Interpreting the description

The interpretation $\mathrm{bundle}$ maps each description to a bundle by
structural recursion.

$$
\mathrm{bundle}(\varnothing) = \mathtt{Empty}
\qquad
\mathrm{bundle}(k = v \mid d) = \mathtt{Feature}(k, v, \mathrm{bundle}(d))
$$

Since `bundle` preserves the order in which we write the pairs, it
distinguishes two descriptions that differ only in the order of their fields.
It also accepts a description that repeats an attribute with conflicting
values. Both properties are intended: the interpretation is a faithful
transcription, and it is [unification](features.qvr.md) that identifies
reordered descriptions and rejects inconsistent ones.

```qvr
export define bundle(t : Description.Bundle) : F.Bundle !{} =
    case t
        Empty =>
            return F.Empty
        Field(k, v, rest) =>
            let tail <- bundle(rest)
            return F.Feature(k, v, tail)
```

The [agreement example](examples/attributes.qvr.md) imports the notation and
applies it to person and number, checking that two orders of writing the same
pairs unify to the same bundle.
