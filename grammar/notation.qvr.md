# Writing a feature description

We can describe an expression as third person without specifying its number and
as singular without specifying its person. To ask whether the two descriptions
are compatible, we need a way of writing each independently of the other.

## Attribute–value pairs

In `"person" = "3" | ∅`, the expression to the left of the vertical bar pairs
the name of an attribute with its value, both of which are strings. The
expression to the right gives the remaining constraints. Here `∅` indicates that
we have left all other attributes unspecified.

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

Since `bundle` preserves the order in which we write the pairs, we can
distinguish two descriptions that differ only in the order of their fields. But
both descriptions should give us the same result under
[unification](features.qvr.md), even when that result is failure. The [agreement
examples](examples/attributes.qvr.md) import the notation and apply it to person
and number.

```qvr
export define bundle(t : Description.Bundle) : F.Bundle !{} =
    case t
        Empty =>
            return F.Empty
        Field(k, v, rest) =>
            let tail <- bundle(rest)
            return F.Feature(k, v, tail)
```
