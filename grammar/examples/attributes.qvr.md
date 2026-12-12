# Agreement with partial information

If one description of a noun phrase specifies that it is third person and
another that it is singular, we should infer that it is third person singular
regardless of the order in which we unify the two descriptions. The resulting
description should be incompatible with one specifying plural number. We
write the descriptions using [attribute notation](../notation.qvr.md) and
combine them by [unification](../features.qvr.md).

```qvr
import grammar.notation as N
import grammar.features as F
import std.data as D
open notation N.Attributes

test "person and number constrain different attributes" =
    let third = N.bundle(t=[| "person" = "3" | ∅ |])
    let singular = N.bundle(t=[| "number" = "sg" | ∅ |])
    let both = N.bundle(t=[| "number" = "sg" | "person" = "3" | ∅ |])
    let plural = N.bundle(t=[| "number" = "pl" | ∅ |])
    expect F.unify(third, singular) == D.Some(both)
    expect F.unify(singular, third) == D.Some(both)
    expect F.unify(both, plural) == D.None
```
