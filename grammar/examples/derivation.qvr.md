# Aligning repeated entries and silent leaves

Consider a proof whose first and last leaves both use the lexical entry
`noun`. Because the leaves occur in reverse surface order, the address of a
leaf differs from the index of the token it pronounces. We can assign
locations from the addresses and then ask whether the proof accounts for
both tokens. [Derivation trees](../derivation.qvr.md)

```qvr
import grammar.derivation as V
import std.data as D

define proof() : V.Tree[String] !{} =
    return V.DerivationBranch("root", D.Cons(V.Tip("noun", V.Unlocated), D.Cons(V.Tip("silent", V.AtBoundary(1)), D.Cons(V.Tip("noun", V.Unlocated), D.Nil))))

define from_address(o : V.Occurrence[String]) : V.Location !{} =
    case o
        V.Occurs(_, _, D.Cons(0, D.Nil)) =>
            return V.AtToken(1)
        V.Occurs(_, _, D.Cons(2, D.Nil)) =>
            return V.AtToken(0)
        V.Occurs(_, location, _) =>
            return location

define same_occurrence(x : V.Occurrence[String], y : V.Occurrence[String]) : Bool !{} =
    V.Occurrence.eq[String](D.eq_string, x, y)

define same_alignment(x : V.Alignment[String], y : V.Alignment[String]) : Bool !{} =
    V.Alignment.eq[String](D.eq_string, x, y)

define orders() : Bool !{} =
    let original <- proof()
    let tree <- V.map_locations[String](original, from_address)
    let first_in_proof = V.Occurs("noun", V.AtToken(1), D.Cons(0, D.Nil))
    let gap = V.Occurs("silent", V.AtBoundary(1), D.Cons(1, D.Nil))
    let last_in_proof = V.Occurs("noun", V.AtToken(0), D.Cons(2, D.Nil))
    let locations <- V.leaves[String](tree)
    let aligned <- V.align[String](tree, 2)
    let expected = V.Aligned(D.Cons(last_in_proof, D.Cons(first_in_proof, D.Nil)), D.Cons(gap, D.Nil))
    let expected_order = D.Cons(first_in_proof, D.Cons(gap, D.Cons(last_in_proof, D.Nil)))
    let correct_order <- D.List.eq[V.Occurrence[String]](same_occurrence, locations, expected_order)
    let correct_alignment <- same_alignment(aligned, expected)
    return correct_order && correct_alignment

test "addresses retain proof order while alignment follows input order" =
    expect orders()
```

## When the alignment is incomplete

A repeated token location and a missing token have different explanations.
The former points to a token pronounced at two leaves, while the latter
identifies the first token omitted from the alignment.

```qvr
define invalid_locations() : Bool !{} =
    let repeated = V.DerivationBranch("root", D.Cons(V.Tip("a", V.AtToken(0)), D.Cons(V.Tip("b", V.AtToken(0)), D.Nil)))
    let duplicate <- V.align[String](repeated, 2)
    let token = V.Tip("a", V.AtToken(1))
    let missing <- V.align[String](token, 2)
    let past_end <- V.align[String](token, 1)
    let boundary <- V.align[String](V.Tip("gap", V.AtBoundary(1)), 0)
    let a <- same_alignment(duplicate, V.Invalid(V.RepeatedToken(0)))
    let b <- same_alignment(missing, V.Invalid(V.MissingToken(0)))
    let c <- same_alignment(past_end, V.Invalid(V.TokenOutOfRange(1)))
    let d <- same_alignment(boundary, V.Invalid(V.BoundaryOutOfRange(1)))
    return a && b && c && d

define empty_input() : Bool !{} =
    let silent = V.Tip("silent", V.AtBoundary(0))
    let empty <- V.align[String](silent, 0)
    let negative <- V.align[String](silent, -1)
    let unknown <- V.align[String](V.Tip("assumed", V.Unlocated), 0)
    let expected = V.Aligned[String](D.Nil, D.Cons(V.Occurs("silent", V.AtBoundary(0), D.Nil), D.Nil))
    let a <- same_alignment(empty, expected)
    let b <- same_alignment(negative, V.Invalid(V.NegativeLength(-1)))
    let c <- same_alignment(unknown, V.Invalid(V.MissingLocation(D.Nil)))
    return a && b && c

test "alignment reports repeated, missing, and out-of-range positions" =
    expect invalid_locations()

test "an empty input can contain a silent leaf at boundary zero" =
    expect empty_input()
```

## Measuring a proof without using its labels

The same operation can measure a tree built by any grammar. Here we sum the
lengths of the paths to the leaves. The silent head contributes a path,
whether or not it contributes a pronounced token.

```qvr
define sum(a : Int, b : Int) : Int !{} =
    return a + b

define leaf_depth(o : V.Occurrence[String]) : Int !{} =
    let V.Occurs(_, _, address) = o
    D.length[Int](address)

define total_depths(label : String, address : D.List[Int], children : D.List[Int]) : Int !{} =
    D.fold_left[Int, Int](sum, 0, children)

define depth_total() : Int !{} =
    let tree <- proof()
    V.fold[String, Int](tree, leaf_depth, total_depths)

test "a fold measures all three leaves, including the silent head" =
    expect depth_total() == 3
```
