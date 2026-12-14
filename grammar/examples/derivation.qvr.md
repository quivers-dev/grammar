# Aligning repeated entries and silent leaves

Consider a proof whose first and last leaves both use the lexical entry
`noun`, with a silent head between them. Because the leaves occur in reverse
surface order, the address of a leaf differs from the index of the token it
pronounces. Two questions arise: which token does each leaf pronounce, and
does the proof account for every token of the input exactly once?

We answer both with [derivation trees](../derivation.qvr.md). We first assign
locations from the addresses and check the resulting alignment, we then
check that each way an alignment can fail is reported, and we finally
compute a measure of the proof that ignores its labels.

## Locating two occurrences of one entry

The proof has three leaves, at the addresses $0$, $1$, and $2$. The labels
cannot tell the first leaf from the third, so the function `from_address`
locates each by its address, sending the leaf at $0$ to token $1$ and the
leaf at $2$ to token $0$. The silent head keeps its location at boundary
$1$, between the two tokens.

After [`map_locations`](../derivation.qvr.md), `leaves` still returns the
occurrences in proof order, while [`align`](../derivation.qvr.md) returns the
pronounced occurrences in input order, followed by the silent ones. The
correspondence between located leaves and the tokens $\lbrace 0, 1 \rbrace$
is a bijection, and so the alignment succeeds.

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

Each condition on an alignment has its own error. A repeated token location
and a missing token have different explanations: the former points to a
token pronounced at two leaves, while the latter identifies the first token
omitted from the alignment. Locations outside the input are reported
separately for tokens, which must lie in $\lbrace 0, \ldots, n - 1 \rbrace$,
and for boundaries, which must lie in $\lbrace 0, \ldots, n \rbrace$.

The empty input is the boundary case for both ranges. It has no tokens and
one boundary, so a tree that consists of a single silent leaf at boundary
$0$ aligns with it. A negative length and an unlocated leaf are both
rejected, the latter with the address of the leaf, which is $\varepsilon$
when the leaf is the root.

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

The same [`fold`](../derivation.qvr.md) can measure a tree built by any
grammar. Here we sum the lengths of the paths from the root to the leaves.

$$
\sum_{u \text{ a leaf address}} |u| = 1 + 1 + 1 = 3
$$

The silent head contributes a path, whether or not it contributes a
pronounced token. A measure that should count only pronounced material can
inspect the location in each occurrence.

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

The size and depth of a tree, and relations between its nodes such as
c-command, are defined once for all label types in [tree
addresses](../address.qvr.md), with an application to
[binding](command.qvr.md).
