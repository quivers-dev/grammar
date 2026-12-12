# Derivation trees and input positions

Grammars can represent their proofs in different ways. For instance, the same
lexical entry can occur twice in an input, and a proof can include a leaf for a
silent head. The tree below records a label for each step or leaf and an
optional input position for each leaf. A grammar can retain its own proof type
and project the parts it wants an analysis to inspect.

## Trees and locations

Token indices and boundaries are zero-based. `AtToken(i)` refers to the token
starting at boundary `i`, while `AtBoundary(i)` locates a leaf between tokens
or at an edge of the input. Several leaves can occur at the same boundary.
Use `Unlocated` when a proof records a lexical entry or an assumption without
locating its occurrence in the input.

```qvr
import std.data as D

export family Location : Type deriving (Eq, Show)
    constructor AtToken : Int -> Location
    constructor AtBoundary : Int -> Location
    constructor Unlocated : Location

export family Tree[A : Type] : Type
    constructor Tip : A * Location -> Tree[A]
    constructor DerivationBranch : A * D.List[Tree[A]] -> Tree[A]

export family Occurrence[A : Type] : Type deriving (Eq, Show)
    constructor Occurs : A * Location * D.List[Int] -> Occurrence[A]
```

## Inspecting the leaves

`leaves` follows the order of the children in the proof. Each occurrence
records its address as a list of child indices starting at the root. A proof
that groups material differently from the input can thus preserve both orders.

```qvr
define visit[A : Type](tree : Tree[A], backward : D.List[Int], tail : D.List[Occurrence[A]]) : D.List[Occurrence[A]] !{} =
    case tree
        Tip(label, location) =>
            let address <- D.reverse[Int](backward)
            return D.Cons(Occurs(label, location, address), tail)
        DerivationBranch(_, children) =>
            visit_children[A](children, backward, 0, tail)

define visit_children[A : Type](children : D.List[Tree[A]], backward : D.List[Int], index : Int, tail : D.List[Occurrence[A]]) : D.List[Occurrence[A]] !{} =
    case children
        D.Nil =>
            return tail
        D.Cons(child, remaining) =>
            let rest <- visit_children[A](remaining, backward, index + 1, tail)
            visit[A](child, D.Cons(index, backward), rest)

export define leaves[A : Type](tree : Tree[A]) : D.List[Occurrence[A]] !{} =
    visit[A](tree, D.Nil, D.Nil)
```

## Computing over a derivation

Use `fold` to compute a value from a derivation without depending on the
grammar's proof type. The leaf function receives the occurrence. The branch
function receives the label, the branch's address, and the results for its
children in proof order. For instance, a measure can count the edges from
a leaf to the root by inspecting its address.

```qvr
define fold_at[A : Type, B : Type](tree : Tree[A], backward : D.List[Int], tip : Occurrence[A] -> B !{}, branch : A * D.List[Int] * D.List[B] -> B !{}) : B !{} =
    let address <- D.reverse[Int](backward)
    case tree
        Tip(label, location) =>
            tip(Occurs(label, location, address))
        DerivationBranch(label, children) =>
            let results <- fold_children[A, B](children, backward, 0, tip, branch)
            branch(label, address, results)

define fold_children[A : Type, B : Type](children : D.List[Tree[A]], backward : D.List[Int], index : Int, tip : Occurrence[A] -> B !{}, branch : A * D.List[Int] * D.List[B] -> B !{}) : D.List[B] !{} =
    case children
        D.Nil =>
            return D.Nil
        D.Cons(child, remaining) =>
            let current <- fold_at[A, B](child, D.Cons(index, backward), tip, branch)
            let rest <- fold_children[A, B](remaining, backward, index + 1, tip, branch)
            return D.Cons(current, rest)

export define fold[A : Type, B : Type](tree : Tree[A], tip : Occurrence[A] -> B !{}, branch : A * D.List[Int] * D.List[B] -> B !{}) : B !{} =
    fold_at[A, B](tree, D.Nil, tip, branch)
```

## Assigning input locations

Use `map_locations` when locations come from an analysis outside the proof.
The function receives the leaf label, its previous location, and its tree
address. The address distinguishes two occurrences that bear the same label.

```qvr
export define map_locations[A : Type](tree : Tree[A], f : Occurrence[A] -> Location !{}) : Tree[A] !{} =
    fold[A, Tree[A]](tree, locate, retain)
where
    define locate(occurrence : Occurrence[A]) : Tree[A] !{} =
        let Occurs(label, _, _) = occurrence
        let position <- f(occurrence)
        return Tip(label, position)

    define retain(label : A, address : D.List[Int], children : D.List[Tree[A]]) : Tree[A] !{} =
        return DerivationBranch(label, children)
```

## Aligning a proof with an input

`align` checks that the proof locates one leaf at each input token. It returns
the pronounced occurrences in input order and the silent occurrences in proof
order. If a leaf lacks a location, the error records its address so the caller
can inspect the original proof. To inspect a proof without requiring complete
alignment, use `leaves`.

```qvr
export family AlignmentError : Type deriving (Eq, Show)
    constructor NegativeLength : Int -> AlignmentError
    constructor TokenOutOfRange : Int -> AlignmentError
    constructor BoundaryOutOfRange : Int -> AlignmentError
    constructor RepeatedToken : Int -> AlignmentError
    constructor MissingToken : Int -> AlignmentError
    constructor MissingLocation : D.List[Int] -> AlignmentError

export family Alignment[A : Type] : Type deriving (Eq, Show)
    constructor Aligned : D.List[Occurrence[A]] * D.List[Occurrence[A]] -> Alignment[A]
    constructor Invalid : AlignmentError -> Alignment[A]

define in_order[A : Type](entries : D.List[Int * Occurrence[A]], index : Int, length : Int, silent : D.List[Occurrence[A]]) : Alignment[A] !{} =
    case entries
        D.Nil =>
            if index == length then
                let ordered <- D.reverse[Occurrence[A]](silent)
                return Aligned(D.Nil, ordered)
            else
                return Invalid(MissingToken(index))
        D.Cons((position, occurrence), remaining) =>
            if position == index then
                let rest <- in_order[A](remaining, index + 1, length, silent)
                case rest
                    Aligned(tokens, boundaries) =>
                        return Aligned(D.Cons(occurrence, tokens), boundaries)
                    Invalid(problem) =>
                        return Invalid(problem)
            else
                if position < index then
                    return Invalid(RepeatedToken(position))
                else
                    return Invalid(MissingToken(index))

define collect[A : Type](remaining : D.List[Occurrence[A]], length : Int, tokens : D.List[Int * Occurrence[A]], silent : D.List[Occurrence[A]]) : Alignment[A] !{} =
    case remaining
        D.Nil =>
            let entries <- D.sort[Int * Occurrence[A]](by_position, tokens)
            in_order[A](entries, 0, length, silent)
        D.Cons(current, tail) =>
            let Occurs(_, location, address) = current
            case location
                Unlocated =>
                    return Invalid(MissingLocation(address))
                AtBoundary(index) =>
                    if index < 0 || length < index then
                        return Invalid(BoundaryOutOfRange(index))
                    else
                        collect[A](tail, length, tokens, D.Cons(current, silent))
                AtToken(index) =>
                    if index < 0 || length <= index then
                        return Invalid(TokenOutOfRange(index))
                    else
                        collect[A](tail, length, D.Cons((index, current), tokens), silent)

where
    define by_position(left : Int * Occurrence[A], right : Int * Occurrence[A]) : Int !{} =
        let (i, _) = left
        let (j, _) = right
        D.ord_int(i, j)

export define align[A : Type](tree : Tree[A], length : Int) : Alignment[A] !{} =
    if length < 0 then
        return Invalid(NegativeLength(length))
    else
        let occurrences <- leaves[A](tree)
        collect[A](occurrences, length, D.Nil, D.Nil)
```

See [the two-interval chart](yield.qvr.md) for a representation of discontinuous
constituents during deduction, and [proof alignment](examples/derivation.qvr.md)
for a completed proof whose leaf order differs from the input order.
