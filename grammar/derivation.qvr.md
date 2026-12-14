# Derivation trees and input positions

A chart item records that a constituent can be derived, not how. To ask which
lexical entries a derivation used, in what configuration, and where each one
is pronounced, we need the proof itself. But grammars represent their proofs
in different ways. The same lexical entry can occur twice in an input, a
proof can include a leaf for a silent head, and the order of the leaves in a
proof need not be their order in the string.

This module provides a representation of derivations that is independent of
any one grammar's proof type: (i) a tree with a label at each node and an
optional input position at each leaf, (ii) a fold that computes over such a
tree, and (iii) an alignment check that relates the leaves to the tokens of
an input. A grammar can retain its own proof type and project the parts it
wants an analysis to inspect.

## Trees and locations

A derivation tree over labels $A$ is either a leaf or a branch.

$$
t \ ::= \ \mathtt{Tip}(a, \ell) \quad | \quad \mathtt{DerivationBranch}(a, \langle t_0, \ldots, t_{m-1} \rangle)
\qquad a \in A
$$

The location $\ell$ of a leaf says where the leaf occurs in an input $w_0
\cdots w_{n-1}$, which has the $n + 1$ boundaries $0, \ldots, n$. Token
indices and boundaries are zero-based. `AtToken(i)` refers to the token $w_i$,
which starts at boundary $i$, while `AtBoundary(i)` locates a leaf between
tokens or at an edge of the input, as for a silent head. Several leaves can
occur at the same boundary. `Unlocated` is for a proof that records a
lexical entry or an assumption without locating its occurrence in the input.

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

Each node of a tree has an *address*: the sequence of daughter indices on the
path to it from the root, with the root at the empty sequence $\varepsilon$.
An `Occurrence` pairs the label and location of a leaf with its address, so
that two leaves that bear the same label remain distinct.

The operation `leaves` lists the occurrences in the order of the daughters
in the proof, that is, from left to right. A proof that groups material
differently from the input can thus preserve both orders: the addresses give
the order of the proof, and the locations give the order of the input.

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

Many measures and transformations of a derivation are defined by structural
recursion: the value at a branch depends only on its label and the values at
its daughters. The operation `fold` captures this pattern once, as a
[catamorphism](https://en.wikipedia.org/wiki/Catamorphism) that also supplies
the address $u$ of each node.

$$
\mathrm{fold}(\mathtt{Tip}(a, \ell),\ u) = \mathit{tip}(a, \ell, u)
$$

$$
\mathrm{fold}(\mathtt{DerivationBranch}(a, \langle t_0, \ldots, t_{m-1} \rangle),\ u) = \mathit{branch}(a, u, \langle \mathrm{fold}(t_0, u0), \ldots, \mathrm{fold}(t_{m-1}, u(m-1)) \rangle)
$$

Here $ui$ is the address $u$ extended by the daughter index $i$, and the
fold of a whole tree starts at $u = \varepsilon$.

The leaf function receives the occurrence. The branch function receives the
label, the address of the branch, and the results for its daughters in proof
order. Since neither function inspects the grammar's own proof type, the same
analysis applies to trees whose labels come from different formalisms. For
instance, a measure can count the edges from a leaf to the root by taking
the length of its address.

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

Locations sometimes come from an analysis outside the proof, such as a
linearization procedure that runs after a derivation is complete. The
operation `map_locations` rebuilds a tree with the same shape and labels and
a location for each leaf computed from its occurrence. The function receives
the leaf's label, its previous location, and its address, and the address
distinguishes two occurrences that bear the same label.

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

A derivation *accounts for* an input of length $n$ when its located leaves
stand in a one-to-one correspondence with the tokens. More precisely, let
$T$ be the list of leaves located at tokens and $B$ the list of leaves
located at boundaries. The tree aligns with the input just in case the
following conditions hold.

$$
\text{every leaf is in } T \text{ or } B
\qquad
\mathrm{AtToken} : T \to \lbrace 0, \ldots, n - 1 \rbrace \text{ is a bijection}
\qquad
\mathrm{AtBoundary}(B) \subseteq \lbrace 0, \ldots, n \rbrace
$$

When they hold, `align` returns the pronounced occurrences in input order and
the silent occurrences in proof order. Otherwise it returns the first
violation it finds. It reports a negative length first. It then scans the
leaves in proof order and reports the first leaf that lacks a location or
whose location is out of range, where the error for a missing location
records the leaf's address so that the caller can inspect the original
proof. Finally, it scans the token positions in ascending order and reports
the first position that is repeated or missing.

The bijection requirement may seem too strong for grammars in which one word
contributes several leaves, or several words one leaf. While such grammars
exist, the requirement can be met by projection: the grammar chooses which
leaves of its own proof become located leaves of the tree, and it places the
others at boundaries. To inspect a proof without requiring complete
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

The addresses that this module records support further structural
operations, including selection and replacement of subtrees and the
relations of dominance, precedence, and c-command, which are defined in
[tree addresses](address.qvr.md). See [the two-interval chart](yield.qvr.md)
for a representation of discontinuous constituents during deduction, and
[proof alignment](examples/derivation.qvr.md) for a completed proof whose
leaf order differs from the input order.
