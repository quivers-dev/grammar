# Which noun phrases can bind a reflexive?

Consider the contrast between (1) and (2), where the intended antecedent of
the reflexive is *Jo* in both.

1. *Jo saw herself.*
2. *Jo's sister saw herself.*

In (1), *herself* can be understood as *Jo*. In (2), it cannot: the reflexive
must be understood as *Jo's sister*. Linear order does not distinguish the two
sentences, since *Jo* comes before the reflexive in both. The standard
generalization is stated instead in terms of
[c-command](https://en.wikipedia.org/wiki/C-command) (see [Barker and Pullum,
1990](https://doi.org/10.1007/BF00630515), on the family of command relations):
the antecedent of a reflexive must c-command it.

We test this generalization on a [derivation tree](../derivation.qvr.md) for
(2), using the [address operations](../address.qvr.md) to find every noun
phrase that c-commands the reflexive.

## The derivation

The possessor *Jo's* is a noun phrase inside the subject. The subject is at
address $0$, the possessor at $0 \cdot 0$, and the reflexive's noun phrase at
$1 \cdot 1$. Each leaf records the index of the token it pronounces.

```qvr
import grammar.address as T
import grammar.derivation as V
import std.data as D

define possessed() : V.Tree[String] !{} =
    let possessor = V.DerivationBranch("NP", D.Cons(V.Tip("Jo's", V.AtToken(0)), D.Nil))
    let subject = V.DerivationBranch("NP", D.Cons(possessor, D.Cons(V.Tip("sister", V.AtToken(1)), D.Nil)))
    let object = V.DerivationBranch("NP", D.Cons(V.Tip("herself", V.AtToken(3)), D.Nil))
    let predicate = V.DerivationBranch("VP", D.Cons(V.Tip("saw", V.AtToken(2)), D.Cons(object, D.Nil)))
    return V.DerivationBranch("S", D.Cons(subject, D.Cons(predicate, D.Nil)))

define same_address(a : D.List[Int], b : D.List[Int]) : Bool !{} =
    D.List.eq[Int](D.eq_int, a, b)
```

## Precedence does not separate the two noun phrases

Both the subject and the possessor precede the reflexive, and neither
dominates it. A condition on antecedents stated over precedence alone would
thus admit the unavailable reading of (2).

```qvr
define both_precede() : Bool !{} =
    let subject = D.Cons(0, D.Nil)
    let possessor = D.Cons(0, D.Cons(0, D.Nil))
    let reflexive = D.Cons(1, D.Cons(1, D.Nil))
    let a <- T.precedes(subject, reflexive)
    let b <- T.precedes(possessor, reflexive)
    let c <- T.dominates(subject, reflexive)
    let d <- T.dominates(possessor, reflexive)
    let e <- T.properly_dominates(subject, possessor)
    return a && b && not c && not d && e

test "the subject and the possessor both precede the reflexive" =
    expect both_precede()
```

## Collecting the c-commanding noun phrases

To find the candidate antecedents, we enumerate the
[domain](../address.qvr.md) of the tree and retain each address that (i) bears
the label `NP` and (ii) c-commands the reflexive. The lowest branching node
above the possessor is the subject, which does not dominate the reflexive, and
so only the subject remains.

```qvr
define candidates(tree : V.Tree[String], target : D.List[Int], todo : D.List[D.List[Int]]) : D.List[D.List[Int]] !{} =
    case todo
        D.Nil =>
            return D.Nil
        D.Cons(address, rest) =>
            let more <- candidates(tree, target, rest)
            let found <- T.label_at[String](tree, address)
            let nominal <- D.Option.eq[String](D.eq_string, found, D.Some("NP"))
            let commands <- T.c_commands[String](tree, address, target)
            if nominal && commands then
                return D.Cons(address, more)
            else
                return more

define antecedents(tree : V.Tree[String], target : D.List[Int]) : D.List[D.List[Int]] !{} =
    let addresses <- T.domain[String](tree)
    candidates(tree, target, addresses)

define only_subject() : Bool !{} =
    let t <- possessed()
    let found <- antecedents(t, D.Cons(1, D.Cons(1, D.Nil)))
    let expected = D.Cons(D.Cons(0, D.Nil), D.Nil)
    let node <- T.branching_ancestor[String](t, D.Cons(0, D.Cons(0, D.Nil)))
    let subject <- D.Option.eq[D.List[Int]](same_address, node, D.Some(D.Cons(0, D.Nil)))
    let unique <- D.List.eq[D.List[Int]](same_address, found, expected)
    return unique && subject

test "only the subject c-commands the reflexive" =
    expect only_subject()
```

## A minimal pair by replacement

Sentence (1) differs from (2) only in its subject. We obtain its derivation by
[replacing](../address.qvr.md) the subject of (2) with a noun phrase that
consists of *Jo* alone. In the result, the noun phrase at address $0$ is the
only candidate, as before, but it is *Jo* that this address names.

```qvr
define simple() : D.Option[V.Tree[String]] !{} =
    let t <- possessed()
    let jo = V.DerivationBranch("NP", D.Cons(V.Tip("Jo", V.AtToken(0)), D.Nil))
    T.replace[String](t, D.Cons(0, D.Nil), jo)

define binds_jo() : Bool !{} =
    let changed <- simple()
    case changed
        D.None =>
            return false
        D.Some(t) =>
            let found <- antecedents(t, D.Cons(1, D.Cons(1, D.Nil)))
            let unique <- D.List.eq[D.List[Int]](same_address, found, D.Cons(D.Cons(0, D.Nil), D.Nil))
            let word <- T.label_at[String](t, D.Cons(0, D.Cons(0, D.Nil)))
            let jo <- D.Option.eq[String](D.eq_string, word, D.Some("Jo"))
            let nodes <- T.size[String](t)
            return unique && jo && nodes == 7

test "after replacement the only candidate is the simple subject" =
    expect binds_jo()
```

## Replacement leaves input locations alone

Replacement operates on the proof and not on the input. The subject of (2)
pronounces two tokens and its replacement pronounces one, so the leaves of the
result still locate *saw* and *herself* at tokens 2 and 3, and
[alignment](../derivation.qvr.md) against a three-token input reports the
out-of-range location. Shifting the remaining locations with
[`map_locations`](../derivation.qvr.md) restores a derivation of (1) that
aligns.

```qvr
define shift(o : V.Occurrence[String]) : V.Location !{} =
    case o
        V.Occurs(_, V.AtToken(i), _) if i > 0 =>
            return V.AtToken(i - 1)
        V.Occurs(_, location, _) =>
            return location

define realigns() : Bool !{} =
    let changed <- simple()
    case changed
        D.None =>
            return false
        D.Some(t) =>
            let stale <- V.align[String](t, 3)
            let moved <- V.map_locations[String](t, shift)
            let fresh <- V.align[String](moved, 3)
            let a <- V.Alignment.eq[String](D.eq_string, stale, V.Invalid(V.TokenOutOfRange(3)))
            let jo = V.Occurs("Jo", V.AtToken(0), D.Cons(0, D.Cons(0, D.Nil)))
            let saw = V.Occurs("saw", V.AtToken(1), D.Cons(1, D.Cons(0, D.Nil)))
            let herself = V.Occurs("herself", V.AtToken(2), D.Cons(1, D.Cons(1, D.Cons(0, D.Nil))))
            let silent : D.List[V.Occurrence[String]] = D.Nil
            let expected = V.Aligned(D.Cons(jo, D.Cons(saw, D.Cons(herself, D.Nil))), silent)
            let b <- V.Alignment.eq[String](D.eq_string, fresh, expected)
            return a && b

test "a replaced derivation aligns once its locations are shifted" =
    expect realigns()
```

The contrast between (1) and (2) is thus captured by a relation that the
derivation determines and the string does not. Whether c-command over
derivation trees, as opposed to some other command relation or a relation
over meanings, is the right basis for a theory of binding is a question that
these operations leave open.

## References

- Barker, C., & Pullum, G. K. (1990). A theory of command relations. *Linguistics and Philosophy*, 13(1), 1–34. [doi:10.1007/BF00630515](https://doi.org/10.1007/BF00630515)
