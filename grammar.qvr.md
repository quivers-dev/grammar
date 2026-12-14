# Grammar

Grammar formalisms differ in what they take a category to be and in which
rules combine categories, but they tend to agree on a small set of
representations: a constituent occupies part of the input, it bears features
that other constituents must match, it pairs a category with a meaning, and it
has a derivation. The `grammar` package defines these shared representations
for grammars written in QVR, so that a categorial grammar and a minimalist
grammar, for instance, can state their rules over the same chart items.

This module provides two things: (i) the signature for chart items that span a
single interval of the input and (ii) the quotation of a signature's atoms as
values, which lets a computation inspect the category that a deduction
assigns. The remaining modules of the package are introduced in [the last
section](#the-rest-of-the-package).

## Chart items

Two grammars might agree that *the dog* is a noun phrase occupying the first
two positions of *the dog barks* but differ in what else we can infer about
it. For instance, a grammar that distinguishes singular from plural noun
phrases might require that *the dog* combine only with a predicate that admits
a singular subject. What the two grammars share is the form of the claim.

Following [Shieber, Schabes, and Pereira
(1995)](https://doi.org/10.1016/0743-1066%2895%2900035-I), we treat parsing as
deduction. For an input $w = w_1 \cdots w_n$, an *item* is a formula

$$
[i, j, X] \qquad 0 \le i \le j \le n
$$

which asserts that the substring $w_{i+1} \cdots w_j$ is a constituent of
category $X$. The endpoints $i$ and $j$ are positions between words, so the
item covers the half-open interval $[i, j)$ of word indices counted from zero,
and adjacent constituents share an endpoint. A grammar contributes axioms,
which are typically the items licensed by its lexicon, and inference rules of
the form

$$
\frac{A_1 \quad \cdots \quad A_k}{B}
$$

which license the item $B$ whenever the items $A_1, \ldots, A_k$ have been
derived. The input is grammatical just in case the *goal item* $[0, n, S]$ is
derivable.

In QVR, the item $[i, j, X]$ is written `span(I, J, X)`. The signature `Chart`
declares only this item constructor and the sentence category `S`. It states
no rules and fixes no other categories: a grammar that
[extends](https://quivers.dev/reference/qvr/composable-deductions/) `Chart`
determines how much information its category `X` encodes and which rules
derive one span from others.

```qvr
export deduction signature Chart
    atoms S, span
```

When a deduction is interpreted in a
[semiring](https://quivers.dev/reference/qvr/semirings/), each item receives
a weight: the sum over its derivations of the product of the weights of the
axioms and rules used. The choice of items is thus independent of whether a
grammar recognizes, counts, or scores its derivations. The [interleaving
example](grammar/examples/interleaving.qvr.md) counts derivations of the goal
item in a grammar that extends [the two-interval
signature](grammar/yield.qvr.md), which adds a second kind of item for
discontinuous constituents.

## Quoting a category

To compute with the category that a deduction assigns to an expression, we
first need an interpretation of that category as a value. We might, for
instance, interpret the atom `NP` as the value `Atom("NP")` of some type of
categories. We refer to this interpretation as *quotation* and write it
$\ulcorner \cdot \urcorner$, so that $\ulcorner \mathtt{NP} \urcorner =
\mathtt{Atom}(\texttt{"NP"})$.

A quotation is specified one atom at a time. The [meta-level
definition](https://quivers.dev/reference/qvr/meta-and-deriving/) `quote_atom`
builds a single clause of it, associating the qualified name of an atom with
the call that applies the constructor `image` to the atom's label.

```qvr
#! Quote `constructor` by applying `image` to the string `label`.
export meta define quote_atom(image : String, constructor : String, label : String) : MorphClause !{} =
    return MorphClause(constructor, ValueCall(image, SeqCons(ValueString(label), SeqNil)))
```

## Keeping the owner of an atom fixed

A declaration of `NP` in one grammar is independent of a declaration of `NP`
in another. We thus qualify an atom's name by the name of the signature that
declares it: for an owner $\sigma$ and a label $a$, the quoted atom is
$\sigma.a$ and its image depends on $a$ alone.

$$
\ulcorner \sigma.a \urcorner = \mathit{image}(a)
$$

To quote several atoms from the same signature, we hold $\sigma$ fixed and
vary the labels. This keeps two grammars' quotations apart even when their
labels coincide, at the cost of requiring each grammar to list the atoms it
wants quoted.

```qvr
#! For instance, `quote_atoms("Atom", "English", SeqCons("NP", SeqCons("N",
#! SeqNil)))` quotes `English.NP` and `English.N` as `Atom("NP")` and
#! `Atom("N")`, respectively.
export meta define quote_atoms(image : String, owner : String, labels : Seq[String]) : Seq[MorphClause] !{} =
    case labels
        SeqNil =>
            return SeqNil
        SeqCons(label, rest) =>
            let clause <- quote_atom(image, owner + "." + label, label)
            let more <- quote_atoms(image, owner, rest)
            return SeqCons(clause, more)
```

## The rest of the package

The other modules fall into four groups.

1. **Items.** [`grammar.yield`](grammar/yield.qvr.md) extends `Chart` to
   constituents that occupy two intervals, as in the [interleaving
   example](grammar/examples/interleaving.qvr.md).
2. **Features.** [`grammar.features`](grammar/features.qvr.md) unifies flat
   bundles of atomic values, written in the [attribute
   notation](grammar/notation.qvr.md) of `grammar.notation` and applied to
   [agreement](grammar/examples/attributes.qvr.md).
   [`grammar.structures`](grammar/structures.qvr.md) solves and unifies
   feature structures with shared values over the [sort
   hierarchies](grammar/sorts.qvr.md) of `grammar.sorts`.
   [`grammar.comparison`](grammar/comparison.qvr.md) decides subsumption and
   computes generalizations,
   [`grammar.appropriateness`](grammar/appropriateness.qvr.md) checks which
   attributes a sort licenses, and [`grammar.paths`](grammar/paths.qvr.md)
   evaluates regular path expressions. The [structure sharing
   examples](grammar/examples/conformance.qvr.md) exercise all five.
3. **Signs.** [`grammar.sign`](grammar/sign.qvr.md) pairs a category with a
   lambda term.
4. **Derivations.** [`grammar.derivation`](grammar/derivation.qvr.md)
   represents derivation trees and [aligns their
   leaves](grammar/examples/derivation.qvr.md) with an input, and
   [`grammar.address`](grammar/address.qvr.md) names their nodes and relates
   them by dominance, precedence, and
   [c-command](grammar/examples/command.qvr.md).

## References

- Shieber, S. M., Schabes, Y., & Pereira, F. C. N. (1995). Principles and implementation of deductive parsing. *The Journal of Logic Programming*, 24(1–2), 3–36. [doi:10.1016/0743-1066(95)00035-I](https://doi.org/10.1016/0743-1066%2895%2900035-I)
