# Grammar

The `grammar` package defines the representations that QVR grammars share.
This module provides the signature for chart items spanning a single interval.
The [yield module](grammar/yield.qvr.md) extends it to constituents that can
occupy two intervals, and [signs](grammar/sign.qvr.md) pair categories with
lambda terms.

For agreement over atomic values, use [feature bundles](grammar/features.qvr.md).
[Feature structures](grammar/structures.qvr.md) also represent constraints
that identify values along two paths. The [agreement](grammar/examples/attributes.qvr.md)
and [structure sharing](grammar/examples/conformance.qvr.md) examples use the
two representations.

To inspect the proof of a chart item, use [derivation
trees](grammar/derivation.qvr.md). Their labels and lexical locations are
chosen by the grammar or the analysis that projects the proof.

## What does a chart item say?

Two grammars might agree that *the dog* is a noun phrase occupying the interval
[0, 2) but differ in what else we can infer about it. For instance, a grammar
that distinguishes singular from plural noun phrases might require that *the
dog* combine only with a predicate that admits a singular subject.

In the chart item `span(I, J, X)`, the endpoints `I` and `J` specify which part
of the string the constituent occupies. A grammar extending `Chart` determines
how much information its category `X` encodes. The shared signature also
declares the sentence category `S`. To see why a grammar might extend the
inventory of items as well as the inventory of categories, consider the [example
involving interleaving](grammar/examples/interleaving.qvr.md), which extends
[the two-interval signature](grammar/yield.qvr.md).

```qvr
export deduction signature Chart
    atoms S, span
```

## Quoting a grammatical category

To compute with the category that a deduction assigns to an expression, we first
need an interpretation of that category as a value. We might, for instance,
interpret the atom `NP` as `Atom("NP")`. A quotation clause associates the
qualified name of the atom with the constructor call that produces this value.

```qvr
#! Quote `constructor` by applying `image` to the string `label`.
export meta define quote_atom(image : String, constructor : String, label : String) : MorphClause !{} =
    return MorphClause(constructor, ValueCall(image, SeqCons(ValueString(label), SeqNil)))
```

## Keeping the owner of an atom fixed

A declaration of `NP` in one grammar is independent of a declaration of `NP` in
another. We thus qualify an atom’s name by the name of the signature that
declares it. To quote several atoms from the same signature, we can hold the
latter name fixed and vary the labels.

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
