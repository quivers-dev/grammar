# Grammar

Suppose that we know the subject of a sentence is singular but that the lexical
entry for the verb leaves number unspecified. If the grammar requires the
subject and the verb to agree in number, we can infer that the verb is singular.
What information about the two expressions do we need to represent to make
this inference?

The [agreement examples](grammar/examples/attributes.qvr.md) illustrate how to
combine partial descriptions of an expression. To see how a deduction can use
the same lexical entry at two distinct positions, consider the [analysis of
interleaving](grammar/examples/interleaving.qvr.md), in which we count
derivations of strings containing two occurrences each of *a* and *b*.

## What can a grammar import?

To check that the descriptions of two expressions are compatible, it may
suffice to represent each as a set of attribute–value pairs. To require that
any further specification of number on one expression hold of the other, we
can represent the two expressions as nodes in a graph and identify the values
of their number features. The table lists the operations available for each
representation.

| Module | Use |
| --- | --- |
| [grammar](grammar.qvr.md) | Spans, the start category, and the quotation of atoms |
| [grammar.yield](grammar/yield.qvr.md) | Adjacent and interleaved components |
| [grammar.sign](grammar/sign.qvr.md) | Categories paired with lambda terms |
| [grammar.features](grammar/features.qvr.md) | Unification, subsumption, and generalization of flat bundles |
| [grammar.notation](grammar/notation.qvr.md) | Optional notation for bundles |
| [grammar.sorts](grammar/sorts.qvr.md) | Multiple inheritance and bounds in finite partial orders |
| [grammar.structures](grammar/structures.qvr.md) | Path equations, reentrancy, cyclicity, projection, and unification across roots |
| [grammar.comparison](grammar/comparison.qvr.md) | Graph subsumption and generalization |
| [grammar.appropriateness](grammar/appropriateness.qvr.md) | Inherited constraints on attributes and their values |
| [grammar.paths](grammar/paths.qvr.md) | Regular path queries on solved graphs |

## What remains specific to a formalism?

In the [examples involving several roots](grammar/examples/conformance.qvr.md),
we ask (i) which of the daughters shares its head with the mother and (ii) which
features the two daughters’ heads share. We can state both constraints
without committing ourselves to a particular inventory of linguistic types.

An analysis in Head-Driven Phrase Structure Grammar (HPSG) would have to specify
the types of signs and the constraints on each type. And an analysis in Lexical
Functional Grammar (LFG) would have to relate constituent structure to
functional structure and impose conditions on the latter, including completeness
and coherence. We leave these decisions to the grammars that use the operations
in the table.

## Checking the examples

Quivers reads the Markdown files directly. We can thus run the examples in this
directory using just the modules that ship with Quivers. The installation
command below includes the `layers` extra so that we can also resolve package
names on atproto. The commands assume Python 3.14 or later.

```sh
python -m pip install 'quivers[layers]>=0.87'
qvr lock
qvr fetch
qvr build --offline
qvr test .
```

Each example includes the lexical entries it uses.
