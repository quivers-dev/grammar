# Grammar

Grammars written in different formalisms tend to need the same supporting
representations: items that say which part of an input a constituent
occupies, feature descriptions that constituents must match, pairs of
categories and meanings, and derivations that can be inspected after
parsing. `grammar` provides these representations for
[QVR](https://quivers.dev/reference/qvr/), together with the operations that
their mathematics supports, so that packages for particular formalisms can
share them.

Each module is a [literate
program](https://quivers.dev/reference/qvr/literate-modules/): it states a
problem, defines the objects that address it, and gives the code that
realizes the definitions, with tests that check both what the code accepts
and what it rejects.

## Add to a QVR project

Install Quivers with the `layers` extra using Python 3.14 or later. Run
`qvr add` from the directory containing your project's `qvr.toml`.

```sh
python -m pip install 'quivers[layers]>=0.87'
qvr add grammar
```

Quivers resolves `grammar` through its default atproto index. See the
[package guide](https://quivers.dev/reference/qvr/packages/) for version
constraints and lockfiles.

## What the package provides

| Module | Provides | Mathematical content |
|---|---|---|
| [`grammar`](grammar.qvr.md) | chart items over one interval; quotation of atoms | items $[i, j, X]$ of a deductive parser |
| [`grammar.yield`](grammar/yield.qvr.md) | chart items over two intervals; concatenation and interleaving | fan-out two; linear, nonerasing yield functions |
| [`grammar.features`](grammar/features.qvr.md) | flat feature bundles | partial functions under extension; unification as join, generalization as meet |
| [`grammar.notation`](grammar/notation.qvr.md) | a notation for bundles | interpretation by structural recursion |
| [`grammar.sorts`](grammar/sorts.qvr.md) | sort hierarchies with multiple inheritance | the subtype order; meets and joins of finite sets of sorts |
| [`grammar.structures`](grammar/structures.qvr.md) | feature structures with shared values | rooted graphs; congruence closure; unification at a path |
| [`grammar.comparison`](grammar/comparison.qvr.md) | subsumption and generalization of graphs | morphisms of feature structures; the product construction |
| [`grammar.appropriateness`](grammar/appropriateness.qvr.md) | attribute declarations inherited through the hierarchy | well-typed and totally well-typed structures |
| [`grammar.paths`](grammar/paths.qvr.md) | regular path expressions over a solved graph | functional uncertainty as reachability |
| [`grammar.sign`](grammar/sign.qvr.md) | category–meaning pairs | lambda terms compared by normal form |
| [`grammar.derivation`](grammar/derivation.qvr.md) | derivation trees, folds, and alignment with an input | catamorphisms; alignment as a bijection between leaves and tokens |
| [`grammar.address`](grammar/address.qvr.md) | subtrees, replacement, size, depth, and structural relations | tree domains; dominance, precedence, and c-command |

## Representing constituents and features

Use [`grammar`](grammar.qvr.md) for a chart whose constituents occupy one
interval and [`grammar.yield`](grammar/yield.qvr.md) when constituents may
occupy two. The [interleaving example](grammar/examples/interleaving.qvr.md)
derives the cross-serial order *a b a b* from two discontinuous constituents
and counts the resulting derivations.

For agreement over atomic values, import
[`grammar.features`](grammar/features.qvr.md) and unify two flat
descriptions. The [agreement example](grammar/examples/attributes.qvr.md)
combines third person and singular number, using [attribute
notation](grammar/notation.qvr.md) to write the descriptions. Use
[`grammar.sign`](grammar/sign.qvr.md) to pair a category with a lambda term.

When two feature paths must refer to the same value, use
[`grammar.structures`](grammar/structures.qvr.md). Its operations work with
[sort hierarchies](grammar/sorts.qvr.md) and [inherited appropriateness
constraints](grammar/appropriateness.qvr.md). [Graph
comparison](grammar/comparison.qvr.md) compares how much information two
descriptions encode, and [path queries](grammar/paths.qvr.md) test whether a
solved graph contains a path matching a regular expression. The [structure
sharing examples](grammar/examples/conformance.qvr.md) work through each of
these on small graphs. A grammar defines its own sign types and structural
constraints.

## Inspecting derivations

Use [`grammar.derivation`](grammar/derivation.qvr.md) to represent a proof as
a tree whose leaves record input positions, and to
[align](grammar/examples/derivation.qvr.md) those leaves with an input. A
parametrized fold lets the same analysis operate on trees whose labels come
from different formalisms.

Use [`grammar.address`](grammar/address.qvr.md) to refer to the nodes of a
derivation by address: select or replace the subtree at an address, measure
the size and depth of a tree, and test dominance, precedence, and c-command
between two nodes. The [binding example](grammar/examples/command.qvr.md)
uses c-command to find the noun phrases that can serve as the antecedent of
a reflexive.

## Run the examples and tests

From this repository's root, run the following commands. Quivers reads the
`.qvr.md` files directly. The examples include the lexical entries they use.

```sh
qvr lock
qvr fetch
qvr build --offline
qvr test grammar/examples/attributes.qvr.md
qvr test .
```

## References

The works cited across the modules are collected in
[REFERENCES.md](REFERENCES.md), each with the modules that cite it.

## License

[MIT](LICENSE)
