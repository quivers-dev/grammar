# Grammar

`grammar` provides the common types and operations for writing grammars in QVR.
It defines chart items for continuous and discontinuous constituents, pairs
categories with meanings, and represents the features that grammars constrain.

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

## Representing constituents and features

Use [`grammar`](grammar.qvr.md) for a chart whose constituents occupy one
interval and [`grammar.yield`](grammar/yield.qvr.md) when constituents may occupy
two. The [interleaving example](grammar/examples/interleaving.qvr.md) uses the
same lexical entry at two positions in the input and counts the resulting
derivations.

For agreement over atomic values, import
[`grammar.features`](grammar/features.qvr.md) and unify two flat descriptions.
The [agreement example](grammar/examples/attributes.qvr.md) combines third
person and singular number, using [attribute notation](grammar/notation.qvr.md)
to write the descriptions. Use [`grammar.sign`](grammar/sign.qvr.md) to pair a
category with a lambda term.

When two feature paths must refer to the same value, use
[`grammar.structures`](grammar/structures.qvr.md). Its operations work with
[sort hierarchies](grammar/sorts.qvr.md) and
[inherited appropriateness constraints](grammar/appropriateness.qvr.md).
[Graph comparison](grammar/comparison.qvr.md) compares how much information two
descriptions encode, and [path queries](grammar/paths.qvr.md) test whether a
solved graph contains a path matching a regular expression. A grammar defines
its own sign types and structural constraints.

Use [`grammar.derivation`](grammar/derivation.qvr.md) to inspect derivation
trees and align their leaves with an input. A parametrized fold lets the
same analysis operate on trees whose labels come from different formalisms.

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

## License

[MIT](LICENSE)
