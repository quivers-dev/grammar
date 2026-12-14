# Changelog

## 0.3.0

- Add `grammar.address`, which names the nodes of a derivation tree by Gorn address: select or replace the subtree at an address, compare two trees, and compute a tree's size, depth, and domain.
- Test dominance, precedence, and c-command between two addresses, and find their lowest common ancestor and lowest branching ancestor.
- Add a binding example that uses c-command to separate a subject from a possessor as the antecedent of a reflexive.
- State the mathematics behind each module in LaTeX: inference rules for chart items, the order-theoretic definitions of unification, subsumption, and generalization, and the semantics of regular path expressions.
- Cite sources in one author-year format with DOI links, and collect them in `REFERENCES.md`.

## 0.2.0

- Add parameterized derivation trees, with input token indices and silent boundaries separate from proof addresses.
- Inspect leaves, remap locations, validate alignment, or fold over a derivation with user-defined computations.
- Add package overviews and link the literate modules to related operations and examples.
