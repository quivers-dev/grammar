# Pairing a category with a meaning

Two derivations of an expression may assign it the same syntactic category and
distinct interpretations. To keep track of both, we pair a category with an
untyped lambda term. In parameterizing `Sign` by the type of the category, we
allow grammars that differ in how they represent syntactic categories to use the
same representation of meanings. The [chart signature](../grammar.qvr.md)
provides the spans those grammars can associate with their signs.

```qvr
import std.syntax.lambda as L

export family Sign[C : Type] : Type
    constructor Paired : C * L.Lambda.Term -> Sign[C]

export define category[C : Type](s : Sign[C]) : C !{} =
    let Paired(c, _) = s
    return c

export define meaning[C : Type](s : Sign[C]) : L.Lambda.Term !{} =
    let Paired(_, term) = s
    return term
```

## Comparing meanings

Two terms that differ in the number of reduction steps we have already carried
out may nonetheless have the same normal form. We can inspect the term
associated with a sign using `meaning` or reduce it using `normal_meaning`.
Since the lambda calculus is untyped, we must ensure that reduction terminates
for the terms to which we apply the latter operation.

```qvr
export define normal_meaning[C : Type](s : Sign[C]) : L.Lambda.Term !{} =
    let term <- meaning[C](s)
    let normal <- L.Lambda.Term.normalize(term)
    return normal
```

## Binding in a deduction

A deduction that introduces a lambda abstraction can inherit the declaration of
`Lam` as a binder regardless of how it represents syntactic categories.

```qvr
export deduction signature Binding
    binders Lam
```
