# Pairing a category with a meaning

Two derivations of an expression may assign it the same syntactic category and
distinct interpretations. In *everyone saw someone*, for instance, both
derivations yield a sentence, but they differ in the relative scope of the two
quantifiers. To keep track of both dimensions, a grammar derives not
categories but *signs*, which pair a category with a meaning.

This module provides the type of signs, with meanings drawn from the [untyped
lambda terms](https://quivers.dev/reference/stdlib/syntax/lambda.qvr/) of the
Quivers standard library, the comparison of meanings by normal form, and a
signature that declares lambda abstraction as a binder.

## Signs

Let $C$ be a type of categories and $\Lambda$ the set of [lambda
terms](https://en.wikipedia.org/wiki/Lambda_calculus). A sign is a pair

$$
\langle c, m \rangle \in C \times \Lambda
$$

with projections `category` and `meaning`. In parameterizing `Sign` by $C$, we
allow grammars that differ in how they represent syntactic categories to use
the same representation of meanings. The [chart
signature](../grammar.qvr.md) provides the spans that those grammars can
associate with their signs.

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
out may nonetheless denote the same meaning. The term $(\lambda x.\
\mathit{bark}(x))\ \mathit{dog}$ and the term $\mathit{bark}(\mathit{dog})$,
for instance, are distinct as syntactic objects, and the first reduces to the
second in one step of beta reduction.

$$
(\lambda x.\ M)\ N \to_\beta M[x := N]
$$

A term is in [normal form](https://en.wikipedia.org/wiki/Beta_normal_form)
when no reduction applies to it, and by the [Church–Rosser
theorem](https://en.wikipedia.org/wiki/Church%E2%80%93Rosser_theorem) a term
has at most one normal form under beta reduction. Writing $m{\downarrow}$ for
the normal form of $m$, we can thus compare the meanings of two signs by
comparing $m_1{\downarrow}$ and $m_2{\downarrow}$. Because the standard
library represents bound variables by [de Bruijn
indices](https://en.wikipedia.org/wiki/De_Bruijn_index), two terms that differ
only in the names of their bound variables are already identical.

We can inspect the term associated with a sign using `meaning` or reduce it
using `normal_meaning`. Since the calculus is untyped, not every term has a
normal form: $(\lambda x.\ x\ x)\ (\lambda x.\ x\ x)$ reduces only to itself.
A grammar must thus ensure that reduction terminates for the terms to which it
applies `normal_meaning`, which it can do, for instance, by assigning its
lexical entries terms that are typable in a simply typed discipline.

```qvr
export define normal_meaning[C : Type](s : Sign[C]) : L.Lambda.Term !{} =
    let term <- meaning[C](s)
    let normal <- L.Lambda.Term.normalize(term)
    return normal
```

## Binding in a deduction

A rule that introduces a lambda abstraction binds a variable in the meaning of
its conclusion. A deduction can inherit the declaration of `Lam` as a binder
from the signature `Binding` regardless of how it represents syntactic
categories.

```qvr
export deduction signature Binding
    binders Lam
```

Signs say nothing about agreement or about where a constituent occurs in the
input. For the former, a grammar can take its categories $C$ to include
[feature bundles](features.qvr.md) or [feature
structures](structures.qvr.md), and for the latter it can pair signs with the
items of [the chart](../grammar.qvr.md) or of [the two-interval
chart](yield.qvr.md).
