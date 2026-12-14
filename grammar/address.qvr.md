# Which node of a derivation is which?

Generalizations about binding, scope, and agreement are often stated over the
positions of a tree and not over its labels. In *Jo saw herself*, for instance,
the reflexive is licensed because of where its antecedent sits relative to it,
and two occurrences of the label `NP` must be kept apart to say so. To state
such a generalization over a [derivation tree](derivation.qvr.md), we need (i)
a name for each node that is independent of its label and (ii) the structural
relations that hold between two such names.

Following [Gorn (1967)](https://doi.org/10.3138/9781487592769-008), we name a
node by its *address*: the sequence of daughter indices on the path from the
root. This module provides the operations that addresses support on a
[`Tree`](derivation.qvr.md): selection and replacement of the subtree at an
address, the size and depth of a tree, and the relations of dominance,
precedence, and c-command.

## Tree domains

Let $\mathbb{N}^{\ast}$ be the set of finite sequences of natural numbers,
with $\varepsilon$ the empty sequence and $uv$ the concatenation of $u$ and
$v$. A *tree domain* is a finite, nonempty set $D \subseteq
\mathbb{N}^{\ast}$ that satisfies two closure conditions.

$$
uv \in D \implies u \in D
\qquad\qquad
ui \in D \text{ and } j < i \implies uj \in D
$$

The first condition says that every node other than the root $\varepsilon$
has a mother, and the second that the daughters of a node are numbered
consecutively from zero. A tree with labels in $A$ is then a function $t : D
\to A$. The address stored in an
[`Occurrence`](derivation.qvr.md) by [`leaves`](derivation.qvr.md) and
[`fold`](derivation.qvr.md) is an element of this domain, represented as a
list of integers.

We first give uniform access to the label and the daughters of a node. A leaf
has no daughters, and so `children` returns the empty list for it.

```qvr
import std.data as D
import grammar.derivation as V

#! Return the label at the root of the tree.
export define label[A : Type](tree : V.Tree[A]) : A !{} =
    case tree
        V.Tip(a, _) =>
            return a
        V.DerivationBranch(a, _) =>
            return a

#! Return the daughters of the root in order. A leaf has none.
export define children[A : Type](tree : V.Tree[A]) : D.List[V.Tree[A]] !{} =
    case tree
        V.Tip(_, _) =>
            return D.Nil
        V.DerivationBranch(_, daughters) =>
            return daughters
```

## Selecting a subtree

The subtree of $t$ at $u \in D$, written $t/u$, has the domain $\lbrace v :
uv \in D \rbrace$ and the labeling $(t/u)(v) = t(uv)$. Selection is thus a
partial operation on arbitrary sequences: it is defined exactly when $u \in
D$. We compute it by following one daughter index at a time, and we return
`D.None` as soon as an index is negative, falls beyond the last daughter, or
would descend below a leaf.

```qvr
#! Return the subtree at the address, or `D.None` if the address lies outside
#! the tree's domain.
export define subtree[A : Type](tree : V.Tree[A], address : D.List[Int]) : D.Option[V.Tree[A]] !{} =
    case address
        D.Nil =>
            return D.Some(tree)
        D.Cons(i, rest) =>
            let daughters <- children[A](tree)
            let daughter <- D.nth[V.Tree[A]](daughters, i)
            case daughter
                D.None =>
                    return D.None
                D.Some(child) =>
                    subtree[A](child, rest)

#! Return the label of the node at the address, if the address is in the domain.
export define label_at[A : Type](tree : V.Tree[A], address : D.List[Int]) : D.Option[A] !{} =
    let found <- subtree[A](tree, address)
    case found
        D.None =>
            return D.None
        D.Some(node) =>
            let a <- label[A](node)
            return D.Some(a)
```

## Replacing a subtree

The dual operation $t[u \mapsto s]$ replaces the subtree at $u$ with $s$ and
leaves every node that $u$ does not dominate in place. Substitution of this
kind is what combines elementary structures in tree-rewriting formalisms, and
it is also how we state a minimal pair: two derivations that differ in exactly
one constituent. The two operations satisfy the following laws for every $u
\in D$.

$$
t[u \mapsto s]/u = s
\qquad\qquad
t[u \mapsto t/u] = t
$$

As with selection, replacement is undefined when $u \notin D$. In particular,
we do not extend a tree by replacing at an address one step beyond its last
daughter, since the result of doing so would depend on a position that the
tree does not contain.

```qvr
#! Replace the subtree at the address, or return `D.None` if the address lies
#! outside the tree's domain.
export define replace[A : Type](tree : V.Tree[A], address : D.List[Int], replacement : V.Tree[A]) : D.Option[V.Tree[A]] !{} =
    case (address, tree)
        (D.Nil, _) =>
            return D.Some(replacement)
        (D.Cons(i, rest), V.DerivationBranch(a, daughters)) =>
            let updated <- replace_child[A](daughters, i, rest, replacement)
            case updated
                D.None =>
                    return D.None
                D.Some(changed) =>
                    return D.Some(V.DerivationBranch(a, changed))
        _ =>
            return D.None

define replace_child[A : Type](daughters : D.List[V.Tree[A]], index : Int, rest : D.List[Int], replacement : V.Tree[A]) : D.Option[D.List[V.Tree[A]]] !{} =
    case daughters
        D.Nil =>
            return D.None
        D.Cons(first, others) =>
            if index == 0 then
                let changed <- replace[A](first, rest, replacement)
                case changed
                    D.None =>
                        return D.None
                    D.Some(child) =>
                        return D.Some(D.Cons(child, others))
            else
                if index < 0 then
                    return D.None
                else
                    let later <- replace_child[A](others, index - 1, rest, replacement)
                    case later
                        D.None =>
                            return D.None
                        D.Some(changed) =>
                            return D.Some(D.Cons(first, changed))
```

To test the second law we need to compare two trees. Since the type of labels
is a parameter, `equal` takes the equality on labels as an argument. Two trees
are equal just in case they have the same domain, the same label at each
address, and the same location at each leaf.

```qvr
#! Check whether two trees have the same shape, labels, and leaf locations.
export define equal[A : Type](eq : A * A -> Bool !{}, left : V.Tree[A], right : V.Tree[A]) : Bool !{} =
    case (left, right)
        (V.Tip(a, p), V.Tip(b, q)) =>
            let same_label <- eq(a, b)
            let same_place <- V.Location.eq(p, q)
            return same_label && same_place
        (V.DerivationBranch(a, xs), V.DerivationBranch(b, ys)) =>
            let same_label <- eq(a, b)
            if same_label then
                equal_children[A](eq, xs, ys)
            else
                return false
        _ =>
            return false

define equal_children[A : Type](eq : A * A -> Bool !{}, xs : D.List[V.Tree[A]], ys : D.List[V.Tree[A]]) : Bool !{} =
    case (xs, ys)
        (D.Nil, D.Nil) =>
            return true
        (D.Cons(x, xx), D.Cons(y, yy)) =>
            let same <- equal[A](eq, x, y)
            if same then
                equal_children[A](eq, xx, yy)
            else
                return false
        _ =>
            return false
```

## Size and depth

The *size* of a tree is the number of its nodes, $|D|$, and its *depth* is
the length of its longest address, $\max_{u \in D} |u|$. Both are instances
of [`fold`](derivation.qvr.md): a leaf contributes one node at depth zero, and
a branch adds one to the sum, or to the maximum, of the values computed for
its daughters. A branch without daughters has depth zero under this
definition, since its only address is $\varepsilon$.

```qvr
#! Count the nodes of the tree.
export define size[A : Type](tree : V.Tree[A]) : Int !{} =
    V.fold[A, Int](tree, one, count)
where
    define one(occurrence : V.Occurrence[A]) : Int !{} =
        return 1

    define count(a : A, address : D.List[Int], results : D.List[Int]) : Int !{} =
        let below <- D.fold_left[Int, Int](plus, 0, results)
        return below + 1

    define plus(x : Int, y : Int) : Int !{} =
        return x + y

#! Return the length of the longest address in the tree.
export define depth[A : Type](tree : V.Tree[A]) : Int !{} =
    V.fold[A, Int](tree, zero, deepest)
where
    define zero(occurrence : V.Occurrence[A]) : Int !{} =
        return 0

    define deepest(a : A, address : D.List[Int], results : D.List[Int]) : Int !{} =
        case results
            D.Nil =>
                return 0
            _ =>
                let below <- D.fold_left[Int, Int](larger, 0, results)
                return below + 1

    define larger(x : Int, y : Int) : Int !{} =
        if x < y then
            return y
        else
            return x
```

## Enumerating the domain

`domain` lists every address of a tree in
[preorder](https://en.wikipedia.org/wiki/Tree_traversal): a node comes before
its daughters, and the daughters follow in order. The length of the result is
the size of the tree, and each of its elements selects a subtree.

```qvr
#! List the addresses of the tree in preorder.
export define domain[A : Type](tree : V.Tree[A]) : D.List[D.List[Int]] !{} =
    V.fold[A, D.List[D.List[Int]]](tree, single, gather)
where
    define single(occurrence : V.Occurrence[A]) : D.List[D.List[Int]] !{} =
        let V.Occurs(_, _, address) = occurrence
        return D.Cons(address, D.Nil)

    define gather(a : A, address : D.List[Int], results : D.List[D.List[D.List[Int]]]) : D.List[D.List[Int]] !{} =
        let below <- D.concat[D.List[Int]](results)
        return D.Cons(address, below)
```

## Dominance and precedence

Two relations on addresses carry most of the structural content of a tree. An
address $u$ *dominates* $v$, written $u \trianglelefteq v$, just in case $u$
is a prefix of $v$. An address $u$ *precedes* $v$, written $u \prec v$, just
in case the two diverge and $u$ takes the earlier daughter at the point of
divergence.

$$
u \trianglelefteq v \iff \exists w.\ v = uw
\qquad\qquad
u \prec v \iff \exists w, u', v', i < j.\ u = wiu' \text{ and } v = wjv'
$$

Dominance is a [partial order](https://ncatlab.org/nlab/show/partial+order),
and we write $u \triangleleft v$ for its strict part. The meet of two
addresses in this order is their longest common prefix, which names the lowest
node that dominates both.

```qvr
#! Return the longest common prefix of the two addresses, i.e. the address of
#! the lowest node that dominates both.
export define common_ancestor(a : D.List[Int], b : D.List[Int]) : D.List[Int] !{} =
    case (a, b)
        (D.Cons(i, aa), D.Cons(j, bb)) if i == j =>
            let rest <- common_ancestor(aa, bb)
            return D.Cons(i, rest)
        _ =>
            return D.Nil
```

Dominance and precedence are mutually exclusive and jointly exhaustive. That
is, for any two addresses $u$ and $v$, exactly one of the following holds.

$$
u = v \qquad u \triangleleft v \qquad v \triangleleft u \qquad u \prec v
\qquad v \prec u
$$

This follows from comparing the two sequences at the first position where
they differ. If there is no such position within the shorter sequence, one is
a prefix of the other, and otherwise the daughter indices at that position
order them. The preorder that `domain` returns is the linear order in which
$u$ comes before $v$ just in case $u \triangleleft v$ or $u \prec v$.

```qvr
#! Check whether the first address is a prefix of the second. Dominance is
#! reflexive.
export define dominates(a : D.List[Int], b : D.List[Int]) : Bool !{} =
    case (a, b)
        (D.Nil, _) =>
            return true
        (D.Cons(i, aa), D.Cons(j, bb)) if i == j =>
            dominates(aa, bb)
        _ =>
            return false

#! Check whether the first address is a proper prefix of the second.
export define properly_dominates(a : D.List[Int], b : D.List[Int]) : Bool !{} =
    let above <- dominates(a, b)
    let below <- dominates(b, a)
    return above && not below

#! Check whether the two addresses diverge with the first taking the earlier
#! daughter. Neither address then dominates the other.
export define precedes(a : D.List[Int], b : D.List[Int]) : Bool !{} =
    case (a, b)
        (D.Cons(i, aa), D.Cons(j, bb)) =>
            if i == j then
                precedes(aa, bb)
            else
                return i < j
        _ =>
            return false
```

## C-command

Dominance and precedence do not by themselves determine which noun phrases can
serve as the antecedent of a reflexive. In *Jo saw herself*, the subject
neither dominates nor is dominated by the object, and the same holds of the
possessor in *Jo's sister saw herself*, which cannot be the antecedent. The
relation standardly used to separate the two cases is
[c-command](https://en.wikipedia.org/wiki/C-command), a member of the family
of command relations studied by [Barker and Pullum
(1990)](https://doi.org/10.1007/BF00630515).

Let $\beta_t(u)$ be the longest proper prefix of $u$ that has at least two
daughters in $t$, if there is one. Then $u$ c-commands $v$ in $t$ just in case
the following three conditions hold.

$$
u, v \in D
\qquad\qquad
u \not\trianglelefteq v \text{ and } v \not\trianglelefteq u
\qquad\qquad
\beta_t(u) \trianglelefteq v
$$

Unlike dominance and precedence, c-command depends on the tree and not only
on the two addresses, because whether a node branches is a fact about the
tree's domain. Passing over the nonbranching nodes matters for derivations
that contain unary steps: a word that is the sole daughter of its phrase
c-commands whatever that phrase c-commands.

One might instead define the relation on the mother of $u$, which requires no
reference to the tree. While this simpler relation coincides with c-command
on trees in which every branch has at least two daughters, it would make the
result depend on whether a grammar records a unary step, and so we use the
branching-node definition. This choice does not settle which command relation
a particular analysis of binding should use.

```qvr
#! Return the address of the mother, or `D.None` at the root.
export define parent(a : D.List[Int]) : D.Option[D.List[Int]] !{} =
    case a
        D.Nil =>
            return D.None
        D.Cons(_, D.Nil) =>
            return D.Some(D.Nil)
        D.Cons(i, rest) =>
            let above <- parent(rest)
            case above
                D.None =>
                    return D.None
                D.Some(p) =>
                    return D.Some(D.Cons(i, p))

#! Return the longest proper prefix of the address whose node has at least two
#! daughters, if there is one.
export define branching_ancestor[A : Type](tree : V.Tree[A], a : D.List[Int]) : D.Option[D.List[Int]] !{} =
    let above <- parent(a)
    case above
        D.None =>
            return D.None
        D.Some(p) =>
            let node <- subtree[A](tree, p)
            case node
                D.None =>
                    return D.None
                D.Some(mother) =>
                    let daughters <- children[A](mother)
                    case daughters
                        D.Cons(_, D.Cons(_, _)) =>
                            return D.Some(p)
                        _ =>
                            branching_ancestor[A](tree, p)

#! Check whether the node at the first address c-commands the node at the
#! second: both are in the domain, neither dominates the other, and the lowest
#! branching node properly dominating the first dominates the second.
export define c_commands[A : Type](tree : V.Tree[A], a : D.List[Int], b : D.List[Int]) : Bool !{} =
    let commander <- subtree[A](tree, a)
    let commanded <- subtree[A](tree, b)
    let over <- dominates(a, b)
    let under <- dominates(b, a)
    let branching <- branching_ancestor[A](tree, a)
    case (commander, commanded, branching)
        (D.Some(_), D.Some(_), D.Some(p)) =>
            let reaches <- dominates(p, b)
            return reaches && not over && not under
        _ =>
            return false
```

## A transitive clause

To see the operations at work, consider a derivation of *Jo saw herself* in
which each noun phrase is a unary projection of its word. The subject is at
address $0$, the verb phrase at $1$, and the object at $1 \cdot 1$.

```qvr
define clause() : V.Tree[String] !{} =
    let subject = V.DerivationBranch("NP", D.Cons(V.Tip("Jo", V.AtToken(0)), D.Nil))
    let object = V.DerivationBranch("NP", D.Cons(V.Tip("herself", V.AtToken(2)), D.Nil))
    let predicate = V.DerivationBranch("VP", D.Cons(V.Tip("saw", V.AtToken(1)), D.Cons(object, D.Nil)))
    return V.DerivationBranch("S", D.Cons(subject, D.Cons(predicate, D.Nil)))

define same_address(a : D.List[Int], b : D.List[Int]) : Bool !{} =
    D.List.eq[Int](D.eq_int, a, b)

define has_label(tree : V.Tree[String], address : D.List[Int], expected : D.Option[String]) : Bool !{} =
    let found <- label_at[String](tree, address)
    D.Option.eq[String](D.eq_string, found, expected)
```

Selection succeeds at the object and fails at each kind of address outside
the domain: a third daughter of the root, a negative index, and a position
below a leaf.

```qvr
define selects() : Bool !{} =
    let t <- clause()
    let top : D.List[Int] = D.Nil
    let object <- has_label(t, D.Cons(1, D.Cons(1, D.Nil)), D.Some("NP"))
    let root <- has_label(t, top, D.Some("S"))
    let beyond <- has_label(t, D.Cons(2, D.Nil), D.None)
    let negative <- has_label(t, D.Cons(-1, D.Nil), D.None)
    let below_leaf <- has_label(t, D.Cons(0, D.Cons(0, D.Cons(0, D.Nil))), D.None)
    return object && root && beyond && negative && below_leaf

test "selection is defined exactly on the tree domain" =
    expect selects()
```

Replacing the object with the pronoun *her* yields a tree with one node fewer,
and the two laws hold at the object's address. Replacement fails at the same
addresses at which selection does.

```qvr
define replaces() : Bool !{} =
    let t <- clause()
    let pronoun = V.Tip("her", V.AtToken(2))
    let object = D.Cons(1, D.Cons(1, D.Nil))
    let changed <- replace[String](t, object, pronoun)
    let original <- subtree[String](t, object)
    case (changed, original)
        (D.Some(minimal), D.Some(reflexive)) =>
            let selected <- subtree[String](minimal, object)
            let restored <- replace[String](minimal, object, reflexive)
            let smaller <- size[String](minimal)
            case (selected, restored)
                (D.Some(s), D.Some(r)) =>
                    let first <- equal[String](D.eq_string, s, pronoun)
                    let second <- equal[String](D.eq_string, r, t)
                    let distinct <- equal[String](D.eq_string, minimal, t)
                    return first && second && not distinct && smaller == 6
                _ =>
                    return false
        _ =>
            return false

define rejects() : Bool !{} =
    let t <- clause()
    let pronoun = V.Tip("her", V.AtToken(2))
    let beyond <- replace[String](t, D.Cons(2, D.Nil), pronoun)
    let negative <- replace[String](t, D.Cons(-1, D.Nil), pronoun)
    let below_leaf <- replace[String](t, D.Cons(0, D.Cons(0, D.Cons(0, D.Nil))), pronoun)
    let a <- D.is_some[V.Tree[String]](beyond)
    let b <- D.is_some[V.Tree[String]](negative)
    let c <- D.is_some[V.Tree[String]](below_leaf)
    return not a && not b && not c

test "replacement and selection satisfy both laws" =
    expect replaces()

test "replacement does not extend a tree" =
    expect rejects()
```

The clause has seven nodes and depth three, and its domain in preorder runs
from the root through the subject to the reflexive.

```qvr
define measures() : Bool !{} =
    let t <- clause()
    let nodes <- size[String](t)
    let deepest <- depth[String](t)
    let leaf <- depth[String](V.Tip("Jo", V.Unlocated))
    let childless : D.List[V.Tree[String]] = D.Nil
    let empty <- depth[String](V.DerivationBranch("S", childless))
    return nodes == 7 && deepest == 3 && leaf == 0 && empty == 0

define enumerates() : Bool !{} =
    let t <- clause()
    let top : D.List[Int] = D.Nil
    let addresses <- domain[String](t)
    let expected = D.Cons(top, D.Cons(D.Cons(0, D.Nil), D.Cons(D.Cons(0, D.Cons(0, D.Nil)), D.Cons(D.Cons(1, D.Nil), D.Cons(D.Cons(1, D.Cons(0, D.Nil)), D.Cons(D.Cons(1, D.Cons(1, D.Nil)), D.Cons(D.Cons(1, D.Cons(1, D.Cons(0, D.Nil))), D.Nil)))))))
    D.List.eq[D.List[Int]](same_address, addresses, expected)

test "size counts nodes and depth is the longest address" =
    expect measures()

test "the domain is listed in preorder" =
    expect enumerates()
```

We check the exclusivity of the five relations exhaustively over the
forty-nine pairs of addresses in this domain, counting how many of them hold
of each pair.

```qvr
define unit(flag : Bool) : Int !{} =
    if flag then
        return 1
    else
        return 0

define exclusive(a : D.List[Int], b : D.List[Int]) : Bool !{} =
    let same <- same_address(a, b)
    let above <- properly_dominates(a, b)
    let below <- properly_dominates(b, a)
    let before <- precedes(a, b)
    let after <- precedes(b, a)
    let n1 <- unit(same)
    let n2 <- unit(above)
    let n3 <- unit(below)
    let n4 <- unit(before)
    let n5 <- unit(after)
    return n1 + n2 + n3 + n4 + n5 == 1

define exclusive_with(a : D.List[Int], others : D.List[D.List[Int]]) : Bool !{} =
    case others
        D.Nil =>
            return true
        D.Cons(b, rest) =>
            let ok <- exclusive(a, b)
            if ok then
                exclusive_with(a, rest)
            else
                return false

define exclusive_over(todo : D.List[D.List[Int]], all : D.List[D.List[Int]]) : Bool !{} =
    case todo
        D.Nil =>
            return true
        D.Cons(a, rest) =>
            let ok <- exclusive_with(a, all)
            if ok then
                exclusive_over(rest, all)
            else
                return false

define partitions() : Bool !{} =
    let t <- clause()
    let addresses <- domain[String](t)
    exclusive_over(addresses, addresses)

define orders() : Bool !{} =
    let subject = D.Cons(0, D.Nil)
    let verb = D.Cons(1, D.Cons(0, D.Nil))
    let object = D.Cons(1, D.Cons(1, D.Nil))
    let a <- precedes(subject, object)
    let b <- precedes(object, subject)
    let c <- dominates(D.Cons(1, D.Nil), object)
    let d <- dominates(object, D.Cons(1, D.Nil))
    let e <- dominates(object, object)
    let f <- properly_dominates(object, object)
    let g <- precedes(D.Cons(1, D.Nil), object)
    let lowest <- common_ancestor(verb, object)
    let h <- same_address(lowest, D.Cons(1, D.Nil))
    return a && not b && c && not d && e && not f && not g && h

test "exactly one of identity, dominance, and precedence holds of each pair" =
    expect partitions()

test "dominance is the prefix order and precedence follows the first divergence" =
    expect orders()
```

The subject *Jo* c-commands the reflexive from inside its unary noun phrase,
since the lowest branching node above it is the root. The reflexive does not
c-command *Jo*: the lowest branching node above it is the verb phrase. Nor
does c-command hold between a node and one that it dominates, from the root,
or to an address outside the domain.

```qvr
define commands() : Bool !{} =
    let t <- clause()
    let top : D.List[Int] = D.Nil
    let jo = D.Cons(0, D.Cons(0, D.Nil))
    let herself = D.Cons(1, D.Cons(1, D.Cons(0, D.Nil)))
    let a <- c_commands[String](t, jo, herself)
    let b <- c_commands[String](t, herself, jo)
    let c <- c_commands[String](t, herself, D.Cons(1, D.Cons(0, D.Nil)))
    let d <- c_commands[String](t, D.Cons(1, D.Nil), herself)
    let e <- c_commands[String](t, top, herself)
    let f <- c_commands[String](t, jo, D.Cons(2, D.Nil))
    let g <- c_commands[String](t, D.Cons(2, D.Nil), jo)
    let node <- branching_ancestor[String](t, jo)
    let h <- D.Option.eq[D.List[Int]](same_address, node, D.Some(top))
    return a && not b && c && not d && not e && not f && not g && h

test "c-command passes over unary steps and excludes dominance" =
    expect commands()
```

The [binding example](examples/command.qvr.md) applies these relations to the
contrast between a subject and a possessor. For the input positions of leaves,
as opposed to their positions in the proof, see
[`align`](derivation.qvr.md), and for constituents whose yields are
discontinuous during deduction, see [the two-interval chart](yield.qvr.md).

## References

- Barker, C., & Pullum, G. K. (1990). A theory of command relations. *Linguistics and Philosophy*, 13(1), 1–34. [doi:10.1007/BF00630515](https://doi.org/10.1007/BF00630515)
- Gorn, S. (1967). Explicit definitions and linguistic dominoes. In J. F. Hart & S. Takasu (Eds.), *Systems and computer science* (pp. 77–115). University of Toronto Press. [doi:10.3138/9781487592769-008](https://doi.org/10.3138/9781487592769-008)
