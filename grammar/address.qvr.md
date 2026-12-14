# Addresses

draft

```qvr
import std.data as D
import grammar.derivation as V

export define label[A : Type](tree : V.Tree[A]) : A !{} =
    case tree
        V.Tip(a, _) =>
            return a
        V.DerivationBranch(a, _) =>
            return a

export define children[A : Type](tree : V.Tree[A]) : D.List[V.Tree[A]] !{} =
    case tree
        V.Tip(_, _) =>
            return D.Nil
        V.DerivationBranch(_, daughters) =>
            return daughters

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

export define label_at[A : Type](tree : V.Tree[A], address : D.List[Int]) : D.Option[A] !{} =
    let found <- subtree[A](tree, address)
    case found
        D.None =>
            return D.None
        D.Some(node) =>
            let a <- label[A](node)
            return D.Some(a)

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

export define domain[A : Type](tree : V.Tree[A]) : D.List[D.List[Int]] !{} =
    V.fold[A, D.List[D.List[Int]]](tree, single, gather)
where
    define single(occurrence : V.Occurrence[A]) : D.List[D.List[Int]] !{} =
        let V.Occurs(_, _, address) = occurrence
        return D.Cons(address, D.Nil)

    define gather(a : A, address : D.List[Int], results : D.List[D.List[D.List[Int]]]) : D.List[D.List[Int]] !{} =
        let below <- D.concat[D.List[Int]](results)
        return D.Cons(address, below)

export define common_ancestor(a : D.List[Int], b : D.List[Int]) : D.List[Int] !{} =
    case (a, b)
        (D.Cons(i, aa), D.Cons(j, bb)) if i == j =>
            let rest <- common_ancestor(aa, bb)
            return D.Cons(i, rest)
        _ =>
            return D.Nil

export define dominates(a : D.List[Int], b : D.List[Int]) : Bool !{} =
    case (a, b)
        (D.Nil, _) =>
            return true
        (D.Cons(i, aa), D.Cons(j, bb)) if i == j =>
            dominates(aa, bb)
        _ =>
            return false

export define properly_dominates(a : D.List[Int], b : D.List[Int]) : Bool !{} =
    let above <- dominates(a, b)
    let below <- dominates(b, a)
    return above && not below

export define precedes(a : D.List[Int], b : D.List[Int]) : Bool !{} =
    case (a, b)
        (D.Cons(i, aa), D.Cons(j, bb)) =>
            if i == j then
                precedes(aa, bb)
            else
                return i < j
        _ =>
            return false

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

```qvr
define clause() : V.Tree[String] !{} =
    let subject = V.DerivationBranch("NP", D.Cons(V.Tip("Jo", V.AtToken(0)), D.Nil))
    let object = V.DerivationBranch("NP", D.Cons(V.Tip("herself", V.AtToken(2)), D.Nil))
    let predicate = V.DerivationBranch("VP", D.Cons(V.Tip("saw", V.AtToken(1)), D.Cons(object, D.Nil)))
    return V.DerivationBranch("S", D.Cons(subject, D.Cons(predicate, D.Nil)))

test "draft" =
    let t = clause()
    expect size[String](t) == 7
    expect depth[String](t) == 3
    expect label_at[String](t, D.Cons(1, D.Cons(1, D.Nil))) == D.Some("NP")
    expect label_at[String](t, D.Cons(2, D.Nil)) == D.None
    expect label_at[String](t, D.Cons(-1, D.Nil)) == D.None
    expect c_commands[String](t, D.Cons(0, D.Cons(0, D.Nil)), D.Cons(1, D.Cons(1, D.Cons(0, D.Nil))))
    expect not c_commands[String](t, D.Cons(1, D.Cons(1, D.Cons(0, D.Nil))), D.Cons(0, D.Nil))
    expect domain[String](t) == D.Cons(D.Nil, D.Nil)
```
