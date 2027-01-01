//! Inductive types that Lean accepts and that refer to each other in less common ways, each
//! with a twin that proves too much or breaks a rule and must be rejected.

mod common;
use common::*;

/// mutual
///   inductive F (α : Type) | mk : G α → F α
///   inductive G (α : Type) | nil : G α | cons : β → F α → G α
/// where β is `α`, or `α → False` for the unsound twin.
fn forest(x: &mut Ex, positive: bool) {
    let (t, f, g, ff) = (x.type0(), x.c("F"), x.c("G"), x.c("False"));
    let (v0, v1, v2) = (x.bvar(0), x.bvar(1), x.bvar(2));
    let family = x.pi(t, t);
    let (g0, f1, g2) = (x.app(g, &[v0]), x.app(f, &[v1]), x.app(g, &[v2]));
    let mk = x.pi(g0, f1);
    let mk = x.pi(t, mk);
    let nil = x.pi(t, g0);
    let beta = if positive { v0 } else { x.pi(v0, ff) };
    let cons = x.pi(f1, g2);
    let cons = x.pi(beta, cons);
    let cons = x.pi(t, cons);
    x.inductive(&[], 1, &[("F", family, &[("F.mk", mk)]), ("G", family, &[("G.nil", nil), ("G.cons", cons)])]);
}

/// `inductive T | node : G T → T`: the types `F T` and `G T` both join the block of `T`, in the
/// order in which they were declared, and the recursor computes through them.
#[test]
fn nesting_inside_a_mutual_type() {
    for (positive, depth) in [(true, 2), (true, 1), (false, 2)] {
        let mut x = Ex::new();
        logic(&mut x);
        nat(&mut x);
        eq(&mut x);
        forest(&mut x, positive);
        let (type0, t, n) = (x.type0(), x.c("T"), x.c("Nat"));
        let (fc, gc) = (x.c("F"), x.c("G"));
        let (ft, gt) = (x.app(fc, &[t]), x.app(gc, &[t]));
        let node = x.pi(gt, t);
        x.inductive(&[], 0, &[("T", type0, &[("T.node", node)])]);
        if !positive {
            rejected(&x, "negative occurrence through a mutual type");
            continue;
        }
        // depth : T → Nat, 1 + the depth of the first child (0 for none)
        let (one, v0, v1, succ, zero) = (x.lvl(1), x.bvar(0), x.bvar(1), x.c("Nat.succ"), x.c("Nat.zero"));
        let motives: Vec<usize> = [t, ft, gt].into_iter().map(|d| x.lam(d, n)).collect();
        let s = x.app(succ, &[v0]);
        let m_node = { let l = x.lam(n, s); x.lam(gt, l) };
        let m_mk = { let l = x.lam(n, v0); x.lam(gt, l) };
        let m_cons = { let l = x.lam(n, v1); let l = x.lam(n, l); let l = x.lam(ft, l); x.lam(t, l) };
        let rec = x.cnst("T.rec", &[one]);
        let (gnil, gcons, fmk, tnode) = (x.c("G.nil"), x.c("G.cons"), x.c("F.mk"), x.c("T.node"));
        let empty = x.app(gnil, &[t]);
        let leaf = x.app(tnode, &[empty]);
        let rest = x.app(fmk, &[t, empty]);
        let one_child = x.app(gcons, &[t, leaf, rest]);
        let tree = x.app(tnode, &[one_child]);
        let value = x.app(rec, &[motives[0], motives[1], motives[2], m_node, m_mk, zero, m_cons, tree]);
        let claim = x.nat_lit(&depth.to_string());
        let (e, refl) = (x.cnst("Eq", &[one]), x.cnst("Eq.refl", &[one]));
        let (stmt, proof) = (x.app(e, &[n, value, claim]), x.app(refl, &[n, claim]));
        x.thm("depth", &[], stmt, proof);
        if depth == 2 { accepted(&x, "T nested in a mutual type") } else { rejected(&x, "wrong depth") }
    }
}

/// mutual
///   structure A where (n : Nat) (rest : B)
///   inductive B | none | some : A → B
/// has the projections of any structure, but out of `Prop` only proofs may be projected.
#[test]
fn projections_from_a_mutual_structure() {
    for in_prop in [false, true] {
        let mut x = Ex::new();
        nat(&mut x);
        let (sort, n, a, b) = (if in_prop { x.sort(0) } else { x.type0() }, x.c("Nat"), x.c("A"), x.c("B"));
        let mk = x.pi(b, a);
        let (mk, some) = (x.pi(n, mk), x.pi(a, b));
        x.inductive(&[], 0, &[("A", sort, &[("A.mk", mk)]), ("B", sort, &[("B.none", b), ("B.some", some)])]);
        let v0 = x.bvar(0);
        for (i, field, allowed) in [(1, b, true), (0, n, !in_prop)] {
            let p = x.proj("A", i, v0);
            let (ty, val) = (x.pi(a, field), x.lam(a, p));
            x.def(&format!("A.field{i}"), &[], ty, val);
            if allowed { accepted(&x, "projection from a mutual structure") } else { rejected(&x, "number out of a proof") }
        }
    }
}

/// With `K α β := α`, a field of type `K Nat T` is a `Nat`: not recursive, and no violation.
/// `K T Nat → T` still is one.
#[test]
fn a_field_that_only_seems_to_mention_the_type() {
    for honest in [true, false] {
        let mut x = Ex::new();
        nat(&mut x);
        let (type0, n, k, t, v1) = (x.type0(), x.c("Nat"), x.c("K"), x.c("T"), x.bvar(1));
        let (ty, val) = (x.pi(type0, type0), x.lam(type0, v1));
        let (ty, val) = (x.pi(type0, ty), x.lam(type0, val));
        x.def("K", &[], ty, val);
        let field = if honest { x.app(k, &[n, t]) } else { let d = x.app(k, &[t, n]); x.pi(d, t) };
        let mk = x.pi(field, t);
        x.inductive(&[], 0, &[("T", type0, &[("T.mk", mk)])]);
        // T.rec has one minor premise without an induction hypothesis
        let (one, v0) = (x.lvl(1), x.bvar(0));
        let (rec, motive, minor) = (x.cnst("T.rec", &[one]), x.lam(t, n), x.lam(n, v0));
        let body = x.app(rec, &[motive, minor, v0]);
        let (ty, val) = (x.pi(t, n), x.lam(t, body));
        x.def("T.val", &[], ty, val);
        if honest { accepted(&x, "K Nat T") } else { rejected(&x, "K T Nat → T") }
    }
}

/// `inductive Tree (α : Type) | node : β → List (Tree α) → Tree α` (`β` is `α`, or `α → False` in
/// the unsound twin) is nested itself, and `inductive T | none | of : Tree T → T` is nested in it:
/// `Tree T` and `List (Tree T)` join the block of `T`.
#[test]
fn nesting_inside_a_nested_type() {
    for (positive, height) in [(true, 2), (true, 3), (false, 2)] {
        let mut x = Ex::new();
        logic(&mut x);
        nat(&mut x);
        eq(&mut x);
        list(&mut x);
        let (type0, tree, l, t, n) = (x.type0(), x.c("Tree"), x.cnst("List", &[0]), x.c("T"), x.c("Nat"));
        let (v0, v1, v2, ff) = (x.bvar(0), x.bvar(1), x.bvar(2), x.c("False"));
        let (tree1, tree2) = (x.app(tree, &[v1]), x.app(tree, &[v2]));
        let children = x.app(l, &[tree1]);
        let node = x.pi(children, tree2);
        let beta = if positive { v0 } else { x.pi(v0, ff) };
        let node = x.pi(beta, node);
        let node = x.pi(type0, node);
        let family = x.pi(type0, type0);
        x.inductive(&[], 1, &[("Tree", family, &[("Tree.node", node)])]);
        let tree_t = x.app(tree, &[t]);
        let of = x.pi(tree_t, t);
        x.inductive(&[], 0, &[("T", type0, &[("T.none", t), ("T.of", of)])]);
        if !positive {
            rejected(&x, "negative occurrence through a nested type");
            continue;
        }
        // height : T → Nat with `none ↦ 0`, `of t ↦ height t + 1`, `node x _ ↦ height x`
        let (one, succ, zero) = (x.lvl(1), x.c("Nat.succ"), x.c("Nat.zero"));
        let trees = x.app(l, &[tree_t]);
        let motives: Vec<usize> = [t, tree_t, trees].into_iter().map(|d| x.lam(d, n)).collect();
        let s = x.app(succ, &[v0]);
        let m_of = { let l = x.lam(n, s); x.lam(tree_t, l) };
        let m_node = { let l = x.lam(n, v1); let l = x.lam(n, l); let l = x.lam(trees, l); x.lam(t, l) };
        let m_cons = { let l = x.lam(n, zero); let l = x.lam(n, l); let l = x.lam(trees, l); x.lam(tree_t, l) };
        let (none, of, node, nil) = (x.c("T.none"), x.c("T.of"), x.c("Tree.node"), x.cnst("List.nil", &[0]));
        let empty = x.app(nil, &[tree_t]);
        let mut value = none;
        for _ in 0..2 {
            let inner = x.app(node, &[t, value, empty]);
            value = x.app(of, &[inner]);
        }
        let rec = x.cnst("T.rec", &[one]);
        let value = x.app(rec, &[motives[0], motives[1], motives[2], zero, m_of, m_node, zero, m_cons, value]);
        let claim = x.nat_lit(&height.to_string());
        let (e, refl) = (x.cnst("Eq", &[one]), x.cnst("Eq.refl", &[one]));
        let (stmt, proof) = (x.app(e, &[n, value, claim]), x.app(refl, &[n, claim]));
        x.thm("height", &[], stmt, proof);
        if height == 2 { accepted(&x, "T nested in a nested type") } else { rejected(&x, "wrong height") }
    }
}

/// mutual
///   structure A where (n : β)
///   structure B where (n : γ)
/// with Nat-valued fields unless the block is recursive.
fn two_structures(x: &mut Ex, a_field: &str, b_field: &str) {
    let (t, a, b) = (x.type0(), x.c("A"), x.c("B"));
    let (fa, fb) = (x.c(a_field), x.c(b_field));
    let (ma, mb) = (x.pi(fa, a), x.pi(fb, b));
    x.inductive(&[], 0, &[("A", t, &[("A.mk", ma)]), ("B", t, &[("B.mk", mb)])]);
}

/// `∀ a : A, a = A.mk a.0` holds by definition in a mutual block too, unless the block is recursive
/// anywhere, and then `B.rec` computes on a variable of type `B`.
#[test]
fn structure_eta_in_a_mutual_block() {
    for (fa, fb, holds) in [("Nat", "Nat", true), ("Nat", "A", false), ("B", "Nat", false)] {
        let mut x = Ex::new();
        nat(&mut x);
        eq(&mut x);
        two_structures(&mut x, fa, fb);
        let (one, a, mk, v0) = (x.lvl(1), x.c("A"), x.c("A.mk"), x.bvar(0));
        let (e, refl) = (x.cnst("Eq", &[one]), x.cnst("Eq.refl", &[one]));
        let field = x.proj("A", 0, v0);
        let rebuilt = x.app(mk, &[field]);
        let (stmt, proof) = (x.app(e, &[a, v0, rebuilt]), x.app(refl, &[a, v0]));
        let (ty, val) = (x.pi(a, stmt), x.lam(a, proof));
        x.thm("eta", &[], ty, val);
        if holds { accepted(&x, "eta for a structure in a mutual block") } else { rejected(&x, "eta in a recursive block") }
    }
    for honest in [true, false] {
        let mut x = Ex::new();
        nat(&mut x);
        eq(&mut x);
        two_structures(&mut x, "Nat", "Nat");
        // B.rec (A.mk n ↦ n) (B.mk n ↦ n + 1) b = b.0 + 1
        let (one, n, a, b, succ, v0) = (x.lvl(1), x.c("Nat"), x.c("A"), x.c("B"), x.c("Nat.succ"), x.bvar(0));
        let (motive_a, motive_b) = (x.lam(a, n), x.lam(b, n));
        let next = x.app(succ, &[v0]);
        let (minor_a, minor_b) = (x.lam(n, v0), x.lam(n, next));
        let rec = x.cnst("B.rec", &[one]);
        let value = x.app(rec, &[motive_a, motive_b, minor_a, minor_b, v0]);
        let field = x.proj("B", 0, v0);
        let claim = if honest { x.app(succ, &[field]) } else { field };
        let (e, refl) = (x.cnst("Eq", &[one]), x.cnst("Eq.refl", &[one]));
        let (stmt, proof) = (x.app(e, &[n, value, claim]), x.app(refl, &[n, value]));
        let (ty, val) = (x.pi(b, stmt), x.lam(b, proof));
        x.thm("rec_eta", &[], ty, val);
        if honest { accepted(&x, "B.rec on a variable") } else { rejected(&x, "B.rec on a variable, wrong value") }
    }
}

/// `inductive J : Nat → Sort _ | mk : Nat → J 0` can be projected at any index, but not out of `Prop`.
#[test]
fn projections_from_an_indexed_type() {
    for in_prop in [false, true] {
        let mut x = Ex::new();
        nat(&mut x);
        let (sort, n, j, zero, v0) = (if in_prop { x.sort(0) } else { x.type0() }, x.c("Nat"), x.c("J"), x.c("Nat.zero"), x.bvar(0));
        let (family, j0, jn) = (x.pi(n, sort), x.app(j, &[zero]), x.app(j, &[v0]));
        let mk = x.pi(n, j0);
        x.inductive(&[], 0, &[("J", family, &[("J.mk", mk)])]);
        let p = x.proj("J", 0, v0);
        let (ty, val) = (x.pi(jn, n), x.lam(jn, p));
        let (ty, val) = (x.pi(n, ty), x.lam(n, val));
        x.def("J.field", &[], ty, val);
        if in_prop { rejected(&x, "number out of a proof") } else { accepted(&x, "projection from an indexed type") }
    }
}

/// `inductive J (α : Type) : α → Type | mk : ∀ a, J α a` and then a type `X` with a constructor
/// `(x : X) → J X x → X`. The new type would be defined together with a family indexed by it; Lean
/// refuses that, and so does Rigor. `J Nat 0` is fine.
#[test]
fn a_nested_type_is_not_indexed_by_the_new_type() {
    for honest in [true, false] {
        let mut x = Ex::new();
        nat(&mut x);
        let (t, j, v0, v1) = (x.type0(), x.c("J"), x.bvar(0), x.bvar(1));
        let family = x.pi(v0, t);
        let family = x.pi(t, family);
        let result = x.app(j, &[v1, v0]);
        let mk = x.pi(v0, result);
        let mk = x.pi(t, mk);
        x.inductive(&[], 1, &[("J", family, &[("J.mk", mk)])]);
        let (new, n, zero) = (x.c("X"), x.c("Nat"), x.c("Nat.zero"));
        let second = if honest { x.app(j, &[n, zero]) } else { x.app(j, &[new, v0]) };
        let node = x.pi(second, new);
        let node = x.pi(new, node);
        x.inductive(&[], 0, &[("X", t, &[("X.leaf", new), ("X.node", node)])]);
        if honest { accepted(&x, "J Nat 0") } else { rejected(&x, "J X x") }
    }
}

/// `inductive Im (α : Type) (n : Nat) : Type | mk : α → Im α n`: `Im X n` is refused when `n` is a
/// field of the constructor, as in Lean, and accepted when it is closed.
#[test]
fn parameters_of_a_nested_type_are_fixed() {
    for honest in [true, false] {
        let mut x = Ex::new();
        nat(&mut x);
        let (t, n, im, v0, v1, v2) = (x.type0(), x.c("Nat"), x.c("Im"), x.bvar(0), x.bvar(1), x.bvar(2));
        let family = x.pi(n, t);
        let family = x.pi(t, family);
        let result = x.app(im, &[v2, v1]);
        let mk = x.pi(v1, result);
        let mk = x.pi(n, mk);
        let mk = x.pi(t, mk);
        x.inductive(&[], 2, &[("Im", family, &[("Im.mk", mk)])]);
        let (new, zero) = (x.c("X"), x.c("Nat.zero"));
        let field = x.app(im, &[new, if honest { zero } else { v0 }]);
        let node = x.pi(field, new);
        let node = x.pi(n, node);
        x.inductive(&[], 0, &[("X", t, &[("X.node", node)])]);
        if honest { accepted(&x, "Im X 0") } else { rejected(&x, "Im X n for a field n") }
    }
}

/// `inductive D (n : Nat) | leaf : D n | mk : K Nat (D m) → D n` with `K α β := α`. The field is a `Nat`
/// whatever `m` is, but a constructor may mention `D` only at its own parameter: `m` must be `n`.
#[test]
fn the_new_type_occurs_only_at_its_own_parameters() {
    for honest in [true, false] {
        let mut x = Ex::new();
        nat(&mut x);
        let (t, n, k, d, zero, v0, v1) = (x.type0(), x.c("Nat"), x.c("K"), x.c("D"), x.c("Nat.zero"), x.bvar(0), x.bvar(1));
        let (ty, val) = (x.pi(t, t), x.lam(t, v1));
        let (ty, val) = (x.pi(t, ty), x.lam(t, val));
        x.def("K", &[], ty, val);
        let (family, d0, d1) = (x.pi(n, t), x.app(d, &[v0]), x.app(d, &[v1]));
        let at = if honest { d0 } else { x.app(d, &[zero]) };
        let field = x.app(k, &[n, at]);
        let mk = x.pi(field, d1);
        let (leaf, mk) = (x.pi(n, d0), x.pi(n, mk));
        x.inductive(&[], 1, &[("D", family, &[("D.leaf", leaf), ("D.mk", mk)])]);
        if honest { accepted(&x, "K Nat (D n)") } else { rejected(&x, "K Nat (D 0)") }
    }
}
