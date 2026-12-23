//! A second set of hand-made attacks, written by someone else than the fixes they test.

mod common;
use common::*;

/// Rejected in every checking mode, and for the reason the attack is about.
#[track_caller]
fn rejected_for(x: &Ex, reason: &str, what: &str) {
    for v in verdicts(&x.text()) {
        let e = v.expect_err(what);
        assert!(e.contains(reason), "{what}: rejected for another reason: {e}");
    }
}

/// Ends `x` with `False`, given a type family instance `t`, two of its proofs and its recursor
/// (all arguments but the motive, the two branches and the major premise already applied).
fn tell_apart(x: &mut Ex, t: usize, a: usize, b: usize, rec: usize) {
    let (prop, tt, ff, v0) = (x.sort(0), x.c("True"), x.c("False"), x.bvar(0));
    let motive = x.lam(t, prop);
    let body = x.app(rec, &[motive, tt, ff, v0]);
    let (ty, val) = (x.pi(t, prop), x.lam(t, body));
    x.def("F", &[], ty, val);
    let f = x.c("F");
    let (fa, intro) = (x.app(f, &[a]), x.c("True.intro"));
    x.thm("h", &[], fa, intro);
    let (fb, h) = (x.app(f, &[b]), x.c("h"));
    x.thm("moved", &[], fb, h);
    let moved = x.c("moved");
    x.thm("bad", &[], ff, moved);
}

/// `Sort (imax 1 u)` is `Prop` for `u = 0`, and so is `Sort (max u v)` for `u = v = 0`.
#[test]
fn prop_in_disguise_has_no_large_elimination() {
    for which in ["imax", "max"] {
        let mut x = Ex::new();
        logic(&mut x);
        let u = x.param("u");
        let v = x.param("v");
        let one = x.lvl(1);
        let l = if which == "imax" { x.imax(one, u) } else { x.max(u, v) };
        let s = x.sort(l);
        let t = x.cnst("T", &[u, v]);
        x.inductive(&["u", "v"], 0, &[("T", s, &[("T.a", t), ("T.b", t)])]);
        let (t0, a, b) = (x.cnst("T", &[0, 0]), x.cnst("T.a", &[0, 0]), x.cnst("T.b", &[0, 0]));
        let rec = x.cnst("T.rec", &[one, 0, 0]);
        tell_apart(&mut x, t0, a, b, rec);
        rejected_for(&x, "LevelParamCountMismatch", which); // T.rec has no universe of its own
    }
}

/// `E : Nat → Prop | mk (n) : E (k n)` with a constant `k`: the field is not an index itself, so a
/// recursor into `Type` would read `n` out of a proof.
#[test]
fn a_field_inside_an_index_is_no_witness() {
    let mut x = Ex::new();
    logic(&mut x);
    nat(&mut x);
    is_pos(&mut x);
    let (n, prop, v0, zero) = (x.c("Nat"), x.sort(0), x.bvar(0), x.c("Nat.zero"));
    let (kt, kv) = (x.pi(n, n), x.lam(n, zero));
    x.def("k", &[], kt, kv);
    let (e, k) = (x.c("E"), x.c("k"));
    let et = x.pi(n, prop);
    let kn = x.app(k, &[v0]);
    let r = x.app(e, &[kn]);
    let mk = x.pi(n, r);
    x.inductive(&[], 0, &[("E", et, &[("E.mk", mk)])]);
    let one = x.lvl(1);
    let (rec, pos) = (x.cnst("E.rec", &[one]), x.c("IsPos"));
    // G : E 0 → Prop := E.rec (fun _ _ => Prop) (fun n => IsPos n)
    let e0 = x.app(e, &[v0]);
    let m = x.lam(e0, prop);
    let motive = x.lam(n, m);
    let ez = x.app(e, &[zero]);
    let body = x.app(rec, &[motive, pos, zero, v0]);
    let (gt, gv) = (x.pi(ez, prop), x.lam(ez, body));
    x.def("G", &[], gt, gv);
    let (g, emk, succ) = (x.c("G"), x.c("E.mk"), x.c("Nat.succ"));
    let n1 = x.app(succ, &[zero]);
    let (p0, p1) = (x.app(emk, &[zero]), x.app(emk, &[n1]));
    let (g1, g0, intro, ff) = (x.app(g, &[p1]), x.app(g, &[p0]), x.c("True.intro"), x.c("False"));
    x.thm("h", &[], g1, intro);
    let h = x.c("h");
    x.thm("moved", &[], g0, h);
    let moved = x.c("moved");
    x.thm("bad", &[], ff, moved);
    rejected_for(&x, "LevelParamCountMismatch", "witness through a constant index");
}

/// `E : Nat → Prop | a : E 0 | b : E 0`.
#[test]
fn two_proofs_with_one_index_are_not_told_apart() {
    let mut x = Ex::new();
    logic(&mut x);
    nat(&mut x);
    let (n, prop, e, zero) = (x.c("Nat"), x.sort(0), x.c("E"), x.c("Nat.zero"));
    let (et, ez) = (x.pi(n, prop), x.app(e, &[zero]));
    x.inductive(&[], 0, &[("E", et, &[("E.a", ez), ("E.b", ez)])]);
    let one = x.lvl(1);
    let (rec, a, b, tt, ff, v0) = (x.cnst("E.rec", &[one]), x.c("E.a"), x.c("E.b"), x.c("True"), x.c("False"), x.bvar(0));
    let e0 = x.app(e, &[v0]);
    let m = x.lam(e0, prop);
    let motive = x.lam(n, m);
    let body = x.app(rec, &[motive, tt, ff, zero, v0]);
    let (ft, fv) = (x.pi(ez, prop), x.lam(ez, body));
    x.def("F", &[], ft, fv);
    let f = x.c("F");
    let (fa, fb, intro) = (x.app(f, &[a]), x.app(f, &[b]), x.c("True.intro"));
    x.thm("h", &[], fa, intro);
    let h = x.c("h");
    x.thm("moved", &[], fb, h);
    let moved = x.c("moved");
    x.thm("bad", &[], ff, moved);
    rejected_for(&x, "LevelParamCountMismatch", "two constructors with one index");
}

/// A negative occurrence behind a definition, and inside a nested `List`.
#[test]
fn hidden_negative_occurrences_are_found() {
    let mut x = Ex::new();
    logic(&mut x);
    let (type0, ff, v0) = (x.type0(), x.c("False"), x.bvar(0));
    let neg = x.pi(v0, ff);
    let prop = x.sort(0);
    let (nt, nv) = (x.pi(type0, prop), x.lam(type0, neg)); // Bad → False is a proposition
    x.def("Neg", &[], nt, nv);
    let (bad, negc) = (x.c("Bad"), x.c("Neg"));
    let arg = x.app(negc, &[bad]);
    let mk = x.pi(arg, bad);
    let mut y = x.clone();
    x.inductive(&[], 0, &[("Bad", type0, &[("Bad.mk", mk)])]);
    rejected_for(&x, "Positiv", "negative occurrence behind a definition");

    list(&mut y);
    let l = y.cnst("List", &[0]);
    let f = y.pi(bad, bad);
    let lf = y.app(l, &[f]);
    let mk = y.pi(lf, bad);
    y.inductive(&[], 0, &[("Bad", type0, &[("Bad.mk", mk)])]);
    rejected_for(&y, "Positiv", "negative occurrence inside List");
}

/// `U : Type | mk : Type → U`, and `(α : Type) → α` as a `Type`.
#[test]
fn universes_do_not_contain_themselves() {
    let mut x = Ex::new();
    let (type0, u) = (x.type0(), x.c("U"));
    let mk = x.pi(type0, u);
    x.inductive(&[], 0, &[("U", type0, &[("U.mk", mk)])]);
    rejected_for(&x, "UniverseTooSmall", "Type inside a type of Type");

    let mut y = Ex::new();
    let (type0, v0) = (y.type0(), y.bvar(0));
    let all = y.pi(type0, v0);
    y.def("All", &[], type0, all);
    rejected(&y, "a product over Type in Type");
}

/// The empty type is inhabited by nothing: neither by itself, nor by a later theorem.
#[test]
fn no_circular_proofs() {
    let mut x = Ex::new();
    logic(&mut x);
    let (ff, bad) = (x.c("False"), x.c("bad"));
    let mut y = x.clone();
    x.thm("bad", &[], ff, bad);
    rejected(&x, "a theorem proved by itself");
    let later = y.c("later");
    y.thm("bad", &[], ff, later);
    y.thm("later", &[], ff, bad);
    rejected(&y, "two theorems proved by each other");
}
