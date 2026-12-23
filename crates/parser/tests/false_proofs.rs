//! Hand-made NDJSON exports that prove `False` or break one of Lean's rules. Rigor must reject
//! every one of them, one declaration at a time and in parallel, and the honest twins must pass.

mod common;
use common::*;

/// `inductive T.{u} : Sort u | a | b` may live in `Prop`, so its recursor must not eliminate into
/// `Type`: otherwise `T.a` and `T.b` are equal by proof irrelevance and different by `T.rec`.
#[test]
fn sort_polymorphic_inductive_has_no_large_elimination() {
    let mut x = Ex::new();
    logic(&mut x);
    let u = x.param("u");
    let su = x.sort(u);
    let t_u = x.cnst("T", &[u]);
    x.inductive(&["u"], 0, &[("T", su, &[("T.a", t_u), ("T.b", t_u)])]);
    let (t0, a, b) = (x.cnst("T", &[0]), x.cnst("T.a", &[0]), x.cnst("T.b", &[0]));
    let prop = x.sort(0);
    let motive = x.lam(t0, prop);
    let one = x.lvl(1);
    let rec = x.cnst("T.rec", &[one, 0]);
    let (tt, ff, v0) = (x.c("True"), x.c("False"), x.bvar(0));
    let body = x.app(rec, &[motive, tt, ff, v0]);
    let f_val = x.lam(t0, body);
    let f_ty = x.pi(t0, prop);
    x.def("F", &[], f_ty, f_val);
    let f = x.c("F");
    let (fa, fb) = (x.app(f, &[a]), x.app(f, &[b]));
    let intro = x.c("True.intro");
    x.thm("h", &[], fa, intro);
    let h = x.c("h");
    x.thm("fb", &[], fb, h);
    let fb_c = x.c("fb");
    x.thm("bad", &[], ff, fb_c);
    rejected(&x, "large elimination from Sort u");
}

/// The arithmetic shortcuts may only be used for functions that really compute them.
#[test]
fn redefined_nat_operations_do_not_compute_like_leans() {
    // (operation, arguments for which the real result is not 0)
    let ops: [(&str, &[u32]); 14] = [
        ("add", &[1, 1]), ("sub", &[3, 1]), ("mul", &[1, 1]), ("pow", &[1, 1]), ("div", &[1, 1]),
        ("mod", &[1, 2]), ("gcd", &[1, 1]), ("land", &[1, 1]), ("lor", &[1, 1]), ("xor", &[1, 2]),
        ("shiftLeft", &[1, 1]), ("shiftRight", &[4, 1]), ("log2", &[4]), ("pred", &[4]),
    ];
    for (op, args) in ops {
        if op == "pred" { continue; } // not accelerated by Lean
        let mut x = Ex::new();
        logic(&mut x);
        nat(&mut x);
        is_pos(&mut x);
        let nat_c = x.c("Nat");
        let zero = x.c("Nat.zero");
        let (mut ty, mut val) = (nat_c, zero);
        for _ in args { ty = x.pi(nat_c, ty); val = x.lam(nat_c, val); }
        x.def(&format!("Nat.{op}"), &[], ty, val);
        let ff = x.c("False");
        let opc = x.c(&format!("Nat.{op}"));
        let isp = x.c("IsPos");
        // lem : ∀ a b, IsPos (op a b) → False := fun a b h => h
        let vars: Vec<usize> = (0..args.len()).rev().map(|i| x.bvar(i)).collect();
        let call = x.app(opc, &vars);
        let hyp = x.app(isp, &[call]);
        let v0 = x.bvar(0);
        let (mut lty, mut lval) = (x.pi(hyp, ff), x.lam(hyp, v0));
        for _ in args { lty = x.pi(nat_c, lty); lval = x.lam(nat_c, lval); }
        x.thm("lem", &[], lty, lval);
        let lem = x.c("lem");
        let mut full: Vec<usize> = args.iter().map(|n| x.nat_lit(&n.to_string())).collect();
        full.push(x.c("True.intro"));
        let bad = x.app(lem, &full);
        x.thm("bad", &[], ff, bad);
        rejected(&x, &format!("fake Nat.{op}"));
    }
}

/// `Nat.beq := fun _ _ => false` while the shortcut says `Nat.beq 1 1 = true` (and `ble`).
#[test]
fn redefined_nat_comparisons_do_not_compute_like_leans() {
    for op in ["beq", "ble"] {
        let mut x = Ex::new();
        logic(&mut x);
        nat(&mut x);
        boolean(&mut x);
        let (nat_c, bool_c, fls) = (x.c("Nat"), x.c("Bool"), x.c("Bool.false"));
        let t = x.pi(nat_c, bool_c);
        let ty = x.pi(nat_c, t);
        let v = x.lam(nat_c, fls);
        let val = x.lam(nat_c, v);
        x.def(&format!("Nat.{op}"), &[], ty, val);
        let (ff, opc, ist, v0, v1) = (x.c("False"), x.c(&format!("Nat.{op}")), x.c("IsTrue"), x.bvar(0), x.bvar(1));
        let call = x.app(opc, &[v1, v0]);
        let hyp = x.app(ist, &[call]);
        let (a, b) = (x.pi(hyp, ff), x.lam(hyp, v0));
        let (a, b) = (x.pi(nat_c, a), x.lam(nat_c, b));
        let (lty, lval) = (x.pi(nat_c, a), x.lam(nat_c, b));
        x.thm("lem", &[], lty, lval);
        let (lem, one, intro) = (x.c("lem"), x.nat_lit("1"), x.c("True.intro"));
        let bad = x.app(lem, &[one, one, intro]);
        x.thm("bad", &[], ff, bad);
        rejected(&x, &format!("fake Nat.{op}"));
    }
}

/// A literal is a term of `Nat` or `String` only if these are Lean's types.
#[test]
fn literals_need_leans_nat_and_string() {
    for (ty_name, is_nat) in [("Nat", true), ("String", false)] {
        // inductive Nat : Type   (no constructors), so `0 : Nat` proves False
        let mut x = Ex::new();
        logic(&mut x);
        let type0 = x.type0();
        x.inductive(&[], 0, &[(ty_name, type0, &[])]);
        let (c, ff) = (x.c(ty_name), x.c("False"));
        let motive = x.lam(c, ff);
        let rec = x.cnst(&format!("{ty_name}.rec"), &[0]);
        let lit = if is_nat { x.nat_lit("0") } else { x.str_lit("a") };
        let bad = x.app(rec, &[motive, lit]);
        x.thm("bad", &[], ff, bad);
        rejected(&x, &format!("empty {ty_name}"));

        // the same with an axiom for the type
        let mut x = Ex::new();
        let type0 = x.type0();
        x.axiom(ty_name, &[], type0);
        let c = x.c(ty_name);
        let lit = if is_nat { x.nat_lit("0") } else { x.str_lit("a") };
        x.def("inhabitant", &[], c, lit);
        rejected(&x, &format!("axiom {ty_name}"));
    }
}

/// `String.ofList` whose result is a `String` only for some lists, or not at all.
#[test]
fn string_literals_need_a_well_typed_expansion() {
    let mut good = Ex::new();
    nat(&mut good);
    strings(&mut good, true);
    let (s, l) = (good.c("String"), good.str_lit("ab"));
    good.def("greeting", &[], s, l);
    accepted(&good, "honest string literal");

    let mut bad = Ex::new();
    nat(&mut bad);
    strings(&mut bad, false);
    let (s, l) = (bad.c("String"), bad.str_lit("ab"));
    bad.def("greeting", &[], s, l);
    rejected(&bad, "String.ofList returns Nat");
}

/// The kernel names the auxiliary types of nested inductives `T._nested_1`, ...; a user type of
/// that name must not be confused with them. Here it is inhabited and the auxiliary type
/// (`J T`, where `J` needs a proof of `False`) is empty.
#[test]
fn user_type_named_like_a_nested_auxiliary_type() {
    let mut x = Ex::new();
    logic(&mut x);
    let type0 = x.type0();
    let ff = x.c("False");
    // inductive J (α : Type) | mk : α → False → J α
    let j_ty = x.pi(type0, type0);
    let j = x.c("J");
    let (v0, v1, v2) = (x.bvar(0), x.bvar(1), x.bvar(2));
    let ret = x.app(j, &[v2]);
    let t = x.pi(ff, ret);
    let t = x.pi(v0, t);
    let mk_ty = x.pi(type0, t);
    x.inductive(&[], 1, &[("J", j_ty, &[("J.mk", mk_ty)])]);
    let aux = x.c("T._nested_1");
    x.inductive(&[], 0, &[("T._nested_1", type0, &[("T._nested_1.star", aux)])]);
    // inductive T | leaf : T._nested_1 → T | node : J T → T
    let t = x.c("T");
    let jt = x.app(j, &[t]);
    let (leaf, node) = (x.pi(aux, t), x.pi(jt, t));
    x.inductive(&[], 0, &[("T", type0, &[("T.leaf", leaf), ("T.node", node)])]);
    // ofJ : J T → False
    let rec_j = x.cnst("J.rec", &[0]);
    let mj = x.lam(jt, ff);
    let min = x.lam(ff, v0);
    let min = x.lam(t, min);
    let b = x.app(rec_j, &[t, mj, min, v0]);
    let (ty, val) = (x.pi(jt, ff), x.lam(jt, b));
    x.thm("ofJ", &[], ty, val);
    let _ = v1;
    // With the confused recursor, `leaf`'s field had type `J T`.
    let of_j = x.c("ofJ");
    let rec_t = x.cnst("T.rec", &[0]);
    let m1 = x.lam(t, ff);
    let tt = x.c("True");
    let m2 = x.lam(jt, tt);
    let intro = x.c("True.intro");
    let app_v1 = x.app(of_j, &[v1]);
    let step = x.lam(tt, app_v1);
    let step = x.lam(jt, step);
    let min3 = { let l = x.lam(ff, intro); let l = x.lam(ff, l); x.lam(t, l) };
    let star = x.c("T._nested_1.star");
    let leaf_c = x.c("T.leaf");
    let major = x.app(leaf_c, &[star]);
    let bad = x.app(rec_t, &[m1, m2, step, step, min3, major]);
    x.thm("bad", &[], ff, bad);
    rejected(&x, "user type T._nested_1");

    // and an undeclared `T._nested_1` is an unknown constant
    let mut y = Ex::new();
    logic(&mut y);
    list(&mut y);
    let type0 = y.type0();
    let (t, aux, l) = (y.c("T"), y.c("T._nested_1"), y.cnst("List", &[0]));
    let lt = y.app(l, &[t]);
    let c = y.pi(aux, t);
    let c = y.pi(lt, c);
    y.inductive(&[], 0, &[("T", type0, &[("T.mk", c)])]);
    rejected(&y, "undeclared T._nested_1");
}

#[test]
fn mutual_types_must_share_one_universe() {
    let mut x = Ex::new();
    let (type0, prop) = (x.type0(), x.sort(0));
    let (a, b) = (x.c("A"), x.c("B"));
    let (ca, cb) = (x.pi(b, a), x.pi(a, b));
    x.inductive(&[], 0, &[("A", prop, &[("A.mk", ca)]), ("B", type0, &[("B.mk", cb)])]);
    rejected(&x, "A : Prop with B : Type");
}

/// Lean's kernel: "invalid return type" for `inductive T : Type → Type | mk : T (T N)`.
#[test]
fn result_indices_must_not_mention_the_type() {
    let mut x = Ex::new();
    logic(&mut x);
    let (type0, t) = (x.type0(), x.c("T"));
    let ty = x.pi(type0, type0);
    let n = x.c("N");
    x.inductive(&[], 0, &[("N", type0, &[("N.z", n)])]);
    let inner = x.app(t, &[n]);
    let r = x.app(t, &[inner]);
    x.inductive(&[], 0, &[("T", ty, &[("T.mk", r)])]);
    rejected(&x, "T (T N)");
}

/// `Quot` needs the real `Eq`, and must not replace something already declared.
#[test]
fn quotients_need_the_real_eq_and_free_names() {
    let mut good = Ex::new();
    eq(&mut good);
    good.quot();
    accepted(&good, "quotients");

    let mut x = Ex::new();
    let u = x.param("u");
    let (su, prop, v0, v1, v2) = (x.sort(u), x.sort(0), x.bvar(0), x.bvar(1), x.bvar(2));
    let t = x.pi(v1, prop);
    let t = x.pi(v0, t);
    let eq_ty = x.pi(su, t);
    let e = x.cnst("Eq", &[u]);
    let r = x.app(e, &[v2, v1, v0]);
    let r = x.pi(v1, r);
    let r = x.pi(v0, r);
    let refl = x.pi(su, r); // Eq.refl : ∀ α a b, Eq a b
    x.inductive(&["u"], 3, &[("Eq", eq_ty, &[("Eq.refl", refl)])]);
    x.quot();
    rejected(&x, "Eq that relates everything");

    let mut x = Ex::new();
    x.quot();
    rejected(&x, "quotients without Eq");

    for taken in ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"] {
        let mut x = Ex::new();
        logic(&mut x);
        eq(&mut x);
        let (prop, tt) = (x.sort(0), x.c("True"));
        x.def(taken, &["u"], prop, tt);
        x.quot();
        rejected(&x, &format!("{taken} already declared"));
    }
}

/// The export describes recursors too. Rigor generates its own, and an export that claims others
/// is rejected instead of being reported as verified.
#[test]
fn claimed_recursors_must_match_the_generated_ones() {
    let build = |f: &dyn Fn(&mut Ex) -> String| {
        let mut x = Ex::new();
        let prop = x.sort(0);
        let rec = f(&mut x);
        let n = x.name("False");
        x.raw(format!("{{\"inductive\":{{\"ctors\":[],\"recs\":[{rec}],\"types\":[{{\"all\":[{n}],\"ctors\":[],\"isRec\":false,\"isReflexive\":false,\"isUnsafe\":false,\"levelParams\":[],\"name\":{n},\"numIndices\":0,\"numNested\":0,\"numParams\":0,\"type\":{prop}}}]}}}}"));
        x
    };
    let rec = |x: &mut Ex, name: &str, k: bool, wrong_ty: bool| {
        let u = x.param("w");
        let (su, ff, v0, v1) = (x.sort(u), x.c("False"), x.bvar(0), x.bvar(1));
        let mot = x.pi(ff, su);
        let body = if wrong_ty { let i = x.app(v0, &[v0]); let _ = i; v0 } else { x.app(v1, &[v0]) };
        let t = x.pi(ff, body);
        let ty = x.pi(mot, t);
        let (n, w, all) = (x.name(name), x.name("w"), x.name("False"));
        format!("{{\"all\":[{all}],\"isUnsafe\":false,\"k\":{k},\"levelParams\":[{w}],\"name\":{n},\"numIndices\":0,\"numMinors\":0,\"numMotives\":1,\"numParams\":0,\"rules\":[],\"type\":{ty}}}")
    };
    accepted(&build(&|x| rec(x, "False.rec", false, false)), "honest False.rec");
    rejected(&build(&|x| rec(x, "False.oops", false, false)), "invented recursor");
    rejected(&build(&|x| rec(x, "False.rec", true, false)), "K claimed for False.rec");
    rejected(&build(&|x| rec(x, "False.rec", false, true)), "wrong recursor type");
}

/// Lines that say two things, or hide a field, must not be skipped silently.
#[test]
fn ambiguous_or_unsafe_lines_are_rejected() {
    let base = || { let mut x = Ex::new(); logic(&mut x); x };
    let thm = |x: &mut Ex, extra: &str| {
        let (n, ff, intro) = (x.name("bad"), x.c("False"), x.c("True.intro"));
        format!("{extra}\"thm\":{{\"all\":[{n}],\"levelParams\":[],\"name\":{n},\"type\":{ff},\"value\":{intro}}}}}")
    };
    for extra in ["{\"meta\":{},", "{\"in\":999,\"str\":{\"pre\":0,\"str\":\"q\"},", "{\"il\":999,\"succ\":0,", "{\"ie\":999,\"bvar\":0,"] {
        let mut x = base();
        let l = thm(&mut x, extra);
        x.raw(l);
        rejected(&x, "false theorem hidden behind another key");
    }
    for safety in ["\"unsafe\"", "\"partial\"", "\"Unsafe\"", "7", "\"safe\",\"safety\":\"unsafe\""] {
        let mut x = base();
        let (n, prop, tt) = (x.name("d"), x.sort(0), x.c("True"));
        x.raw(format!("{{\"def\":{{\"all\":[{n}],\"hints\":\"abbrev\",\"levelParams\":[],\"name\":{n},\"safety\":{safety},\"type\":{prop},\"value\":{tt}}}}}"));
        rejected(&x, &format!("safety {safety}"));
    }
    for flag in ["true", "1", "\"yes\""] {
        let mut x = base();
        let (n, prop) = (x.name("ax"), x.sort(0));
        x.raw(format!("{{\"axiom\":{{\"isUnsafe\":{flag},\"levelParams\":[],\"name\":{n},\"type\":{prop}}}}}"));
        rejected(&x, &format!("isUnsafe {flag}"));
    }
}

/// Rules the kernel already enforced; kept here so that both checking modes stay covered.
#[test]
fn ordinary_false_proofs() {
    // self reference, forward reference
    let mut x = Ex::new();
    logic(&mut x);
    let (ff, me) = (x.c("False"), x.c("bad"));
    x.thm("bad", &[], ff, me);
    rejected(&x, "theorem that uses itself");
    let mut x = Ex::new();
    logic(&mut x);
    let (ff, a, b) = (x.c("False"), x.c("a"), x.c("b"));
    x.thm("a", &[], ff, b);
    x.thm("b", &[], ff, a);
    rejected(&x, "two theorems that use each other");
    // duplicate name
    let mut x = Ex::new();
    logic(&mut x);
    let (tt, i) = (x.c("True"), x.c("True.intro"));
    x.thm("t", &[], tt, i);
    x.thm("t", &[], tt, i);
    rejected(&x, "duplicate theorem");
    let mut x = Ex::new();
    logic(&mut x);
    let (tt, i) = (x.c("True"), x.c("True.intro"));
    x.thm("False.rec", &[], tt, i);
    rejected(&x, "theorem named like a recursor");
    // loose bound variable
    let mut x = Ex::new();
    logic(&mut x);
    let (ff, v) = (x.c("False"), x.bvar(0));
    x.thm("bad", &[], ff, v);
    rejected(&x, "loose bound variable");
    let mut x = Ex::new();
    logic(&mut x);
    let (ff, v) = (x.c("False"), x.bvar(4294967295));
    x.thm("bad", &[], ff, v);
    rejected(&x, "largest bound variable");
    // universe parameters: missing, duplicated, wrong count; unused is fine
    let mut x = Ex::new();
    let u = x.param("u");
    let s = x.sort(u);
    x.axiom("ax", &[], s);
    rejected(&x, "undeclared universe parameter");
    let mut x = Ex::new();
    let u = x.param("u");
    let s = x.sort(u);
    x.axiom("ax", &["u", "u"], s);
    rejected(&x, "duplicate universe parameter");
    let mut x = Ex::new();
    let p = x.sort(0);
    x.axiom("ax", &["u"], p);
    accepted(&x, "unused universe parameter");
    let bad = x.cnst("ax", &[]);
    x.axiom("ax2", &[], bad);
    rejected(&x, "too few universe arguments");
    // imax u v is not max u v
    let mut x = Ex::new();
    let (u, v) = (x.param("u"), x.param("v"));
    let (su, sv, v0, v1) = (x.sort(u), x.sort(v), x.bvar(0), x.bvar(1));
    let _ = v0;
    let max = x.max(u, v);
    let smax = x.sort(max);
    let arrow = x.pi(v1, v1);
    let val = x.lam(sv, arrow);
    let val = x.lam(su, val);
    let ty = x.pi(sv, smax);
    let ty = x.pi(su, ty);
    x.def("Arrow", &["u", "v"], ty, val);
    rejected(&x, "Sort (imax u v) is not Sort (max u v)");
    // opaque values are not unfolded, a proof is not a value of another type
    let mut x = Ex::new();
    logic(&mut x);
    let (prop, tt, i, op) = (x.sort(0), x.c("True"), x.c("True.intro"), x.c("op"));
    x.opaque("op", &[], prop, tt);
    x.thm("bad", &[], op, i);
    rejected(&x, "opaque unfolded");
    // a theorem must state a proposition
    let mut x = Ex::new();
    logic(&mut x);
    let (prop, tt) = (x.sort(0), x.c("True"));
    x.thm("bad", &[], prop, tt);
    rejected(&x, "theorem in Type");
}

/// `structure Ex : Prop := (w : Bool)`: the witness must not come out, whatever the route.
#[test]
fn no_witness_out_of_prop() {
    let start = || {
        let mut x = Ex::new();
        logic(&mut x);
        boolean(&mut x);
        let (prop, b, e) = (x.sort(0), x.c("Bool"), x.c("Ex"));
        let mk = x.pi(b, e);
        x.inductive(&[], 0, &[("Ex", prop, &[("Ex.mk", mk)])]);
        x
    };
    let mut x = start();
    let (b, e, v0) = (x.c("Bool"), x.c("Ex"), x.bvar(0));
    let p = x.proj("Ex", 0, v0);
    let (ty, val) = (x.pi(e, b), x.lam(e, p));
    x.def("w", &[], ty, val);
    rejected(&x, "projection of a Bool out of Prop");
    let mut x = start();
    let (b, e, v0) = (x.c("Bool"), x.c("Ex"), x.bvar(0));
    let one = x.lvl(1);
    let rec = x.cnst("Ex.rec", &[one]);
    let (m, min) = (x.lam(e, b), x.lam(b, v0));
    let r = x.app(rec, &[m, min, v0]);
    let (ty, val) = (x.pi(e, b), x.lam(e, r));
    x.def("w", &[], ty, val);
    rejected(&x, "large elimination of Ex");
    // out-of-range and wrong-structure projections
    for (s, i) in [("Ex", 1), ("Ex", u32::MAX), ("Bool", 0), ("nothing", 0), ("True", 0)] {
        let mut x = start();
        let (b, e, v0) = (x.c("Bool"), x.c("Ex"), x.bvar(0));
        let p = x.proj(s, i, v0);
        let (ty, val) = (x.pi(e, b), x.lam(e, p));
        x.def("w", &[], ty, val);
        rejected(&x, "malformed projection");
    }
}

/// Terms of `Tag 0` and `Tag 1` have different types even if all their fields agree.
#[test]
fn structure_eta_needs_equal_types() {
    let mut x = Ex::new();
    logic(&mut x);
    boolean(&mut x);
    let type0 = x.type0();
    let b = x.c("Bool");
    // structure Tag (b : Bool) where v : Bool
    let ty = x.pi(b, type0);
    let (tag, v0, v1) = (x.c("Tag"), x.bvar(0), x.bvar(1));
    let r = x.app(tag, &[v1]);
    let r = x.pi(b, r);
    let mk = x.pi(b, r);
    x.inductive(&[], 1, &[("Tag", ty, &[("Tag.mk", mk)])]);
    let (t, f, mk_c) = (x.c("Bool.true"), x.c("Bool.false"), x.c("Tag.mk"));
    let tag_t = x.app(tag, &[t]);
    let tag_f = x.app(tag, &[f]);
    // fun x : Tag true => (Tag.mk false x.v : Tag true)
    let p = x.proj("Tag", 0, v0);
    let val = x.app(mk_c, &[f, p]);
    let (ty, val) = (x.pi(tag_t, tag_t), x.lam(tag_t, val));
    let _ = tag_f;
    x.def("cast", &[], ty, val);
    rejected(&x, "Tag false used as Tag true");
}
