//! Hostile input ends with an error: no panic, no stack overflow, no endless loop, no "ok".

mod common;
use common::*;
use rigor_kernel::Environment;
use rigor_parser::{parse_and_check, ParseError};

/// Verdicts with a small step budget, so that the loops end quickly.
fn limited(x: &Ex) -> [String; 2] {
    let text = x.text();
    let run = move |deferred: bool| {
        let mut env = Environment::new();
        env.arena.limits.max_steps = 200_000;
        env.set_deferred_checking(deferred);
        parse_and_check(text.as_bytes(), &mut env)
            .and_then(|_| env.check_deferred(2).map_err(|(_, err)| ParseError::Kernel { line: 0, err }))
            .map_or_else(|e| e.to_string(), |_| "ok".into())
    };
    std::thread::Builder::new().stack_size(1 << 30).spawn(move || [run(false), run(true)]).unwrap().join().expect("no panic")
}

#[track_caller]
fn gives_up(x: &Ex) {
    for v in limited(x) { assert!(v.contains("ResourceLimit") || v.contains("limit exceeded"), "{v}"); }
}

#[test]
fn deep_terms_and_levels() {
    for kind in 0..4 {
        let mut x = Ex::new();
        logic(&mut x);
        let mut e = x.c("True");
        for _ in 0..100_000 {
            e = match kind { 0 => x.app(e, &[e]), 1 => x.pi(e, e), 2 => x.lam(e, e), _ => x.proj("True", 0, e) };
        }
        x.axiom("deep", &[], e);
        gives_up(&x);
    }
    let mut x = Ex::new();
    let deep = x.lvl(100_000);
    let s = x.sort(deep);
    x.axiom("deep", &[], s);
    gives_up(&x);
}

/// 200 records that describe a level with 2^100 nodes.
#[test]
fn exponential_levels() {
    let mut x = Ex::new();
    let p = x.param("p");
    let mut l = p;
    for _ in 0..100 { let s = x.succ(l); l = x.imax(s, l); }
    let s = x.sort(l);
    x.axiom("ax", &["p"], s);
    gives_up(&x);
}

/// Comparing `imax` levels splits on each parameter: 2^40 cases here.
#[test]
fn exponential_level_comparison() {
    let mut x = Ex::new();
    let names: Vec<String> = (0..40).map(|i| format!("p{i}")).collect();
    let refs: Vec<&str> = names.iter().map(String::as_str).collect();
    let ps: Vec<usize> = refs.iter().map(|n| x.param(n)).collect();
    let one = x.lvl(1);
    let chain = |x: &mut Ex, flip: bool| {
        let mut l = one;
        for w in ps.windows(2) { let (a, b) = if flip { (w[1], w[0]) } else { (w[0], w[1]) }; let i = x.imax(a, b); l = x.max(l, i); }
        l
    };
    let (a, b) = (chain(&mut x, false), chain(&mut x, true));
    let sum = x.max(a, b);
    let (sa, sb) = (x.succ(sum), x.succ(a));
    let (u, v) = (x.sort(sum), x.sort(a));
    let _ = (sb, v);
    let ty = x.sort(sa);
    x.def("d", &refs, ty, u);
    // the definition itself is fine; comparing `max a b` with `max b a` built differently is work
    for v in limited(&x) { assert!(v == "ok" || v.contains("ResourceLimit"), "{v}"); }
    let ty = { let s = x.succ(b); x.sort(s) };
    x.def("e", &refs, ty, v);
    for v in limited(&x) { assert_ne!(v, "ok"); }
}

/// `omega := (fun x : N => x x) (fun x : N => x x)` is ill-typed. In parallel mode it is admitted
/// first and an inductive type that mentions it is reduced before the error is known.
#[test]
fn diverging_definition_used_by_an_inductive_type() {
    let mut x = Ex::new();
    logic(&mut x);
    let (prop, v0) = (x.sort(0), x.bvar(0));
    let (type0, xx) = (x.type0(), x.app(v0, &[v0]));
    let half = x.lam(prop, xx);
    let omega = x.app(half, &[half]);
    x.def("omega", &[], type0, omega);
    let o = x.c("omega");
    x.inductive(&[], 0, &[("T", o, &[])]);
    for v in limited(&x) { assert_ne!(v, "ok"); }
    // the same in a constructor
    let mut y = x.clone();
    let t = y.c("U");
    let c = y.pi(o, t);
    y.inductive(&[], 0, &[("U", prop, &[("U.mk", c)])]);
    for v in limited(&y) { assert_ne!(v, "ok"); }
}

/// `f 0 = 1`, `f (n+1) = f n + f n`: a proof about `f 60` needs 2^60 steps without sharing.
#[test]
fn long_computations_end_with_an_error() {
    let mut x = Ex::new();
    logic(&mut x);
    nat(&mut x);
    is_pos(&mut x);
    let (n, v0, v1, one) = (x.c("Nat"), x.bvar(0), x.bvar(1), x.lvl(1));
    let rec = x.cnst("Nat.rec", &[one]);
    // plus a b := Nat.rec a (fun _ ih => succ ih) b; not called Nat.add, so never a shortcut
    let (m, s) = (x.lam(n, n), x.c("Nat.succ"));
    let si = x.app(s, &[v0]);
    let step = x.lam(n, si);
    let step = x.lam(n, step);
    let body = x.app(rec, &[m, v1, step, v0]);
    let val = x.lam(n, body);
    let val = x.lam(n, val);
    let nn = x.pi(n, n);
    let nnn = x.pi(n, nn);
    x.def("plus", &[], nnn, val);
    let plus = x.c("plus");
    let dbl = x.app(plus, &[v0, v0]);
    let step = x.lam(n, dbl);
    let step = x.lam(n, step);
    let l1 = x.nat_lit("1");
    let b = x.app(rec, &[m, l1, step, v0]);
    let val = x.lam(n, b);
    x.def("f", &[], nn, val);
    let (f, sixty, isp, zero) = (x.c("f"), x.nat_lit("60"), x.c("IsPos"), x.nat_lit("0"));
    // compare f 60 with 0 on closed terms: rec on `f 60` walks down 2^60 successors
    let f60 = x.app(f, &[sixty]);
    let down = { let id2 = { let l = x.lam(n, v0); x.lam(n, l) }; x.app(rec, &[m, zero, id2, f60]) };
    let ty = x.app(isp, &[down]);
    let i = x.c("True.intro");
    x.thm("slow", &[], ty, i);
    gives_up(&x);
}

/// Every single-byte cut and many random edits of a real export: always a verdict, and the same
/// one from sequential and parallel checking.
#[test]
fn truncated_and_mutated_exports() {
    let mut x = Ex::new();
    logic(&mut x);
    nat(&mut x);
    is_pos(&mut x);
    eq(&mut x);
    x.quot();
    boolean(&mut x);
    strings(&mut x, true);
    let text = x.text();
    std::thread::Builder::new().stack_size(1 << 30).spawn(move || {
        let run = |t: &str, deferred: bool| {
            let mut env = Environment::new();
            env.arena.limits.max_steps = 1_000_000;
            env.set_deferred_checking(deferred);
            parse_and_check(t.as_bytes(), &mut env).is_ok() && env.check_deferred(1).is_ok()
        };
        for i in 0..text.len() {
            // a cut inside a line is an error; one at the end of a line leaves a shorter export
            let at_line_end = i == 0 || text.as_bytes()[i - 1] == b'\n' || text.as_bytes()[i] == b'\n';
            assert_eq!(run(&text[..i], false), at_line_end, "cut at {i}");
        }
        let mut s = 0x9E37_79B9_7F4A_7C15u64;
        let mut rnd = move |n: usize| { s ^= s << 13; s ^= s >> 7; s ^= s << 17; (s % n as u64) as usize };
        let digits: Vec<usize> = (0..text.len()).filter(|&i| text.as_bytes()[i].is_ascii_digit()).collect();
        for round in 0..3000 {
            let mut t = text.clone().into_bytes();
            for _ in 0..1 + rnd(2) { t[digits[rnd(digits.len())]] = b'0' + rnd(10) as u8; }
            let t = String::from_utf8(t).unwrap();
            assert_eq!(run(&t, false), run(&t, true), "round {round}: modes disagree on\n{t}");
        }
    }).unwrap().join().expect("no panic");
}

/// The terms one declaration may create are limited, so that it cannot fill the memory; the limit
/// counts from the start of each declaration and says "not checked", never "ok".
#[test]
fn term_limit_counts_per_declaration() {
    let mut x = Ex::new();
    logic(&mut x);
    nat(&mut x);
    // (fun y => y) (.. (True.intro)) : fresh terms for every theorem
    for k in 0..40 {
        let (t, i, n, v0) = (x.c("True"), x.c("True.intro"), x.c("Nat"), x.bvar(0));
        let mut e = x.lam(t, v0);
        for j in 0..20 {
            let lit = x.nat_lit(&format!("{}", 1000 * k + j));
            let f = x.lam(n, e);
            e = x.app(f, &[lit]);
        }
        let proof = x.app(e, &[i]);
        x.thm(&format!("t{k}"), &[], t, proof);
    }
    let text = x.text();
    let run = |max_terms: u32, deferred: bool| {
        let mut env = Environment::new();
        env.arena.limits.max_terms = max_terms;
        env.set_deferred_checking(deferred);
        parse_and_check(text.as_bytes(), &mut env)
            .and_then(|_| env.check_deferred(2).map_err(|(_, err)| ParseError::Kernel { line: 0, err }))
            .map_or_else(|e| e.to_string(), |_| "ok".into())
    };
    for deferred in [false, true] {
        assert_eq!(run(400, deferred), "ok", "the whole file makes far more terms than one theorem");
        assert!(run(3, deferred).contains("too many terms"));
    }
}

/// An inductive block that is refused leaves nothing behind, neither its own types nor the auxiliary
/// ones of a nested occurrence, so the name can still be declared properly.
#[test]
fn a_refused_inductive_type_leaves_no_trace() {
    let mut x = Ex::new();
    logic(&mut x);
    list(&mut x);
    let (type0, t, l, ff) = (x.type0(), x.c("T"), x.cnst("List", &[0]), x.c("False"));
    let (lt, bad) = (x.app(l, &[t]), x.pi(t, ff));
    let (nested, negative) = (x.pi(lt, t), x.pi(bad, t));
    let good = x.text();
    x.inductive(&[], 0, &[("T", type0, &[("T.node", nested), ("T.bad", negative)])]);
    let refused = x.text()[good.len()..].to_owned();

    let mut env = Environment::new();
    parse_and_check(good.as_bytes(), &mut env).expect("the library");
    let before = env.len();
    let mut env2 = Environment::new();
    parse_and_check(format!("{good}{refused}").as_bytes(), &mut env2).expect_err("negative occurrence");
    assert_eq!(env2.len(), before, "provisional entries are gone");
    let name = env2.arena.name_from_path("T");
    assert!(env2.get(name).is_none());
    let aux = env2.arena.name_str(name, "_nested_1");
    assert!(env2.get(aux).is_none());
}

/// The records that make up most of an export have a short way through the parser. It must give the
/// same result as the general one, which reads the same records written with spaces.
#[test]
fn both_ways_through_the_parser_agree() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/data/NatOps.v4.37.1.ndjson.gz");
    let out = std::process::Command::new("gzip").args(["-dc", path]).output().expect("run gzip");
    let text = String::from_utf8(out.stdout).expect("UTF-8 export");
    let spaced: String = text.lines().map(|l| if l.contains("\"ie\"") { l.replacen('{', "{ ", 1) + "\n" } else { l.to_owned() + "\n" }).collect();
    let ((a, sa), (b, sb)) = (rigor_parser::parse_str(&text).expect("plain"), rigor_parser::parse_str(&spaced).expect("spaced"));
    assert_eq!((sa.exprs, sa.levels, sa.names, sa.total_decls()), (sb.exprs, sb.levels, sb.names, sb.total_decls()));
    assert_eq!(a.arena.expr_len(), b.arena.expr_len());
    for i in 0..a.arena.expr_len() {
        let id = rigor_kernel::ExprId(i);
        assert_eq!(a.arena.get_expr(id), b.arena.get_expr(id), "term {i}");
    }

    // and the short way is as strict: every line here is an error
    let base = "{\"ie\":0,\"sort\":0}\n{\"ie\":1,\"bvar\":0}\n{\"in\":1,\"str\":{\"pre\":0,\"str\":\"A\"}}\n{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0}}\n";
    assert!(rigor_parser::parse_str(base).is_ok());
    for bad in [
        "{\"app\":{\"arg\":0,\"fn\":9},\"ie\":2}",                     // unknown term
        "{\"app\":{\"arg\":0,\"fn\":0},\"ie\":2}x",                    // trailing text
        "{\"app\":{\"arg\":0,\"fn\":0},\"ie\":2,\"ie\":3}",            // two ids
        "{\"app\":{\"arg\":0,\"fn\":0,\"fn\":1},\"ie\":2}",            // two functions
        "{\"app\":{\"arg\":-1,\"fn\":0},\"ie\":2}",
        "{\"app\":{\"arg\":0.5,\"fn\":0},\"ie\":2}",
        "{\"app\":{\"arg\":,\"fn\":0},\"ie\":2}",
        "{\"app\":{\"arg\":0,\"fn\":0},\"ie\":99999999999999999999}",
        "{\"app\":{\"arg\":0,\"fn\":0}}",
        "{\"const\":{\"name\":7,\"us\":[]},\"ie\":2}",
        "{\"const\":{\"name\":1,\"us\":[0,]},\"ie\":2}",
        "{\"const\":{\"name\":1,\"us\":[5]},\"ie\":2}",
        "{\"forallE\":{\"binderInfo\":\"none\",\"body\":0,\"name\":0,\"type\":0},\"ie\":2}",
        "{\"ie\":2,\"lam\":{\"binderInfo\":\"default\",\"body\":0,\"name\":0,\"type\":0}",
    ] {
        assert!(rigor_parser::parse_str(&format!("{base}{bad}\n")).is_err(), "{bad}");
    }
}
