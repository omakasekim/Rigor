//! Builder for small NDJSON exports (binder names are irrelevant to the kernel and left empty),
//! and the two verdict helpers that run every checking mode.
#![allow(dead_code)]

use std::collections::HashMap;

use rigor_kernel::Environment;
use rigor_parser::{parse_and_check, ParseError};

#[derive(Clone, Default)]
pub struct Ex {
    lines: Vec<String>,
    names: HashMap<String, usize>,
    levels: usize,
    exprs: usize,
}

impl Ex {
    pub fn new() -> Self { Self::default() }
    pub fn text(&self) -> String { self.lines.join("\n") + "\n" }
    pub fn raw(&mut self, line: String) { self.lines.push(line); }
    pub fn name(&mut self, dotted: &str) -> usize {
        if dotted.is_empty() { return 0; }
        if let Some(&i) = self.names.get(dotted) { return i; }
        let (pre, last) = dotted.rsplit_once('.').unwrap_or(("", dotted));
        let p = self.name(pre);
        self.name_in(p, last, dotted)
    }
    /// One name component `last` (which may itself contain dots) under name `pre`.
    pub fn name_in(&mut self, pre: usize, last: &str, key: &str) -> usize {
        let id = self.names.len() + 1;
        self.names.insert(key.into(), id);
        self.raw(format!("{{\"in\":{id},\"str\":{{\"pre\":{pre},\"str\":\"{last}\"}}}}"));
        id
    }
    fn level(&mut self, body: String) -> usize {
        self.levels += 1;
        let id = self.levels;
        self.raw(format!("{{\"il\":{id},{body}}}"));
        id
    }
    pub fn succ(&mut self, l: usize) -> usize { self.level(format!("\"succ\":{l}")) }
    pub fn max(&mut self, a: usize, b: usize) -> usize { self.level(format!("\"max\":[{a},{b}]")) }
    pub fn imax(&mut self, a: usize, b: usize) -> usize { self.level(format!("\"imax\":[{a},{b}]")) }
    pub fn param(&mut self, n: &str) -> usize { let n = self.name(n); self.level(format!("\"param\":{n}")) }
    pub fn lvl(&mut self, n: usize) -> usize { (0..n).fold(0, |l, _| self.succ(l)) }
    pub fn expr(&mut self, body: String) -> usize {
        let id = self.exprs;
        self.exprs += 1;
        self.raw(format!("{{\"ie\":{id},{body}}}"));
        id
    }
    pub fn sort(&mut self, l: usize) -> usize { self.expr(format!("\"sort\":{l}")) }
    pub fn type0(&mut self) -> usize { let l = self.lvl(1); self.sort(l) }
    pub fn bvar(&mut self, i: usize) -> usize { self.expr(format!("\"bvar\":{i}")) }
    pub fn cnst(&mut self, n: &str, us: &[usize]) -> usize {
        let n = self.name(n);
        self.expr(format!("\"const\":{{\"name\":{n},\"us\":{us:?}}}"))
    }
    pub fn c(&mut self, n: &str) -> usize { self.cnst(n, &[]) }
    pub fn app(&mut self, f: usize, args: &[usize]) -> usize {
        args.iter().fold(f, |f, a| self.expr(format!("\"app\":{{\"arg\":{a},\"fn\":{f}}}")))
    }
    fn binder(&mut self, kind: &str, ty: usize, body: usize) -> usize {
        self.expr(format!("\"{kind}\":{{\"binderInfo\":\"default\",\"body\":{body},\"name\":0,\"type\":{ty}}}"))
    }
    pub fn lam(&mut self, ty: usize, body: usize) -> usize { self.binder("lam", ty, body) }
    pub fn pi(&mut self, ty: usize, body: usize) -> usize { self.binder("forallE", ty, body) }
    pub fn proj(&mut self, s: &str, i: u32, e: usize) -> usize {
        let n = self.name(s);
        self.expr(format!("\"proj\":{{\"idx\":{i},\"struct\":{e},\"typeName\":{n}}}"))
    }
    pub fn nat_lit(&mut self, n: &str) -> usize { self.expr(format!("\"natVal\":\"{n}\"")) }
    pub fn str_lit(&mut self, s: &str) -> usize { self.expr(format!("\"strVal\":\"{s}\"")) }

    fn head(&mut self, n: &str, ps: &[&str]) -> (usize, String) {
        let ps: Vec<usize> = ps.iter().map(|p| self.name(p)).collect();
        (self.name(n), format!("{ps:?}"))
    }
    pub fn axiom(&mut self, n: &str, ps: &[&str], ty: usize) {
        let (n, ps) = self.head(n, ps);
        self.raw(format!("{{\"axiom\":{{\"isUnsafe\":false,\"levelParams\":{ps},\"name\":{n},\"type\":{ty}}}}}"));
    }
    pub fn def(&mut self, n: &str, ps: &[&str], ty: usize, val: usize) {
        let (n, ps) = self.head(n, ps);
        self.raw(format!("{{\"def\":{{\"all\":[{n}],\"hints\":{{\"regular\":1}},\"levelParams\":{ps},\"name\":{n},\"safety\":\"safe\",\"type\":{ty},\"value\":{val}}}}}"));
    }
    pub fn thm(&mut self, n: &str, ps: &[&str], ty: usize, val: usize) {
        let (n, ps) = self.head(n, ps);
        self.raw(format!("{{\"thm\":{{\"all\":[{n}],\"levelParams\":{ps},\"name\":{n},\"type\":{ty},\"value\":{val}}}}}"));
    }
    pub fn opaque(&mut self, n: &str, ps: &[&str], ty: usize, val: usize) {
        let (n, ps) = self.head(n, ps);
        self.raw(format!("{{\"opaque\":{{\"all\":[{n}],\"isUnsafe\":false,\"levelParams\":{ps},\"name\":{n},\"type\":{ty},\"value\":{val}}}}}"));
    }
    /// The generic `quot` record; Rigor builds the four constants itself.
    pub fn quot(&mut self) { self.raw("{\"quot\":{}}".into()); }
    #[allow(clippy::type_complexity)]
    pub fn inductive(&mut self, ps: &[&str], num_params: u32, types: &[(&str, usize, &[(&str, usize)])]) {
        let (_, ps) = self.head("", ps);
        let (mut ts, mut cs) = (Vec::new(), Vec::new());
        for &(n, ty, ctors) in types {
            let n = self.name(n);
            for (i, &(c, cty)) in ctors.iter().enumerate() {
                let c = self.name(c);
                cs.push(format!("{{\"cidx\":{i},\"induct\":{n},\"isUnsafe\":false,\"levelParams\":{ps},\"name\":{c},\"type\":{cty}}}"));
            }
            ts.push(format!("{{\"isUnsafe\":false,\"levelParams\":{ps},\"name\":{n},\"numParams\":{num_params},\"type\":{ty}}}"));
        }
        self.raw(format!("{{\"inductive\":{{\"ctors\":[{}],\"types\":[{}]}}}}", cs.join(","), ts.join(",")));
    }
}

/// `False`, `True`.
pub fn logic(x: &mut Ex) {
    let prop = x.sort(0);
    x.inductive(&[], 0, &[("False", prop, &[])]);
    let t = x.c("True");
    x.inductive(&[], 0, &[("True", prop, &[("True.intro", t)])]);
}

pub fn nat(x: &mut Ex) {
    let (type0, n) = (x.type0(), x.c("Nat"));
    let s = x.pi(n, n);
    x.inductive(&[], 0, &[("Nat", type0, &[("Nat.zero", n), ("Nat.succ", s)])]);
}

/// `IsPos : Nat → Prop`, `False` at 0 and `True` at successors (needs `logic` and `nat`).
pub fn is_pos(x: &mut Ex) {
    let (n, prop, tt, ff, v0, one) = (x.c("Nat"), x.sort(0), x.c("True"), x.c("False"), x.bvar(0), x.lvl(1));
    let rec = x.cnst("Nat.rec", &[one]);
    let motive = x.lam(n, prop);
    let step = x.lam(prop, tt);
    let step = x.lam(n, step);
    let b = x.app(rec, &[motive, ff, step, v0]);
    let (ty, val) = (x.pi(n, prop), x.lam(n, b));
    x.def("IsPos", &[], ty, val);
}

/// `Bool` and `IsTrue : Bool → Prop` (needs `logic`).
pub fn boolean(x: &mut Ex) {
    let (type0, b) = (x.type0(), x.c("Bool"));
    x.inductive(&[], 0, &[("Bool", type0, &[("Bool.false", b), ("Bool.true", b)])]);
    let (prop, tt, ff, v0, one) = (x.sort(0), x.c("True"), x.c("False"), x.bvar(0), x.lvl(1));
    let rec = x.cnst("Bool.rec", &[one]);
    let motive = x.lam(b, prop);
    let r = x.app(rec, &[motive, ff, tt, v0]);
    let (ty, val) = (x.pi(b, prop), x.lam(b, r));
    x.def("IsTrue", &[], ty, val);
}

pub fn eq(x: &mut Ex) {
    let u = x.param("u");
    let (su, prop, v0, v1) = (x.sort(u), x.sort(0), x.bvar(0), x.bvar(1));
    let t = x.pi(v1, prop);
    let t = x.pi(v0, t);
    let ty = x.pi(su, t);
    let e = x.cnst("Eq", &[u]);
    let r = x.app(e, &[v1, v0, v0]);
    let r = x.pi(v0, r);
    let refl = x.pi(su, r);
    x.inductive(&["u"], 2, &[("Eq", ty, &[("Eq.refl", refl)])]);
}

/// `List.{u} (α : Type u)`.
pub fn list(x: &mut Ex) {
    let u = x.param("u");
    let u1 = x.succ(u);
    let (tu, v0, v1, v2) = (x.sort(u1), x.bvar(0), x.bvar(1), x.bvar(2));
    let l = x.cnst("List", &[u]);
    let ty = x.pi(tu, tu);
    let (la, lb, lc) = (x.app(l, &[v0]), x.app(l, &[v1]), x.app(l, &[v2]));
    let nil = x.pi(tu, la);
    let c = x.pi(lb, lc);
    let c = x.pi(v0, c);
    let cons = x.pi(tu, c);
    x.inductive(&["u"], 1, &[("List", ty, &[("List.nil", nil), ("List.cons", cons)])]);
}

/// `Char`, `List`, `String` and the functions string literals expand to (needs `nat`). With
/// `good = false`, `String.ofList` returns a `Nat`.
pub fn strings(x: &mut Ex, good: bool) {
    list(x);
    let (type0, n, ch, s, l) = (x.type0(), x.c("Nat"), x.c("Char"), x.c("String"), x.cnst("List", &[0]));
    let mk = x.pi(n, ch);
    x.inductive(&[], 0, &[("Char", type0, &[("Char.ofNat", mk)])]);
    let lc = x.app(l, &[ch]);
    let smk = x.pi(lc, s);
    x.inductive(&[], 0, &[("String", type0, &[("String.wrap", smk)])]);
    let (v0, w, zero) = (x.bvar(0), x.c("String.wrap"), x.c("Nat.zero"));
    let (ret, body) = if good { (s, x.app(w, &[v0])) } else { (n, zero) };
    let (ty, val) = (x.pi(lc, ret), x.lam(lc, body));
    x.def("String.ofList", &[], ty, val);
}

/// Verdict of every checking mode; they must agree.
pub fn verdicts(text: &str) -> Vec<Result<(), String>> {
    let text = text.to_owned();
    std::thread::Builder::new()
        .stack_size(1 << 30)
        .spawn(move || {
            [None, Some(1), Some(4)]
                .into_iter()
                .map(|threads| {
                    let mut env = Environment::new();
                    env.arena.limits.max_steps = 20_000_000; // loops end sooner than by default
                    env.set_deferred_checking(threads.is_some());
                    let r = parse_and_check(text.as_bytes(), &mut env).and_then(|_| match threads {
                        Some(n) => env.check_deferred(n).map_err(|(_, err)| ParseError::Kernel { line: 0, err }),
                        None => Ok(()),
                    });
                    r.map_err(|e| format!("{e}"))
                })
                .collect()
        })
        .unwrap()
        .join()
        .unwrap_or_else(|_| panic!("the checker panicked"))
}

#[track_caller]
pub fn rejected(x: &Ex, what: &str) {
    for (mode, v) in verdicts(&x.text()).into_iter().enumerate() {
        assert!(v.is_err(), "ACCEPTED (mode {mode}): {what}");
    }
}

#[track_caller]
pub fn accepted(x: &Ex, what: &str) {
    for (mode, v) in verdicts(&x.text()).into_iter().enumerate() {
        assert_eq!(v, Ok(()), "rejected (mode {mode}): {what}");
    }
}
