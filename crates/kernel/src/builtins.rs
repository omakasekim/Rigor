//! Which of Lean's built-in shortcuts may be used in this environment.
//!
//! Lean's kernel evaluates `Nat.add 2 2` on machine integers and gives literals the types `Nat` and
//! `String` because of the *names* alone. An export is free to declare other things under these
//! names, and the shortcut would then contradict the definition (`False` follows at once). So
//! every shortcut stays off until the declaration it stands for has been examined:
//!
//! * `Nat` must be the inductive type with `Nat.zero : Nat` and `Nat.succ : Nat → Nat`.
//! * `add`, `sub`, `mul`, `pow`, `beq`, `ble`, `shiftLeft` and `shiftRight` must satisfy their
//!   recursion equations by definitional equality on free variables, which fixes their value on
//!   every literal by induction.
//! * `div`, `mod`, `gcd`, `log2`, `land`, `lor` and `xor` use recursion that does not unfold on free
//!   variables. Their definitions, with everything they are built from, must be one of the known
//!   ones (compared by SHA-256, see `fingerprint`; `rigor-bench --builtins <file>` prints them).
//! * The functions a string literal stands for must have the right types.
//!
//! Without its shortcut a function is an ordinary definition: slower to evaluate, equally sound.

use crate::arena::{Arena, BinderInfo, ExprData, ExprId, LevelData, LevelId, Literal, NameData, NameId};
use crate::check::TypeChecker;
use crate::env::{Declaration, Environment};
use crate::hash::{FxHashMap, FxHashSet};

/// The operations Lean's kernel evaluates on literals.
pub(crate) const OPS: [&str; 16] = ["succ", "log2", "add", "sub", "mul", "pow", "div", "mod", "gcd", "beq", "ble",
    "land", "lor", "xor", "shiftLeft", "shiftRight"];

/// Fingerprints of the definitions whose equations cannot be checked directly.
const KNOWN: &[(&str, &str)] = &[
    // Lean v4.29.1
    ("log2", "36f32b55deb5277a68d7de405ca7a0b19b45f45fd46188e6a6e9bcd93ff907c3"),
    ("div", "ab4e0f6609b61cc9885b2ab7d620df6594a717c5367766e0d0cb144ee7be0022"),
    ("mod", "30d4f2b360728c0b010e58099e1a46d8aa09cb40742c6f77017f83ee05140a11"),
    ("gcd", "6ac8904939fd9805749da0aca0d71e754e0c6bd320b2530fa115b1e6de69c3ce"),
    ("land", "d942b89f8568a73e888a99e4593645ebb4638a200dcaf8d19e3000f65148b46e"),
    ("lor", "5aa81a3b5acaf8a4129d06b170e15ce60527e8f624940fd9184e17e7009a2912"),
    ("xor", "272e986ce312f457090c1ab312636b8a7394a5f28556f856fd9246de476a14ac"),
    // Lean v4.33.1
    ("log2", "d97fc8011071a33ecd8efc323904121c37b5edc991658877572a5e97e89ab7f8"),
    ("div", "009abb8296a0c3b57e06c97ca2c9ff68c429ba209272982dc1b3feaf28b3d857"),
    ("mod", "f7a88e386b7136981661025b8fd37bf10e7723eeeda3276a717470322c6348fa"),
    ("gcd", "c20eb233f3b4e67fccae8a0928c0b445c1c6a9c4cf7ed332cedb8bb338d6733c"),
    ("land", "43e6a3d14c2b98d2b267f6c716d1e9dc5913e3fe5a7d88bdd6fdc7ac38b0de7d"),
    ("lor", "d8327a06f254fb1576f888a86a4642ac8a7bb94e193deec131d769ef6a96d20d"),
    ("xor", "46a071262061be0bad35cf56846d413ed7aea9f14de23b412df84071e176ab65"),
    // Lean v4.35.0 to v4.37.1
    ("log2", "d7d466b347add5a0eabd49c29d1a7855d5e20c3811818669b39500ec15850c14"),
    ("div", "631e98c83db19c6a38fb22bbee10c763639b11935029c43201ea63fe4bf85822"),
    ("mod", "557c371ccdfea4cb003b745ed9f8bad9141eb37b278444a3530fda8329a652be"),
    ("gcd", "89efffda5bb06f00918af499e8ed50cdab5919081cd5b67b6fac2ae1f8351fb7"),
    ("land", "c918222989a1aa67255586319b303df78345558329d28b01ef8f1b162019bcc6"),
    ("lor", "3ad66c83169c9111e03de88c7b73df81b64cce124a4c813e0e2c23ea2975d727"),
    ("xor", "3741b664705e1650993cfdc2040c738fd7b5a689d3b322351e88f7f7272fb9ba"),
];

#[derive(Debug, Copy, Clone, Default)]
pub(crate) struct Builtins {
    /// `Nat` is Lean's.
    pub nat: bool,
    /// Bit `i`: `Nat.<OPS[i]>` may be evaluated on literals.
    pub ops: u16,
    /// The function string literals expand to: `String.ofList`, or `String.mk` in older versions.
    pub str_head: Option<&'static str>,
}

impl Builtins {
    pub fn has(&self, op: &str) -> bool { OPS.iter().position(|&o| o == op).is_some_and(|i| self.ops >> i & 1 == 1) }
    fn allow(&mut self, op: &str) { if let Some(i) = OPS.iter().position(|&o| o == op) { self.ops |= 1 << i; } }
}

impl Environment {
    /// Examine a declaration that was just added. Failing to recognise it only leaves the
    /// corresponding shortcut off.
    pub(crate) fn note_builtin(&mut self, name: NameId) {
        let NameData::Str(parent, last) = self.arena.get_name(name).clone() else { return };
        let ns = match self.arena.get_name(parent) {
            NameData::Anonymous => "",
            NameData::Str(Arena::ANONYMOUS, s) => s.as_ref(),
            _ => return,
        };
        match (ns, last.as_ref()) {
            ("", "Nat") => if self.nat_is_leans() {
                self.arena.builtins.nat = true;
                self.arena.builtins.allow("succ");
            },
            ("Nat", op) => {
                let Some(&op) = OPS.iter().find(|&&o| o == op) else { return };
                if !self.arena.builtins.nat || !matches!(self.get(name), Some(Declaration::Definition { level_params, .. }) if level_params.is_empty()) { return; }
                if self.scratch(|tc| tc.nat_op_equations(op)).unwrap_or_else(|| self.known_definition(op, name)) {
                    self.arena.builtins.allow(op);
                }
            }
            ("", "String" | "List" | "Char") | ("Char", "ofNat") | ("String", "ofList" | "mk")
                if self.arena.builtins.nat && self.arena.builtins.str_head.is_none() =>
            {
                for head in ["String.ofList", "String.mk"] {
                    if self.scratch(|tc| tc.string_expansion_is_typed(head)) {
                        self.arena.builtins.str_head = Some(head);
                        break;
                    }
                }
            }
            _ => {}
        }
    }

    /// Run `f` and drop every term it built. A reached resource limit counts as "no".
    fn scratch<R: Default>(&mut self, f: impl FnOnce(&mut TypeChecker<'_>) -> R) -> R {
        let mark = self.arena.mark();
        self.arena.reset_limits();
        let r = f(&mut TypeChecker::new(&self.decls, &mut self.arena));
        let r = if self.arena.halted().is_some() { R::default() } else { r };
        self.arena.reset_limits();
        self.arena.rewind(mark);
        r
    }

    fn nat_is_leans(&mut self) -> bool {
        self.scratch(|tc| {
            let (nat, zero, succ) = (tc.arena.name_from_path("Nat"), tc.arena.name_from_path("Nat.zero"), tc.arena.name_from_path("Nat.succ"));
            let Some(Declaration::Inductive(i)) = tc.decls.get(&nat) else { return false };
            let (l1, n) = (tc.arena.lvl_nat(1), tc.arena.const_(nat, []));
            let (type0, arrow) = (tc.arena.sort(l1), tc.arena.pi(Arena::ANONYMOUS, BinderInfo::Default, n, n));
            i.level_params.is_empty() && i.num_params == 0 && i.all.len() == 1 && *i.ctors == [zero, succ]
                && i.ty == type0
                && tc.decls.get(&zero).is_some_and(|d| d.ty() == n)
                && tc.decls.get(&succ).is_some_and(|d| crate::expr::alpha_eq(tc.arena, d.ty(), arrow))
        })
    }

    fn known_definition(&self, op: &str, name: NameId) -> bool {
        KNOWN.iter().any(|&(o, _)| o == op) && {
            let f = self.fingerprint(name);
            KNOWN.iter().any(|&(o, h)| o == op && h == f)
        }
    }

    /// The arithmetic shortcuts: name, whether it is in use, and its fingerprint if it is declared.
    pub fn builtin_report(&self) -> Vec<(&'static str, bool, Option<String>)> {
        OPS.iter().skip(1).map(|&op| {
            let name = self.decls.keys().copied().find(|&n| matches!(self.arena.get_name(n), NameData::Str(p, s)
                if s.as_ref() == op && matches!(self.arena.get_name(*p), NameData::Str(Arena::ANONYMOUS, q) if q.as_ref() == "Nat")));
            (op, self.arena.builtins.has(op), name.map(|n| self.fingerprint(n)))
        }).collect()
    }

    /// SHA-256 over a definition and, transitively, everything it is built from. Theorems, together
    /// with the arguments they are applied to, count only as "a proof": what has to be proved at
    /// that place follows from the term around it, and two proofs of one statement are equal, so they
    /// cannot change a value. Lean's releases often rename or restate such auxiliary theorems.
    pub fn fingerprint(&self, root: NameId) -> String {
        let mut h = Hasher { env: self, exprs: FxHashMap::default(), found: Vec::new() };
        let (mut seen, mut stack, mut parts) = (FxHashSet::default(), vec![root], Vec::new());
        while let Some(n) = stack.pop() {
            if !seen.insert(n) { continue; }
            h.found.clear();
            let d = h.decl(n);
            let nd = h.name(n);
            parts.push([nd, d].concat());
            stack.append(&mut h.found);
        }
        parts.sort();
        let root = h.name(root);
        sha256(&[&root[..], &parts.concat()].concat()).iter().map(|b| format!("{b:02x}")).collect()
    }
}

impl TypeChecker<'_> {
    /// Whether `Nat.<op>` satisfies its recursion equations; `None` if it has none that hold by
    /// definitional equality.
    fn nat_op_equations(&mut self, op: &str) -> Option<bool> {
        let nat = self.arena.const_path("Nat", []);
        let f = self.arena.const_path(&format!("Nat.{op}"), []);
        let (zero, succ) = (self.arena.const_path("Nat.zero", []), self.arena.const_path("Nat.succ", []));
        let (vx, vy) = (self.push_local(nat, None), self.push_local(nat, None));
        let (x, y) = (self.arena.fvar(vx), self.arena.fvar(vy));
        let (sx, sy) = (self.arena.app(succ, x), self.arena.app(succ, y));
        let is_test = matches!(op, "beq" | "ble");
        let res = if is_test { self.arena.const_path("Bool", []) } else { nat };
        let ty = self.arena.pi(Arena::ANONYMOUS, BinderInfo::Default, nat, res);
        let ty = self.arena.pi(Arena::ANONYMOUS, BinderInfo::Default, nat, ty);
        let (tt, ff) = (self.arena.const_path("Bool.true", []), self.arena.const_path("Bool.false", []));
        let step = self.arena.app_n(f, &[x, y]); // f x y
        let uses: &[&str] = match op {
            "add" | "sub" | "beq" | "ble" => &[],
            "mul" => &["add"],
            "pow" | "shiftLeft" => &["mul"],
            "shiftRight" => &["div"],
            _ => return None,
        };
        if !uses.iter().all(|u| self.arena.builtins.has(u)) { return Some(false); }
        let call = |tc: &mut Self, g: &str, a: ExprId, b: ExprId| { let g = tc.arena.const_path(g, []); tc.arena.app_n(g, &[a, b]) };
        let two = { let one = self.arena.app(succ, zero); self.arena.app(succ, one) };
        // (left argument, right argument, value)
        let mut eqs: Vec<(ExprId, ExprId, ExprId)> = Vec::new();
        match op {
            "add" => { let r = self.arena.app(succ, step); eqs.extend([(x, zero, x), (x, sy, r)]); }
            "sub" => {
                // the predecessor of `f x y`, written with the recursor so that no name is trusted
                let l1 = self.arena.lvl_nat(1);
                let (rec, prev) = (self.arena.const_path("Nat.rec", [l1]), self.arena.bvar(1));
                let motive = self.arena.lam(Arena::ANONYMOUS, BinderInfo::Default, nat, nat);
                let minor = self.arena.lam(Arena::ANONYMOUS, BinderInfo::Default, nat, prev);
                let minor = self.arena.lam(Arena::ANONYMOUS, BinderInfo::Default, nat, minor);
                let r = self.arena.app_n(rec, &[motive, zero, minor, step]);
                eqs.extend([(x, zero, x), (x, sy, r)]);
            }
            "mul" => { let r = call(self, "Nat.add", step, x); eqs.extend([(x, zero, zero), (x, sy, r)]); }
            "pow" => {
                let (one, r) = (self.arena.app(succ, zero), call(self, "Nat.mul", step, x));
                eqs.extend([(x, zero, one), (x, sy, r)]);
            }
            "shiftLeft" => {
                let x2 = call(self, "Nat.mul", two, x);
                let r = self.arena.app_n(f, &[x2, y]);
                eqs.extend([(x, zero, x), (x, sy, r)]);
            }
            "shiftRight" => { let r = call(self, "Nat.div", step, two); eqs.extend([(x, zero, x), (x, sy, r)]); }
            "beq" => eqs.extend([(zero, zero, tt), (zero, sy, ff), (sx, zero, ff), (sx, sy, step)]),
            _ => eqs.extend([(zero, zero, tt), (zero, sy, tt), (sx, zero, ff), (sx, sy, step)]),
        }
        let eqs: Vec<(ExprId, ExprId)> = eqs.into_iter().map(|(a, b, v)| (self.arena.app_n(f, &[a, b]), v)).collect();
        // Both sides are type-checked first: conversion is only meaningful on well-typed terms.
        let typed = |tc: &mut Self, e: ExprId, t: ExprId| tc.infer_type(e).and_then(|u| tc.is_def_eq(u, t)).unwrap_or(false);
        Some(self.infer_type(f).is_ok_and(|t| self.is_def_eq(t, ty).unwrap_or(false))
            && eqs.into_iter().all(|(l, r)| typed(self, l, res) && typed(self, r, res) && self.is_def_eq(l, r).unwrap_or(false)))
    }

    /// `head : List Char → String`, `Char.ofNat : Nat → Char` and the `List` constructors, each
    /// applied to variables, have the types that make every expanded literal a `String`.
    fn string_expansion_is_typed(&mut self, head: &str) -> bool {
        let (nat, char_t, string) = (self.arena.const_path("Nat", []), self.arena.const_path("Char", []), self.arena.const_path("String", []));
        let l0 = Arena::LEVEL_ZERO;
        let list = self.arena.const_path("List", [l0]);
        let chars = self.arena.app(list, char_t);
        let (n, c, l) = (self.push_local(nat, None), self.push_local(char_t, None), self.push_local(chars, None));
        let (n, c, l) = (self.arena.fvar(n), self.arena.fvar(c), self.arena.fvar(l));
        let of_nat = self.arena.const_path("Char.ofNat", []);
        let (nil, cons) = (self.arena.const_path("List.nil", [l0]), self.arena.const_path("List.cons", [l0]));
        let head = self.arena.const_path(head, []);
        let terms = [
            (self.arena.app(of_nat, n), char_t),
            (self.arena.app(nil, char_t), chars),
            (self.arena.app_n(cons, &[char_t, c, l]), chars),
            (self.arena.app(head, l), string),
        ];
        self.infer_sort(string).is_ok() && self.infer_sort(chars).is_ok()
            && terms.into_iter().all(|(e, t)| self.infer_type(e).and_then(|u| self.is_def_eq(u, t)).unwrap_or(false))
    }
}

/// Is `e` a theorem, possibly applied to arguments?
fn is_proof_by_theorem(env: &Environment, mut e: ExprId) -> bool {
    while let ExprData::App(f, _) = *env.arena.get_expr(e) { e = f; }
    matches!(*env.arena.get_expr(e), ExprData::Const(n, _) if matches!(env.get(n), Some(Declaration::Theorem { .. })))
}

type Digest = [u8; 32];

struct Hasher<'a> {
    env: &'a Environment,
    exprs: FxHashMap<ExprId, Digest>,
    /// Constants met since this was last cleared.
    found: Vec<NameId>,
}

impl Hasher<'_> {
    fn name(&self, n: NameId) -> Digest {
        match self.env.arena.get_name(n) {
            NameData::Anonymous => sha256(b"_"),
            NameData::Str(p, s) => sha256(&[b"s", &self.name(*p)[..], s.as_bytes()].concat()),
            NameData::Num(p, k) => sha256(&[b"n", &self.name(*p)[..], &k.to_le_bytes()].concat()),
        }
    }
    fn level(&self, l: LevelId) -> Digest {
        match *self.env.arena.get_level(l) {
            LevelData::Zero => sha256(b"0"),
            LevelData::Succ(a) => sha256(&[b"S", &self.level(a)[..]].concat()),
            // the arena orders the arguments of `max` by id, which depends on the file
            LevelData::Max(a, b) => { let mut p = [self.level(a), self.level(b)]; p.sort(); sha256(&[b"M", &p.concat()[..]].concat()) }
            LevelData::IMax(a, b) => sha256(&[b"I", &self.level(a)[..], &self.level(b)[..]].concat()),
            LevelData::Param(n) => sha256(&[b"P", &self.name(n)[..]].concat()),
        }
    }
    fn expr(&mut self, e: ExprId) -> Digest {
        if let Some(&d) = self.exprs.get(&e) { return d; }
        if is_proof_by_theorem(self.env, e) { return sha256(b"T"); }
        let arena = &self.env.arena;
        let mut buf: Vec<u8> = Vec::new();
        match *arena.get_expr(e) {
            ExprData::BVar(i) => { buf.push(b'v'); buf.extend(i.to_le_bytes()); }
            ExprData::FVar(_) => buf.push(b'!'), // declarations have none
            ExprData::Sort(l) => { buf.push(b's'); buf.extend(self.level(l)); }
            ExprData::Const(n, ls) => {
                buf.push(b'c');
                buf.extend(self.name(n));
                for &l in arena.get_level_list(ls) { buf.extend(self.level(l)); }
            }
            ExprData::App(f, a) => { buf.push(b'a'); buf.extend(self.expr(f)); buf.extend(self.expr(a)); }
            ExprData::Lam { ty, body, .. } => { buf.push(b'l'); buf.extend(self.expr(ty)); buf.extend(self.expr(body)); }
            ExprData::Pi { ty, body, .. } => { buf.push(b'p'); buf.extend(self.expr(ty)); buf.extend(self.expr(body)); }
            ExprData::Let { ty, val, body } => { buf.push(b'z'); for x in [ty, val, body] { buf.extend(self.expr(x)); } }
            ExprData::Lit(l) => match arena.get_lit(l) {
                Literal::Nat(n) => { buf.push(b'#'); buf.extend(n.to_le_bytes()); }
                Literal::Str(s) => { buf.push(b'"'); buf.extend(s.as_bytes()); }
            },
            ExprData::Proj { struct_name, idx, expr } => {
                buf.push(b'j');
                buf.extend(self.name(struct_name));
                buf.extend(idx.to_le_bytes());
                buf.extend(self.expr(expr));
            }
        }
        let d = sha256(&buf);
        self.exprs.insert(e, d);
        d
    }
    /// Digest of `e`, whose constants are part of the definition.
    fn part(&mut self, e: ExprId) -> Digest {
        let (env, found) = (self.env, &mut self.found);
        crate::expr::any_subexpr(&env.arena, e, |_, x| is_proof_by_theorem(env, x), |d| {
            if let ExprData::Const(n, _) | ExprData::Proj { struct_name: n, .. } = d { found.push(*n); }
            false
        });
        self.expr(e)
    }
    fn decl(&mut self, n: NameId) -> Digest {
        let env = self.env;
        let Some(d) = env.get(n) else { return sha256(b"?") };
        let mut buf: Vec<u8> = Vec::new();
        for &p in d.level_params() { buf.extend(self.name(p)); }
        match d {
            Declaration::Axiom { ty, .. } => { buf.push(b'A'); buf.extend(self.part(*ty)); }
            Declaration::Theorem { ty, .. } => { buf.push(b'T'); buf.extend(self.part(*ty)); }
            Declaration::Quot { ty, .. } => { buf.push(b'Q'); buf.extend(self.part(*ty)); }
            Declaration::Definition { ty, val, .. } => { buf.push(b'D'); buf.extend(self.part(*ty)); buf.extend(self.part(*val)); }
            Declaration::Opaque { ty, val, .. } => { buf.push(b'O'); buf.extend(self.part(*ty)); buf.extend(self.part(*val)); }
            Declaration::Inductive(i) => {
                buf.push(b'I');
                buf.extend(i.num_params.to_le_bytes());
                buf.extend(self.part(i.ty));
                for &c in i.ctors.iter() {
                    buf.extend(self.name(c));
                    if let Some(c) = env.get(c) { buf.extend(self.part(c.ty())); }
                }
                self.found.extend(i.all.iter());
            }
            // generated by the kernel from the inductive type
            Declaration::Constructor(c) => { buf.push(b'C'); self.found.push(c.ind_name); }
            Declaration::Recursor(r) => { buf.push(b'R'); self.found.extend(r.all.iter()); }
        }
        sha256(&buf)
    }
}

/// SHA-256 (FIPS 180-4).
fn sha256(msg: &[u8]) -> Digest {
    // fractional parts of the cube and square roots of the first primes
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
        0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
        0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
        0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
        0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
        0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
        0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
    ];
    let mut h: [u32; 8] = [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19];
    let mut data = msg.to_vec();
    data.push(0x80);
    while data.len() % 64 != 56 { data.push(0); }
    data.extend((msg.len() as u64 * 8).to_be_bytes());
    for block in data.as_chunks::<64>().0 {
        let mut w = [0u32; 64];
        for (i, b) in block.as_chunks::<4>().0.iter().enumerate() { w[i] = u32::from_be_bytes(*b); }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let mut v = h;
        for i in 0..64 {
            let s1 = v[4].rotate_right(6) ^ v[4].rotate_right(11) ^ v[4].rotate_right(25);
            let ch = (v[4] & v[5]) ^ (!v[4] & v[6]);
            let t1 = v[7].wrapping_add(s1).wrapping_add(ch).wrapping_add(K[i]).wrapping_add(w[i]);
            let s0 = v[0].rotate_right(2) ^ v[0].rotate_right(13) ^ v[0].rotate_right(22);
            let maj = (v[0] & v[1]) ^ (v[0] & v[2]) ^ (v[1] & v[2]);
            v = [t1.wrapping_add(s0.wrapping_add(maj)), v[0], v[1], v[2], v[3].wrapping_add(t1), v[4], v[5], v[6]];
        }
        for (a, b) in h.iter_mut().zip(v) { *a = a.wrapping_add(b); }
    }
    let mut out = [0u8; 32];
    for (o, x) in out.as_chunks_mut::<4>().0.iter_mut().zip(h) { *o = x.to_be_bytes(); }
    out
}

#[cfg(test)]
mod tests {
    use super::sha256;

    #[test]
    fn sha256_test_vectors() {
        let hex = |m: &[u8]| sha256(m).iter().map(|b| format!("{b:02x}")).collect::<String>();
        assert_eq!(hex(b""), "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
        assert_eq!(hex(b"abc"), "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
        assert_eq!(
            hex(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"),
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
        );
    }
}
