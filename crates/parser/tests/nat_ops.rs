//! The arithmetic shortcuts against the definitions they stand for, on Lean's own definitions
//! (exports of the `Nat` operations of Lean v4.33.1 and v4.36.0-rc1).

mod common;
use common::verdicts;

const OPS: [&str; 15] = ["log2", "add", "sub", "mul", "pow", "div", "mod", "gcd", "beq", "ble", "land", "lor", "xor", "shiftLeft", "shiftRight"];

fn export(version: &str) -> String {
    let path = format!("{}/tests/data/NatOps.{version}.ndjson.gz", env!("CARGO_MANIFEST_DIR"));
    let out = std::process::Command::new("gzip").args(["-dc", &path]).output().expect("run gzip");
    assert!(out.status.success(), "gzip failed");
    String::from_utf8(out.stdout).expect("UTF-8 export")
}

/// The value of `op a b` in plain machine arithmetic.
fn model(op: &str, a: u128, b: u128) -> u128 {
    match op {
        "log2" => a.checked_ilog2().unwrap_or(0) as u128,
        "add" => a + b,
        "sub" => a.saturating_sub(b),
        "mul" => a * b,
        "pow" => a.pow(b as u32),
        "div" => a.checked_div(b).unwrap_or(0),
        "mod" => a.checked_rem(b).unwrap_or(a),
        "gcd" => { let (mut a, mut b) = (a, b); while b != 0 { (a, b) = (b, a % b); } a }
        "beq" => (a == b) as u128,
        "ble" => (a <= b) as u128,
        "land" => a & b,
        "lor" => a | b,
        "xor" => a ^ b,
        "shiftLeft" => a << b,
        _ => a >> b,
    }
}

struct Lines { text: String, names: usize, exprs: usize }

impl Lines {
    fn new(text: String) -> Self {
        let max = |key: &str| {
            text.lines().filter_map(|l| {
                let i = l.find(key)? + key.len();
                l[i..].split(|c: char| !c.is_ascii_digit()).next()?.parse::<usize>().ok()
            }).max().unwrap()
        };
        let (names, exprs) = (max("\"in\":"), max("\"ie\":"));
        Lines { text, names, exprs }
    }
    /// Id of the top-level name `s`, or of `Nat.<s>`.
    fn name(&mut self, pre: usize, s: &str) -> usize {
        let body = format!("\"str\":{{\"pre\":{pre},\"str\":\"{s}\"}}}}");
        if let Some(l) = self.text.lines().find(|l| l.starts_with("{\"in\":") && l.ends_with(&body)) {
            return l[6..].split(',').next().unwrap().parse().unwrap();
        }
        self.names += 1;
        self.text += &format!("{{\"in\":{},{body}\n", self.names);
        self.names
    }
    fn expr(&mut self, body: String) -> usize {
        self.exprs += 1;
        self.text += &format!("{{\"ie\":{},{body}}}\n", self.exprs);
        self.exprs
    }
    fn app(&mut self, f: usize, args: &[usize]) -> usize {
        args.iter().fold(f, |f, a| self.expr(format!("\"app\":{{\"arg\":{a},\"fn\":{f}}}")))
    }
    /// `theorem : Eq (op a b) value := Eq.refl value` for each case.
    fn facts(&mut self, op_name: &str, op: &str, cases: &[(u128, u128, u128)]) {
        let (nat, eq, boolean) = (self.name(0, "Nat"), self.name(0, "Eq"), self.name(0, "Bool"));
        let (refl, opn, t, f) = (self.name(eq, "refl"), self.name(nat, op_name), self.name(boolean, "true"), self.name(boolean, "false"));
        let is_test = matches!(op, "beq" | "ble");
        self.text += "{\"il\":900001,\"succ\":0}\n";
        let c = |x: &mut Self, n: usize, us: &str| x.expr(format!("\"const\":{{\"name\":{n},\"us\":[{us}]}}"));
        let (ty, eqc, reflc, opc) = (c(self, if is_test { boolean } else { nat }, ""), c(self, eq, "900001"), c(self, refl, "900001"), c(self, opn, ""));
        let (tc, fc) = (c(self, t, ""), c(self, f, ""));
        for (i, &(a, b, v)) in cases.iter().enumerate() {
            let lit = |x: &mut Self, n: u128| x.expr(format!("\"natVal\":\"{n}\""));
            let (la, lb) = (lit(self, a), lit(self, b));
            let call = if op == "log2" { self.app(opc, &[la]) } else { self.app(opc, &[la, lb]) };
            let val = if is_test { if v == 1 { tc } else { fc } } else { lit(self, v) };
            let stmt = self.app(eqc, &[ty, call, val]);
            let proof = self.app(reflc, &[ty, val]);
            let n = self.name(0, &format!("fact_{i}"));
            self.text += &format!("{{\"thm\":{{\"all\":[{n}],\"levelParams\":[],\"name\":{n},\"type\":{stmt},\"value\":{proof}}}}}\n");
        }
    }
}

/// The export with `Nat.<op>` renamed to `Nat.<op>X`: same definition, no shortcut.
fn without_shortcut(text: &str, op: &str) -> String {
    let nat = text.lines().find(|l| l.ends_with("\"str\":{\"pre\":0,\"str\":\"Nat\"}}")).unwrap();
    let nat: usize = nat[6..].split(',').next().unwrap().parse().unwrap();
    let mut out = String::new();
    for l in text.lines() {
        if l.ends_with(&format!("\"str\":{{\"pre\":{nat},\"str\":\"{op}\"}}}}")) {
            out += &l.replace(&format!("\"{op}\""), &format!("\"{op}X\""));
        } else {
            out += l;
        }
        out.push('\n');
    }
    out
}

fn small_cases(op: &str) -> Vec<(u128, u128, u128)> {
    let mut v = Vec::new();
    for a in [0u128, 1, 2, 3, 5, 7, 8, 12] {
        for b in [0u128, 1, 2, 3, 4, 9] {
            if op == "log2" && b > 0 || op == "pow" && b > 3 { continue; }
            v.push((a, b, model(op, a, b)));
        }
    }
    v
}

#[test]
fn shortcuts_agree_with_the_unfolded_definitions() {
    for version in ["v4.36.0-rc1", "v4.33.1"] {
        let base = export(version);
        for op in OPS {
            // The export itself does arithmetic on large numbers with these two; their
            // definitions are examined by the kernel, equation by equation.
            if matches!(op, "add" | "ble") { continue; }
            let cases = small_cases(op);
            let mut fast = Lines::new(base.clone());
            fast.facts(op, op, &cases);
            assert_eq!(verdicts(&fast.text)[0], Ok(()), "{version} Nat.{op} with the shortcut");
            let mut slow = Lines::new(without_shortcut(&base, op));
            slow.facts(&format!("{op}X"), op, &cases);
            assert_eq!(verdicts(&slow.text)[0], Ok(()), "{version} Nat.{op} by unfolding");
        }
    }
}

#[test]
fn shortcuts_agree_with_wide_arithmetic_and_reject_wrong_values() {
    let base = export("v4.36.0-rc1");
    let (m, n) = ((1u128 << 64) - 1, 1_000_000_007u128);
    for op in OPS {
        let args: &[(u128, u128)] = match op {
            "pow" => &[(3, 70), (0, 5), (1, 90)],
            "shiftLeft" => &[(5, 100), (0, 100)],
            "shiftRight" => &[(m * n, 64), (m, 127)],
            "mul" => &[(m, m), (m, 0)],
            _ => &[(m * n, m), (m, m * n), (m * n, 0), (0, m), (m * n, m * n)],
        };
        let cases: Vec<_> = args.iter().map(|&(a, b)| (a, b, model(op, a, b))).collect();
        let mut x = Lines::new(base.clone());
        x.facts(op, op, &cases);
        assert_eq!(verdicts(&x.text)[0], Ok(()), "Nat.{op}");
        let (a, b, v) = cases[0];
        let wrong = if matches!(op, "beq" | "ble") { 1 - v } else { v + 1 };
        let mut x = Lines::new(base.clone());
        x.facts(op, op, &[(a, b, wrong)]);
        for v in verdicts(&x.text) { assert!(v.is_err(), "accepted a wrong value of Nat.{op}"); }
    }
}

/// A result too large to compute, or an exponent that no memory holds, ends with an error.
#[test]
fn huge_results_end_cleanly() {
    let base = export("v4.36.0-rc1");
    for (op, a, b) in [("pow", 2, u128::MAX), ("pow", 7, 1 << 40), ("shiftLeft", 1, u128::MAX), ("shiftLeft", 3, 1 << 50)] {
        let mut x = Lines::new(base.clone());
        x.facts(op, op, &[(a, b, 1)]);
        for v in verdicts(&x.text) { assert!(v.is_err(), "Nat.{op} {a} {b} = 1 accepted"); }
    }
    let mut x = Lines::new(base.clone());
    x.facts("pow", "pow", &[(0, u128::MAX, 0), (1, u128::MAX, 1)]);
    assert_eq!(verdicts(&x.text)[0], Ok(()), "0 and 1 to a huge power");
    let mut x = Lines::new(base);
    x.facts("shiftRight", "shiftRight", &[(12345, u128::MAX, 0)]);
    assert_eq!(verdicts(&x.text)[0], Ok(()), "huge right shift");
}
