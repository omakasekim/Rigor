//! Every axiom a theorem rests on is reported, and only Lean's real axioms count as standard.

mod common;
use common::*;
use rigor_parser::{audit_environment, check_axiom_policy, check_decl_policy, inspect_decl, lookup_name, parse_str, AuditReport, AxiomPolicy, DeclInspection};

fn policy() -> AxiomPolicy {
    AxiomPolicy { allow_axioms: Some(["propext", "Quot.sound", "Classical.choice"].map(String::from).to_vec()), forbid_sorry: true }
}

fn audit(x: &Ex, decl: &str) -> (AuditReport, DeclInspection) {
    let (env, _) = parse_str(&x.text()).expect("verifies");
    let id = lookup_name(&env, decl).expect("declared");
    (audit_environment(&env), inspect_decl(&env, id).unwrap())
}

/// `axiom <name> : False` and a theorem from it must not pass as one of the standard axioms.
#[test]
fn an_axiom_is_standard_by_statement_not_by_name() {
    for name in ["propext", "Quot.sound", "Classical.choice"] {
        let mut x = Ex::new();
        logic(&mut x);
        let ff = x.c("False");
        x.axiom(name, &[], ff);
        let a = x.c(name);
        x.thm("bad", &[], ff, a);
        let (report, info) = audit(&x, "bad");
        assert_eq!(report.non_standard_axioms, [name]);
        assert_eq!(info.non_standard_axioms, [name]);
        assert!(!check_axiom_policy(&report, &policy()).is_empty(), "{name} : False passed the policy");
        assert!(!check_decl_policy(&info, &policy()).is_empty(), "{name} : False passed the policy");
    }
}

/// The right statement about another `Nonempty` is another axiom:
/// here `Nonempty α` holds for every `α`, so "choice" proves `False`.
#[test]
fn a_standard_axiom_needs_the_real_constants() {
    let build = |honest: bool| {
        let mut x = Ex::new();
        logic(&mut x);
        let u = x.param("u");
        let (su, prop, v0, v1) = (x.sort(u), x.sort(0), x.bvar(0), x.bvar(1));
        let ne = x.cnst("Nonempty", &[u]);
        let ty = x.pi(su, prop);
        let intro = if honest { let r = x.app(ne, &[v1]); let r = x.pi(v0, r); x.pi(su, r) } else { let r = x.app(ne, &[v0]); x.pi(su, r) };
        x.inductive(&["u"], 1, &[("Nonempty", ty, &[("Nonempty.intro", intro)])]);
        let h = x.app(ne, &[v0]);
        let c = x.pi(h, v1);
        let c = x.pi(su, c);
        x.axiom("Classical.choice", &["u"], c);
        let (ff, tt, i) = (x.c("False"), x.c("True"), x.c("True.intro"));
        let (goal, wit) = if honest { (tt, vec![tt, i]) } else { (ff, vec![ff]) };
        let (ch, intro) = (x.cnst("Classical.choice", &[0]), x.cnst("Nonempty.intro", &[0]));
        let w = x.app(intro, &wit);
        let p = x.app(ch, &[goal, w]);
        x.thm("t", &[], goal, p);
        audit(&x, "t")
    };
    let (report, info) = build(true);
    assert!(check_axiom_policy(&report, &policy()).is_empty() && check_decl_policy(&info, &policy()).is_empty());
    let (report, info) = build(false);
    assert!(!check_axiom_policy(&report, &policy()).is_empty() && !check_decl_policy(&info, &policy()).is_empty());
}

/// A single name component with dots in it prints in «», so it cannot pose as `Classical.choice`.
#[test]
fn a_dotted_component_is_not_a_namespace() {
    let mut x = Ex::new();
    logic(&mut x);
    let ff = x.c("False");
    x.name_in(0, "Classical.choice", "Classical.choice");
    x.axiom("Classical.choice", &[], ff);
    let a = x.c("Classical.choice");
    x.thm("bad", &[], ff, a);
    let (report, _) = audit(&x, "bad");
    assert_eq!(report.non_standard_axioms, ["«Classical.choice»"]);
    assert!(!check_axiom_policy(&report, &policy()).is_empty());
}

/// `"a"` abbreviates `String.ofList [Char.ofNat 97]`; if that is built on `sorryAx`, so is
/// every theorem with a string literal in it.
#[test]
fn string_literals_carry_the_axioms_of_their_expansion() {
    let mut x = Ex::new();
    logic(&mut x);
    nat(&mut x);
    list(&mut x);
    eq(&mut x);
    let (type0, n, ch, s, l) = (x.type0(), x.c("Nat"), x.c("Char"), x.c("String"), x.cnst("List", &[0]));
    let mk = x.pi(n, ch);
    x.inductive(&[], 0, &[("Char", type0, &[("Char.ofNat", mk)])]);
    x.inductive(&[], 0, &[("String", type0, &[("String.empty", s)])]);
    let lc = x.app(l, &[ch]);
    let ty = x.pi(lc, s);
    x.axiom("sorryAx", &[], ty);
    let ax = x.c("sorryAx");
    x.def("String.ofList", &[], ty, ax);
    let (one, lit) = (x.lvl(1), x.str_lit("a"));
    let (e, r) = (x.cnst("Eq", &[one]), x.cnst("Eq.refl", &[one]));
    let (t, p) = (x.app(e, &[s, lit, lit]), x.app(r, &[s, lit]));
    x.thm("t", &[], t, p);
    let (report, info) = audit(&x, "t");
    assert_eq!(info.axioms, ["sorryAx"]);
    assert!(info.uses_sorry);
    assert_eq!(report.sorry_theorems, ["t"]);
}
