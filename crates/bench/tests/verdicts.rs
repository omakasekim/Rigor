//! Exit codes: 0 only when something was checked completely.

use std::process::{Command, Output};

const BASE: &str = r#"{"in":1,"str":{"pre":0,"str":"T"}}
{"in":2,"str":{"pre":0,"str":"sorryAx"}}
{"in":3,"str":{"pre":0,"str":"thm"}}
{"ie":0,"sort":0}
{"ie":1,"const":{"name":1,"us":[]}}
{"ie":2,"const":{"name":2,"us":[]}}
"#;

fn check(tag: &str, text: &[u8], extra: &[&str]) -> Output {
    let path = std::env::temp_dir().join(format!("rigor_verdict_{}_{tag}.ndjson", std::process::id()));
    std::fs::write(&path, text).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_rigor-bench")).arg("--check").arg(&path).args(extra).output().unwrap();
    std::fs::remove_file(&path).unwrap();
    out
}

fn all_modes_fail(tag: &str, text: &[u8]) {
    for extra in [&[][..], &["--sequential"], &["--threads", "1"], &["--json"]] {
        let out = check(tag, text, extra);
        assert_eq!(out.status.code(), Some(1), "{tag} {extra:?}: {out:?}");
        assert!(!String::from_utf8_lossy(&out.stdout).contains("CHECK_OK"));
    }
}

#[test]
fn nothing_checked_is_not_ok() {
    all_modes_fail("empty", b"");
    all_modes_fail("only_names", BASE.as_bytes());
    all_modes_fail("only_meta", b"{\"meta\":{}}\n");
    all_modes_fail("not_utf8", b"{\"in\":1,\"str\":{\"pre\":0,\"str\":\"\xff\"}}\n");
    all_modes_fail("binary", &[0u8, 159, 146, 150, 10, 0, 1]);
}

#[test]
fn unsupported_declarations_are_not_ok() {
    let ax = r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}"#;
    for line in [
        r#"{"def":{"hints":"opaque","levelParams":[],"name":3,"safety":"unsafe","type":0,"value":1}}"#,
        r#"{"def":{"hints":"opaque","levelParams":[],"name":3,"safety":"partial","type":0,"value":1}}"#,
        r#"{"opaque":{"isUnsafe":true,"levelParams":[],"name":3,"type":0,"value":1}}"#,
        r#"{"somethingNew":{"name":3}}"#,
        r#"{"ie":3,"newExpr":{"a":1}}"#,
    ] {
        all_modes_fail("unsupported", format!("{BASE}{ax}\n{line}\n").as_bytes());
    }
}

#[test]
fn a_step_limit_is_a_failure_and_sorry_is_shown() {
    let text = format!(
        "{BASE}{}\n{}\n{}\n",
        r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}"#,
        r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":1}}"#,
        r#"{"thm":{"levelParams":[],"name":3,"type":1,"value":2}}"#
    );
    let out = check("sorry", text.as_bytes(), &[]);
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    assert_eq!(out.status.code(), Some(0));
    assert!(stdout.contains("[SORRY]") && stdout.contains("1 theorem(s) are not proved"), "{stdout}");
    assert_eq!(check("sorry", text.as_bytes(), &["--forbid-sorry"]).status.code(), Some(1));
    let out = check("steps", text.as_bytes(), &["--max-steps", "1"]);
    assert_eq!(out.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&out.stderr).contains("not checked, resource limit reached"));
}
