//! End-to-end CLI tests for `rigor-bench` (`--check`, `--audit`, `--inspect`, `--json`, policies).

use std::fs;
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

const BIN: &str = env!("CARGO_BIN_EXE_rigor-bench");

const VALID_WITH_SORRY: &str = "\
0.1.4
1 #NS 0 Nat
2 #NS 1 zero
3 #NS 1 succ
4 #NS 0 Eq
5 #NS 4 refl
6 #NS 0 u
7 #NS 0 propext
8 #NS 0 sorryAx
9 #NS 0 pure_thm
10 #NS 0 sorry_thm
1 #US 0
2 #UP 6
0 #ES 0
1 #ES 1
2 #ES 2
3 #EV 0
4 #EV 1
5 #EC 1
6 #EP #BD 0 5 5
#IND 0 1 1 2 2 5 3 6
7 #EP #BD 0 4 0
8 #EP #BD 0 3 7
9 #EP #BI 0 2 8
10 #EC 4 2
11 #EA 10 4
12 #EA 11 3
13 #EA 12 3
14 #EP #BD 0 3 13
15 #EP #BI 0 2 14
#IND 2 4 9 1 5 15 6
#AX 7 0
16 #EP #BD 0 2 3
#AX 8 16 6
17 #EC 4 1
18 #EC 5 1
19 #ELN 0
20 #EA 17 5
21 #EA 20 19
22 #EA 21 19
23 #EA 18 5
24 #EA 23 19
#THM 9 22 24
25 #EC 8 0
26 #EA 25 22
#THM 10 22 26
";

const ILL_TYPED: &str = "\
0.1.4
1 #NS 0 BadThm
0 #ES 0
1 #US 0
1 #ES 1
#THM 1 1 0
";

fn write_temp(name: &str, content: &str) -> std::path::PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let path = std::env::temp_dir().join(format!("rigor_cli_{name}_{nanos}.export"));
    fs::write(&path, content).expect("write temp fixture");
    path
}

#[test]
fn cli_version_check_audit_inspect_and_policies() {
    let ver = Command::new(BIN).arg("--version").output().unwrap();
    assert!(ver.status.success());
    let ver_out = String::from_utf8(ver.stdout).unwrap();
    assert!(
        ver_out.starts_with("rigor "),
        "unexpected version output: {ver_out}"
    );

    let valid_path = write_temp("valid", VALID_WITH_SORRY);
    let bad_path = write_temp("bad", ILL_TYPED);

    // 1. Default --check preserves CHECK_OK output.
    let out = Command::new(BIN)
        .args(["--check", valid_path.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8(out.stdout).unwrap();
    assert!(stdout.contains("CHECK_OK "), "got: {stdout}");

    // 2. --check --json emits valid structured report.
    let out = Command::new(BIN)
        .args([
            "--check",
            valid_path.to_str().unwrap(),
            "--json",
            "--sequential",
        ])
        .output()
        .unwrap();
    assert!(out.status.success());
    let stdout = String::from_utf8(out.stdout).unwrap();
    assert!(stdout.contains("\"ok\":true"), "got: {stdout}");
    assert!(
        stdout.contains("\"sorry_theorems\":[\"sorry_thm\"]"),
        "got: {stdout}"
    );

    // 3. --check --forbid-sorry fails with exit code 1 and JSON policy_violations.
    let out = Command::new(BIN)
        .args([
            "--check",
            valid_path.to_str().unwrap(),
            "--forbid-sorry",
            "--json",
        ])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(1));
    let stdout = String::from_utf8(out.stdout).unwrap();
    assert!(stdout.contains("\"ok\":false"), "got: {stdout}");
    assert!(stdout.contains("sorryAx"), "got: {stdout}");

    // 4. --audit --decl pure_thm --forbid-sorry PASSES (pure_thm does not use sorryAx!).
    let out = Command::new(BIN)
        .args([
            "--audit",
            valid_path.to_str().unwrap(),
            "--decl",
            "pure_thm",
            "--forbid-sorry",
            "--json",
        ])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8(out.stdout).unwrap();
    assert!(stdout.contains("\"ok\":true"), "got: {stdout}");
    assert!(stdout.contains("\"axioms\":[]"), "got: {stdout}");

    // 5. --audit --decl sorry_thm --forbid-sorry FAILS.
    let out = Command::new(BIN)
        .args([
            "--audit",
            valid_path.to_str().unwrap(),
            "--decl",
            "sorry_thm",
            "--forbid-sorry",
        ])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(1));
    let stderr = String::from_utf8(out.stderr).unwrap();
    assert!(stderr.contains("POLICY_FAIL"), "got: {stderr}");

    // 6. --inspect emits pretty-printed type and dependencies.
    let out = Command::new(BIN)
        .args([
            "--inspect",
            valid_path.to_str().unwrap(),
            "pure_thm",
            "--json",
        ])
        .output()
        .unwrap();
    assert!(out.status.success());
    let stdout = String::from_utf8(out.stdout).unwrap();
    assert!(stdout.contains("\"name\":\"pure_thm\""), "got: {stdout}");
    assert!(stdout.contains("\"kind\":\"theorem\""), "got: {stdout}");
    assert!(stdout.contains("Eq.{1} Nat 0 0"), "got: {stdout}");

    // 7. --why traces shortest dependency chain (found and independent).
    let out = Command::new(BIN)
        .args([
            "--why",
            valid_path.to_str().unwrap(),
            "sorry_thm",
            "sorryAx",
            "--json",
        ])
        .output()
        .unwrap();
    assert!(out.status.success());
    let stdout = String::from_utf8(out.stdout).unwrap();
    assert!(
        stdout.contains("\"found\":true")
            && stdout.contains("\"path\":[\"sorry_thm\",\"sorryAx\"]"),
        "got: {stdout}"
    );

    let out = Command::new(BIN)
        .args([
            "--why",
            valid_path.to_str().unwrap(),
            "pure_thm",
            "sorryAx",
            "--json",
        ])
        .output()
        .unwrap();
    assert!(out.status.success());
    let stdout = String::from_utf8(out.stdout).unwrap();
    assert!(stdout.contains("\"found\":false"), "got: {stdout}");

    // 8. --rdeps and --list filter declarations cleanly.
    let out = Command::new(BIN)
        .args([
            "--rdeps",
            valid_path.to_str().unwrap(),
            "sorryAx",
            "--json",
        ])
        .output()
        .unwrap();
    assert!(out.status.success());
    let stdout = String::from_utf8(out.stdout).unwrap();
    assert!(
        stdout.contains("\"reverse_dependents\":[\"sorry_thm\"]"),
        "got: {stdout}"
    );

    let out = Command::new(BIN)
        .args([
            "--list",
            valid_path.to_str().unwrap(),
            "--kind",
            "theorem",
            "--prefix",
            "pure",
            "--json",
        ])
        .output()
        .unwrap();
    assert!(out.status.success());
    let stdout = String::from_utf8(out.stdout).unwrap();
    assert!(
        stdout.contains("\"count\":1") && stdout.contains("\"name\":\"pure_thm\""),
        "got: {stdout}"
    );

    // 9. Ill-typed export exits 1 cleanly (not panic 101) with human-readable error.
    let out = Command::new(BIN)
        .args(["--check", bad_path.to_str().unwrap(), "--json"])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(1));
    let stdout = String::from_utf8(out.stdout).unwrap();
    assert!(stdout.contains("\"ok\":false"), "got: {stdout}");
    assert!(stdout.contains("BadThm"), "got: {stdout}");
    assert!(stdout.contains("must live in Prop"), "got: {stdout}");

    let _ = fs::remove_file(valid_path);
    let _ = fs::remove_file(bad_path);
}

/// Two wrong theorems among good ones; the second one is about a term that the check makes itself.
const TWO_WRONG: &str = "\
{\"in\":1,\"str\":{\"pre\":0,\"str\":\"P\"}}
{\"in\":2,\"str\":{\"pre\":0,\"str\":\"Q\"}}
{\"in\":3,\"str\":{\"pre\":0,\"str\":\"p\"}}
{\"in\":4,\"str\":{\"pre\":0,\"str\":\"good\"}}
{\"in\":5,\"str\":{\"pre\":0,\"str\":\"wrong_const\"}}
{\"in\":6,\"str\":{\"pre\":0,\"str\":\"wrong_fun\"}}
{\"in\":7,\"str\":{\"pre\":0,\"str\":\"also_good\"}}
{\"ie\":0,\"sort\":0}
{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0}}
{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":2,\"type\":0}}
{\"const\":{\"name\":1,\"us\":[]},\"ie\":1}
{\"const\":{\"name\":2,\"us\":[]},\"ie\":2}
{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":3,\"type\":1}}
{\"const\":{\"name\":3,\"us\":[]},\"ie\":3}
{\"thm\":{\"all\":[4],\"levelParams\":[],\"name\":4,\"type\":1,\"value\":3}}
{\"thm\":{\"all\":[5],\"levelParams\":[],\"name\":5,\"type\":2,\"value\":3}}
{\"bvar\":0,\"ie\":4}
{\"ie\":5,\"lam\":{\"binderInfo\":\"default\",\"body\":4,\"name\":3,\"type\":1}}
{\"thm\":{\"all\":[6],\"levelParams\":[],\"name\":6,\"type\":2,\"value\":5}}
{\"thm\":{\"all\":[7],\"levelParams\":[],\"name\":7,\"type\":1,\"value\":3}}
";

fn run(args: &[&str]) -> (Option<i32>, String, String) {
    let out = Command::new(BIN).args(args).output().unwrap();
    (out.status.code(), String::from_utf8(out.stdout).unwrap(), String::from_utf8(out.stderr).unwrap())
}

#[test]
fn keep_going_lists_every_failure() {
    let path = write_temp("two_wrong", TWO_WRONG);
    let file = path.to_str().unwrap();
    for mode in [&["--threads", "4"][..], &["--sequential"]] {
        let (code, out, err) = run(&[&["--check", file, "--keep-going"], mode].concat());
        assert_eq!((code, out.as_str()), (Some(1), ""));
        assert!(err.contains("2 of 7 declarations failed (2 rejected, 0 not checked to the end)"), "{err}");
        assert!(err.contains("'wrong_const': type mismatch: expected 'Q', got 'P'"), "{err}");
        assert!(err.contains("'wrong_fun': type mismatch: expected 'Q', got 'P -> P'"), "{err}");

        // without the option the first failure ends the check
        let (code, _, err) = run(&[&["--check", file], mode].concat());
        assert_eq!(code, Some(1));
        assert!(err.contains("expected 'Q', got 'P'") && !err.contains("wrong_fun"), "{err}");
    }
    let (code, out, _) = run(&["--check", file, "--keep-going", "--json"]);
    assert_eq!(code, Some(1));
    assert!(out.contains("\"ok\":false") && out.contains("\"failed\":[{\"name\":\"wrong_const\",\"rejected\":true,"), "{out}");
    assert_eq!(out.lines().count(), 1, "{out}");

    let (code, _, err) = run(&["--check", file, "--keep-going", "--max-steps", "0"]);
    assert_eq!(code, Some(1));
    assert!(err.contains("5 of 7 declarations failed (0 rejected, 5 not checked to the end)"), "{err}");
    let _ = fs::remove_file(path);
}

/// Terms that only a worker thread has seen are printed in full, not as ids.
#[test]
fn parallel_errors_name_real_terms() {
    let only_fun: String = TWO_WRONG.lines().filter(|l| !l.contains("\"all\":[5]")).map(|l| l.to_owned() + "\n").collect();
    let path = write_temp("worker_term", &only_fun);
    let (code, _, err) = run(&["--check", path.to_str().unwrap(), "--threads", "4"]);
    assert_eq!(code, Some(1));
    assert!(err.contains("expected 'Q', got 'P -> P'") && !err.contains("<temp"), "{err}");
    let _ = fs::remove_file(path);
}

#[test]
fn options_may_come_before_the_file() {
    let path = write_temp("order", VALID_WITH_SORRY);
    let file = path.to_str().unwrap();
    let (code, out, _) = run(&["--check", "--threads", "2", "--json", file]);
    assert_eq!(code, Some(0));
    assert!(out.contains("\"ok\":true"), "{out}");
    let (code, out, _) = run(&["--inspect", "--json", file, "pure_thm"]);
    assert_eq!(code, Some(0));
    assert!(out.contains("pure_thm"), "{out}");
    for (args, message) in [(&["--check", "--json"][..], "usage"), (&["--check", file, "--bogus"], "unknown option '--bogus'"), (&["--check", file, "--threads"], "requires an integer")] {
        let (code, _, err) = run(args);
        assert_eq!(code, Some(2));
        assert!(err.contains(message), "{err}");
    }
    let _ = fs::remove_file(path);
}

/// `rigor-bench ... | head` keeps the verdict; output lost for another reason is an error.
#[cfg(target_os = "linux")]
#[test]
fn unread_and_unwritable_output() {
    use std::process::Stdio;
    let (good, bad) = (write_temp("pipe_good", VALID_WITH_SORRY), write_temp("pipe_bad", TWO_WRONG));
    for (args, want) in [(vec!["--check", good.to_str().unwrap()], 0), (vec!["--check", bad.to_str().unwrap(), "--json"], 1)] {
        let (reader, writer) = std::io::pipe().unwrap();
        drop(reader);
        let status = Command::new(BIN).args(&args).stdout(writer).stderr(Stdio::null()).status().unwrap();
        assert_eq!(status.code(), Some(want), "{args:?}");
    }
    let full = fs::OpenOptions::new().write(true).open("/dev/full").unwrap();
    let status = Command::new(BIN).args(["--check", good.to_str().unwrap()]).stdout(full).stderr(Stdio::null()).status().unwrap();
    assert_eq!(status.code(), Some(2));
    let _ = (fs::remove_file(good), fs::remove_file(bad));
}
