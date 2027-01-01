//! Rigor next to Lean's own kernel (Lean v4.37.1, `leanchecker`'s replay): the recorded verdict of
//! Lean on random and hand-made declarations, and the recursors that Lean derives for random inductive types.

mod common;
use common::verdicts;
use rigor_kernel::KernelError;
use rigor_parser::{parse_str, ParseError};

fn data(name: &str) -> String {
    let path = format!("{}/tests/data/{name}.gz", env!("CARGO_MANIFEST_DIR"));
    let out = std::process::Command::new("gzip").args(["-dc", &path]).output().expect("run gzip");
    assert!(out.status.success(), "gzip failed");
    String::from_utf8(out.stdout).expect("UTF-8 data")
}

/// Each `=== accept <name>` or `=== reject <name>` starts a case, which follows on the last
/// `=== prelude`. The cases are inductive types (mutual, nested, indexed, universe-polymorphic),
/// projections, structure eta and the usual ways to cheat.
#[test]
fn verdicts_match_lean() {
    let text = data("LeanVerdicts.txt");
    let (mut prelude, mut cases) = (String::new(), Vec::new());
    for block in text.split("=== ").skip(1) {
        let (head, lines) = block.split_once('\n').expect("a header line");
        match head.split_once(' ') {
            None => prelude = lines.to_owned(),
            Some((verdict, name)) => cases.push((name.to_owned(), verdict == "accept", format!("{prelude}{lines}"))),
        }
    }
    assert_eq!(cases.len(), 1538);
    assert_eq!(cases.iter().filter(|c| c.1).count(), 744);
    let threads = std::thread::available_parallelism().map_or(1, |n| n.get());
    std::thread::scope(|sc| {
        for part in cases.chunks(cases.len().div_ceil(threads)) {
            sc.spawn(move || for (name, lean, text) in part {
                for (mode, v) in verdicts(text).into_iter().enumerate() {
                    assert_eq!(v.is_ok(), *lean, "{name}, mode {mode}: Lean {} it, Rigor says {v:?}", if *lean { "accepts" } else { "refuses" });
                }
            });
        }
    });
}

/// 400 random inductive declarations, 47 of them nested, as Lean exports them: with its own recursors,
/// which Rigor compares with the ones it derives.
#[test]
fn recursors_match_lean() {
    let text = data("LeanRecursors.ndjson");
    parse_str(&text).expect("Lean's recursors are the ones Rigor derives");
    // The comparison is real: with two rules of a recursor exchanged, the file is refused.
    let line = text.lines().find(|l| l.contains("\"recs\":[{") && l.matches("\"rhs\":").count() == 2).expect("a recursor with two rules");
    let rhs: Vec<&str> = line.split("\"rhs\":").skip(1).map(|s| s.split('}').next().unwrap()).collect();
    assert_ne!(rhs[0], rhs[1]);
    let swapped = line.replacen(&format!("\"rhs\":{}}}", rhs[1]), &format!("\"rhs\":{}}}", rhs[0]), 1);
    let err = parse_str(&text.replacen(line, &swapped, 1)).expect_err("a rule of another constructor");
    assert!(matches!(err, ParseError::Kernel { err: KernelError::ClaimMismatch(_), .. }), "{err}");
}
