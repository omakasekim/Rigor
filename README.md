# Rigor

An independent proof checker for Lean 4, written in safe Rust. Rigor reads the `lean4export`
NDJSON export of a Lean library and re-checks every declaration with its own small kernel
(the Calculus of Inductive Constructions as Lean implements it), so that a proof can be accepted
only when this second kernel agrees with Lean's.

Live demo: <https://omakasekim.github.io/rigor/> runs the same kernel, compiled to WebAssembly, on
Lean's `Init.Prelude` in the browser, and shows it rejecting a tampered proof.

## Results

Lean v4.36.0-rc1 exports on an Apple M4 MacBook Air (10 cores), peak memory from `/usr/bin/time -l`:

| Library | Declarations | `leanchecker --fresh` | Rigor, parallel | Rigor, one thread |
| :--- | ---: | ---: | ---: | ---: |
| `Init` | 58,546 | 28.7 s, 547 MB | 7.3–8.6 s, 355 MB | 25.1–29.1 s, 347 MB |
| `Std` | 96,626 | 44.2 s, 928 MB | 11.1–12.6 s, 547 MB | 44.9 s, 567 MB |

Rigor's times include parsing the NDJSON export (332 MiB for `Init`, 532 MiB for `Std`);
`leanchecker` reads compiled `.olean` files. Details and history: [BENCHMARKS.md](BENCHMARKS.md).

The table was measured with version 0.2.0 and has not been repeated since. The declaration counts and
file sizes were confirmed for the current code, which verifies both exports. Its peak memory is higher:
453 MB for `Init` in parallel, 410 MB on one thread, and 631 MB for `Std` in parallel. The report of
used axioms, now part of every `--check`, is included in that.

## What the kernel checks

- Universe levels with impredicative `Prop`, universe polymorphism and parameter checks.
- Inductive types, including mutual and nested ones: strict positivity, universe bounds,
  large-elimination rules (a field must be one of the result indices, as in Lean), and
  recursors that Rigor generates itself rather than reading from the export.
- Definitional equality: beta, delta (height-ordered, lazy), zeta, iota, K-like reduction,
  quotients, projections, proof irrelevance, eta for functions and structures, unit-like types,
  `Nat` literals with Lean's arithmetic extensions (big integers), string literals, the
  `Bool.true` reflection fast path and `eagerReduce`, following Lean's `type_checker.cpp`.

Things an export can say that Rigor does not take on trust:

- **Arithmetic shortcuts.** Lean's kernel evaluates `Nat.add 2 2` directly because of the name alone.
  Rigor first checks that `Nat` is Lean's type and that the definition satisfies its recursion
  equations (`add`, `sub`, `mul`, `pow`, `beq`, `ble`, `shiftLeft`, `shiftRight`). `div`, `mod`, `gcd`,
  `log2`, `land`, `lor` and `xor` must be the definitions of Lean v4.33.1 or v4.36.0-rc1, compared by
  SHA-256 together with everything they are built from. In exports of other Lean versions these seven
  are unfolded like ordinary definitions: just as sound, but slow on large numbers, so a proof may
  end as "not checked". `rigor-bench --builtins <file>` shows the state of each.
- **Literals** need Lean's `Nat`, or a `String` whose expansion (`String.ofList [Char.ofNat 97, ...]`)
  has the right type.
- **Recursors and quotients** in the export are compared with the ones Rigor generates.
- **Standard axioms** are recognised by their statement, not by their name.
- `unsafe` and `partial` definitions, and records Rigor does not know, are errors.

A declaration that needs too many steps or too much depth is reported as "not checked, resource limit
reached" with exit code 1. A file without declarations is an error too. An export cut off at the end
of a line is a valid shorter export: compare the declaration count if that matters.

## Design

- `crates/kernel` is the trusted part: about 3,300 lines of code (without comments and unit tests)
  with `#![forbid(unsafe_code)]` and no third-party crates. Expressions are hash-consed into 16-byte nodes in an arena; batched binder
  telescopes and coprime-stride work dispatch let worker threads check independent declarations in
  parallel against a shared read-only arena with low peak memory.
- `crates/parser` reads `lean4export` 3.x NDJSON and the older text format with defensive parser
  limits (`ParseLimits`), admits declarations through the kernel, and provides post-verification
  transitive axiom auditing (`audit`) and bounded pretty-printing (`pretty`) outside the TCB.
- `crates/bench` is the command-line checker, axiom auditor, inspector, and benchmark suite
  (`rigor-bench`).
- `web/` builds the browser module (`wasm-bindgen`, single-threaded) exporting `check(input)`,
  `audit(input, decl_name)`, `why(input, from_name, to_name)` and `version()`. It gives the verdicts
  of the command line, except that the small browser stack makes it give up earlier on deeply
  nested terms (height 2,000 instead of 60,000).
- `tools/mutation/` corrupts exports on purpose and re-checks them. `tools/mutation/REPORT.md`
  documents 1,440 mutants (swapped proofs, universe changes, broken definitions, altered inductive
  types); the 5 accepted ones were reviewed there and found harmless. Random mutation did not find
  the soundness bugs fixed after 0.4.0 (see the changelog): those needed exports written by hand,
  which are now tests in `crates/parser/tests/false_proofs.rs`.

## Usage

```sh
cargo test --workspace
cargo build --release -p rigor-bench

# Verify exports (parallel by default, or sequential / bounded thread count)
./target/release/rigor-bench --check Init.ndjson
./target/release/rigor-bench --check Init.ndjson --sequential
./target/release/rigor-bench --check Init.ndjson --threads 4 --json
./target/release/rigor-bench --check Init.ndjson --max-steps 100000000   # give up sooner
./target/release/rigor-bench --builtins Init.ndjson                       # arithmetic shortcuts in use
RIGOR_TRACE=1000 ./target/release/rigor-bench --check Std.ndjson   # report declarations over 1 s

# Verify and audit transitive axiom footprints (equivalent to #print axioms)
./target/release/rigor-bench --audit Std.ndjson --forbid-sorry \
  --allow-axioms propext,Quot.sound,Classical.choice
./target/release/rigor-bench --audit Init.Prelude.ndjson --decl Eq.symm --json

# Verify and inspect a single declaration (kind, type, direct dependencies, axioms)
./target/release/rigor-bench --inspect Init.Prelude.ndjson Eq.symm

# Trace the shortest dependency witness chain between any two declarations/axioms
./target/release/rigor-bench --why Std.ndjson MyTheorem Classical.choice --json

# List direct reverse dependents or filter verified declarations by kind & prefix
./target/release/rigor-bench --rdeps Init.Prelude.ndjson Eq
./target/release/rigor-bench --list Init.Prelude.ndjson --kind theorem --prefix Eq. --json
```

### Browser / WebAssembly build

```sh
cargo build --release --target wasm32-unknown-unknown --manifest-path web/Cargo.toml
```

WASM exports:
- `check(input: &str) -> String`: verifies an export and returns JSON with counts, the non-standard axioms and the theorems that use `sorryAx`, or a formatted error.
- `audit(input: &str, decl_name: &str) -> String`: verifies and audits the full environment (empty `decl_name`) or one declaration's transitive axiom footprint.
- `why(input: &str, from_name: &str, to_name: &str) -> String`: verifies and returns the shortest dependency chain from `from_name` to `to_name`.
- `version() -> String`: returns the Rigor package version (`0.4.0`).

Exports come from [lean4export](https://github.com/leanprover/lean4export):
`lake env lean4export Init > Init.ndjson`.

## License

MIT, see [LICENSE](LICENSE).
