# Changelog

## [0.5.1] - 2027-01-02

No way to prove `False` is known in 0.5.0, and this release fixes none. It accepts valid declarations
that 0.5.0 refused, refuses one kind that Lean refuses, and needs less time and memory.

### Fixed (valid declarations that were refused)
- `Std` of Lean v4.37.1 ran out of memory. The fingerprint of `Nat.gcd` changed because that release
  packages the proofs inside the definition differently, so the arithmetic shortcut stayed off and two
  proofs about hours and weeks unfolded it on large numbers. Fingerprints now count a theorem, with its
  arguments, only as "a proof". The definitions of Lean v4.29.1 and of v4.35.0 to v4.37.1 are known too.
- A type nested in a type that is itself nested (`inductive T | of : Tree T → T`, where `Tree` contains
  `List (Tree α)`), or nested in a member of a mutual block. Nested types are now expanded as in Lean.
- A nested family that ignores its parameter, and a field whose type mentions the new type but reduces to
  one that does not (`K Nat T` with `K α β := α`).
- Projections from a structure in a mutual block and from a type with indices. Structure eta for the
  structures of a mutual block without recursion, and in the recursors of nested types.

### Fixed (refused by Lean, accepted before)
- A nested type indexed by the type being defined (`X.node : (x : X) → J X x → X`). No proof of `False`
  from it is known.

### Added
- `--keep-going` checks every declaration and lists all that fail, apart from those that only reached a
  limit; with `--json` as the array `failed`.
- A limit on the terms one declaration may create (30 million, 4 million in the browser), so that a
  proof that is too expensive ends as "not checked" instead of filling the memory.
- Tests: 1,538 declarations with the recorded verdict of Lean v4.37.1's kernel, and the recursors that
  Lean derives for 400 random inductive types.

### Changed
- `Init` of Lean v4.37.1 takes about half the time it took with 0.5.0 on 4 cores (13 to 20 s instead of
  29 to 38 s) and 382 MB instead of 428 to 452 MB; on one thread 59 s instead of 75 s.
- Errors found by a worker thread print the terms they are about instead of `<temp expr #…>`.
- `rigor-bench … | head` no longer panics; the exit code is still the verdict. Output that cannot be
  written for another reason is exit code 2. Options may come before the file.
- API: `check_inductive_block` takes the declarations by `&mut` (it no longer copies them for every
  inductive type), `Limits` has the field `max_terms` and `RecursorInfo` the field `major`,
  `Environment::check_deferred_all` is new, and the unused `expr_mentions_fvar` is gone.

## [0.5.0] - 2026-12-24

### Fixed (kernel soundness: each of these let a crafted export prove `False`)
- The recursor of an inductive type in `Sort u` could eliminate into any universe, although the type is
  a proposition for `u = 0`. It now follows Lean's rule and eliminates into `Prop` only, unless the
  type has at most one constructor whose fields are proofs or indices.
- Literal arithmetic was used for anything named `Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.pow`, `Nat.div`,
  `Nat.mod`, `Nat.gcd`, `Nat.log2`, `Nat.beq`, `Nat.ble`, `Nat.land`, `Nat.lor`, `Nat.xor`, `Nat.shiftLeft` or
  `Nat.shiftRight`, whatever its definition. A shortcut is now used only after the definition was
  checked (recursion equations, or the known definitions of Lean v4.33.1 and v4.36.0-rc1).
- `Nat` and `String` literals were accepted for any type of that name, even an empty one.
- A user type named `T._nested_1` was confused with the auxiliary type of a nested inductive `T`, and
  a constructor could mention that name without it being declared.

### Fixed (other rules)
- Mutual and nested inductive types must share one universe; the indices of a constructor's result
  must not mention the type; quotients need Lean's `Eq` and do not replace existing declarations;
  structure eta compares the parameters; `add_decl` takes no ready-made recursors.
- Recursors, field counts and quotient types in the export are compared with the generated ones.
- One NDJSON line holds exactly one record: a theorem beside another key was skipped without a
  message. Duplicate keys, ids defined twice, `partial` definitions and malformed safety flags are errors.
- An axiom counts as standard by its statement (`axiom propext : False` passed
  `--allow-axioms propext`), names with a dot inside a component print as `«a.b»`, and string
  literals carry the axioms of the functions they stand for.
- A file without declarations is an error instead of `CHECK_OK`.

### Added
- Limits on steps, recursion depth, term height and universe size, reported as "not checked, resource
  limit reached" (exit code 1) instead of a stack overflow or an endless loop. `--max-steps N`.
- `--check` lists the axioms in use and warns about `sorryAx`; the browser's `check` returns
  `non_standard_axioms` and `sorry_theorems`.
- `rigor-bench --builtins <file>` shows which arithmetic shortcuts an export justifies.
- Tests: hand-made false proofs in every checking mode, arithmetic against the unfolded definitions
  and a machine-integer model, truncated and mutated exports.

### Changed
- README: the kernel's size, the number of documented mutants and the memory use were out of date.

## [0.4.0] - 2026-12-22

### Fixed (kernel soundness)
- An inductive whose constructor had the same name as its generated recursor (`inductive T | rec : T`)
  was accepted: the recursor `T.rec` silently replaced the constructor `T.rec`, leaving an inductive
  whose constructor entry is a recursor. Generated recursor names are now checked against the block's
  own type and constructor names, and such a block is rejected with `DuplicateDeclaration`.
- A projection over that malformed structure hit `unreachable!` in `infer_proj`, so a crafted export
  could crash the CLI or the browser build. It now returns `InvalidProjection`.
- Found by mutation fuzzing of `Init.Prelude` exports (54k mutated files after the fix, 0 panics);
  regression test `rejects_constructor_named_like_the_generated_recursor` fails on 0.3.0.

## [0.3.0] - 2026-11-27

### Added
- Shortest dependency chain witness tracing (`shortest_dependency_path` in `crates/parser/src/audit.rs`): explains *why* a theorem transitively depends on an axiom or lemma (e.g., tracing the exact lemma chain introducing `sorryAx` or `Classical.choice`) in deterministic sorted order, strictly outside the TCB.
- Direct reverse-dependents query (`reverse_dependents`) and filtered declaration enumeration (`list_decls` with `DeclKind::from_str_name` and dotted prefix filtering).
- New `rigor-bench` CLI commands: `--why <file> <decl> <dep>`, `--rdeps <file> <decl>`, and `--list <file> [--kind K] [--prefix P]` (all supporting `--json`, `--sequential`, and `--threads`).
- New WebAssembly export `why(input, from_name, to_name)` in `web/src/lib.rs`.
- Strict `cargo clippy --workspace --all-targets -- -D warnings` step in `.github/workflows/ci.yml` and Korean documentation (`README.ko.md`).

## [0.2.0] - 2026-11-24

### Added
- Transitive axiom footprint auditing and declaration inspection (`crates/parser/src/audit.rs`):
  computes exact transitive axiom dependencies for any declaration (analogous to Lean's
  `#print axioms`) or across an entire verified environment via reverse-BFS, classifies standard
  axioms (`propext`, `Quot.sound`, `Classical.choice`) vs non-standard/trust-extending axioms
  (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, custom axioms), and enforces
  `--forbid-sorry` and `--allow-axioms` verification policies.
- Bounded, cycle-safe pretty-printer (`crates/parser/src/pretty.rs`) for Lean names, universe
  levels, expressions (with binder-name resolution), and human-readable kernel error diagnostics.
- Extended `rigor-bench` CLI with `--audit <file> [--decl <name>]`, `--inspect <file> <decl>`,
  `--json`, `--sequential`, `--threads <N>`, `--forbid-sorry`, `--allow-axioms <list>`,
  `--version`, and clean non-panicking exit codes.
- New WebAssembly exports in `web/`: `audit(input, decl_name)` and `version()`, while preserving
  the existing `check(input)` signature and schema (now with human-readable error diagnostics).
- Configurable parser resource limits (`ParseLimits`) and `ParseError::LimitExceeded`.

### Changed
- Kernel memory and telescope optimization (`crates/kernel`): batched `Lam`/`Pi`/`Let` telescope
  opening and `infer_only` `App` spines via `instantiate_rev`, batched `Pi`/`Lam` definitional
  equality (`bindings_def_eq`), fast-return guards skipping trivial WHNF and leaf `infer_type`
  cache entries, parent arena intern-map shrinking in `Arena::shrink_for_sharing`, and
  coprime-stride parallel work dispatch in `Environment::check_deferred` with lock-free earliest
  error tracking. Peak RSS drops from 478 MB to 355 MB on parallel `Init` (-25.7%) and from
  696 MB to 547 MB on parallel `Std` (-21.4%).
- Added read-only `Environment::decls()` and `Environment::is_empty()` accessors without
  expanding the Trusted Computing Base beyond ~2,700 lines.

### Security & Hardening
- Hardened `crates/parser` against hostile and malformed `lean4export` inputs: strict JSON
  nesting depth limit, sparse-ID allocation bomb protection, `u32`/`usize` overflow checks,
  rejection of negative/floating-point values outside `mdata`, trailing-token rejection after JSON
  objects, UTF-8-safe JSON escape scanning, bounded `Vec::with_capacity` in text inductive
  directives, `Nat` literal digit limits, and mutual inductive consistency checks (`levelParams`,
  `numParams`, duplicate `cidx`, and orphan constructors).

### Verified
- Full workspace unit, soundness, telescope, parallel differential, audit, hostile-input, and CLI
  tests (37/37 tests), `cargo clippy --workspace --all-targets -- -D warnings`, and
  `wasm32-unknown-unknown` release build.
- Full Lean v4.36.0-rc1 `Init` (58,546 decls, parallel 355 MB / sequential 347 MB) and `Std`
  (96,626 decls, parallel 547 MB), plus full `Std` axiom audit (`--forbid-sorry --allow-axioms
  propext,Quot.sound,Classical.choice`: 68,728 theorems, 0 `sorryAx` dependents).
- Additional mutation round on `Init.Prelude` (28/28 mutants rejected across all 7 operators).

## [0.1.1] - 2026-11-23

### Changed
- The kernel is about 2,600 lines (from about 3,150): shared helpers replace duplicated code
  (one generic intern table, one subexpression walk, shared binder instantiation,
  compact Nat arithmetic with a randomized test against u128, and others). What the kernel
  accepts is unchanged: full Init and Std still verify, and mutation testing (now 1,608 mutants
  over eight rounds) rejects every meaning-changing mutant.

## [0.1.0] - 2026-11-22

First release.

### Features
- Kernel for Lean 4's type theory in safe Rust (`#![forbid(unsafe_code)]`, no dependencies):
  universes, mutual and nested inductive types with generated recursors, definitional equality
  following Lean's `type_checker.cpp` (lazy delta, K-like reduction, quotients, proof
  irrelevance, function and structure eta, unit-like types, big `Nat` literals, string literals,
  `Bool.true` reflection and `eagerReduce`).
- `lean4export` 3.x NDJSON and text-format parser.
- Parallel checking of independent declarations (`rigor-bench --check`), with `RIGOR_THREADS`,
  `RIGOR_SEQUENTIAL` and `RIGOR_TRACE`.
- Browser build in `web/` (the live demo on omakasekim.github.io/rigor).
- Mutation-testing harness in `tools/mutation/`.

### Verified
- Lean v4.36.0-rc1 `Init` (58,546 declarations) in 7.8 s / 478 MB and `Std` (96,626) in
  11.9 s / 696 MB, against `leanchecker --fresh` at 28.7 s / 547 MB and 44.2 s / 928 MB.
- 1,482 mutants over four rounds; every meaning-changing mutant rejected.
