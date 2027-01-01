//! Global environment storing verified declarations and supporting lock-free parallel checking.

use std::sync::Arc;

use crate::arena::{Arena, ExprData, ExprId, NameId};
use crate::check::TypeChecker;
use crate::error::KernelError;
use crate::expr::any_subexpr;
use crate::hash::FxHashMap;
use crate::inductive::{check_inductive_block, InductiveSpec};

/// Delta-reduction hint, matching Lean 4's `ReducibilityHints`.
#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub enum ReducibilityHint {
    Opaque,
    Abbrev,
    Regular(u32),
}

#[derive(Debug, Clone)]
pub struct InductiveInfo {
    pub name: NameId, pub level_params: Box<[NameId]>, pub ty: ExprId,
    pub num_params: u32, pub num_indices: u32, pub all: Box<[NameId]>, pub ctors: Box<[NameId]>,
    pub is_rec: bool, pub is_prop: bool, pub can_elim_large: bool,
}

#[derive(Debug, Clone)]
pub struct ConstructorInfo {
    pub name: NameId, pub ind_name: NameId, pub level_params: Box<[NameId]>,
    pub ty: ExprId, pub num_params: u32, pub num_fields: u32,
}

#[derive(Debug, Clone)]
pub struct RecursorRule { pub ctor_name: NameId, pub num_fields: u32, pub rhs: ExprId }

#[derive(Debug, Clone)]
pub struct RecursorInfo {
    pub name: NameId, pub level_params: Box<[NameId]>, pub ty: ExprId, pub all: Box<[NameId]>,
    /// The inductive type it eliminates: a member of `all`, or the type a member is nested in.
    pub major: NameId,
    pub num_params: u32, pub num_indices: u32, pub num_motives: u32, pub num_minors: u32,
    pub rules: Box<[RecursorRule]>, pub k: bool,
}

#[derive(Debug, Clone)]
pub enum Declaration {
    Axiom { name: NameId, level_params: Box<[NameId]>, ty: ExprId },
    Definition { name: NameId, level_params: Box<[NameId]>, ty: ExprId, val: ExprId, hint: ReducibilityHint },
    Theorem { name: NameId, level_params: Box<[NameId]>, ty: ExprId, val: ExprId },
    Opaque { name: NameId, level_params: Box<[NameId]>, ty: ExprId, val: ExprId },
    Inductive(InductiveInfo),
    Constructor(ConstructorInfo),
    Recursor(RecursorInfo),
    Quot { name: NameId, level_params: Box<[NameId]>, ty: ExprId, kind: QuotKind },
}

#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub enum QuotKind { Type, Ctor, Lift, Ind }

/// The same field of whichever declaration kind `$d` is.
macro_rules! decl_field {
    ($d:expr, $f:ident) => {
        match $d {
            Declaration::Axiom { $f, .. } | Declaration::Definition { $f, .. } | Declaration::Theorem { $f, .. }
            | Declaration::Opaque { $f, .. } | Declaration::Quot { $f, .. } => $f,
            Declaration::Inductive(i) => &i.$f,
            Declaration::Constructor(c) => &c.$f,
            Declaration::Recursor(r) => &r.$f,
        }
    };
}

impl Declaration {
    #[inline]
    pub fn name(&self) -> NameId { *decl_field!(self, name) }
    #[inline]
    pub fn level_params(&self) -> &[NameId] { decl_field!(self, level_params) }
    #[inline]
    pub fn ty(&self) -> ExprId { *decl_field!(self, ty) }

    #[inline]
    pub fn delta_value(&self) -> Option<(ExprId, u64)> {
        match self {
            Declaration::Definition { val, hint, .. } => match hint {
                ReducibilityHint::Opaque => None,
                ReducibilityHint::Abbrev => Some((*val, u64::MAX)),
                ReducibilityHint::Regular(h) => Some((*val, (*h as u64) + 1)),
            },
            Declaration::Theorem { val, .. } => Some((*val, 0)),
            _ => None,
        }
    }
}

/// Mutable environment used while sequentially building and verifying declarations.
#[derive(Debug, Default)]
pub struct Environment {
    pub arena: Arena,
    pub(crate) decls: FxHashMap<NameId, Declaration>,
    /// Deferred checking (see [`Environment::set_deferred_checking`]): admitted but not yet
    /// type-checked axioms, definitions, theorems and opaques, in admission order.
    defer: bool,
    deferred: Vec<NameId>,
}

impl Environment {
    pub fn new() -> Self { Self { arena: Arena::new(), decls: FxHashMap::default(), defer: false, deferred: Vec::new() } }
    #[inline]
    pub fn get(&self, name: NameId) -> Option<&Declaration> { self.decls.get(&name) }
    #[inline]
    pub fn len(&self) -> usize { self.decls.len() }
    #[inline]
    pub fn is_empty(&self) -> bool { self.decls.is_empty() }
    #[inline]
    pub fn decls(&self) -> &FxHashMap<NameId, Declaration> { &self.decls }

    /// Compute Lean 4-style definition height: `1 + max(height of referenced definitions)`.
    pub fn compute_height(&self, expr: ExprId) -> u32 {
        let mut h = 0;
        any_subexpr(&self.arena, expr, |_, _| false, |d| {
            if let ExprData::Const(n, _) = d {
                if let Some(Declaration::Definition { hint: ReducibilityHint::Regular(x), .. }) = self.decls.get(n) { h = h.max(*x); }
            }
            false
        });
        h.saturating_add(1)
    }

    /// Type-check and insert a declaration into the global environment.
    pub fn add_decl(&mut self, mut decl: Declaration) -> Result<(), KernelError> {
        let name = decl.name();
        if self.decls.contains_key(&name) { return Err(KernelError::DuplicateDeclaration(name)); }
        if let Declaration::Definition { val, hint: hint @ ReducibilityHint::Regular(0), .. } = &mut decl {
            *hint = ReducibilityHint::Regular(self.compute_height(*val));
        }
        // The other kinds come from `add_inductive` and `add_quot`, which build them; a recursor or
        // constructor handed in ready-made could have any rules.
        let (ty, val) = match &decl {
            Declaration::Axiom { ty, .. } => (*ty, None),
            Declaration::Definition { ty, val, .. } | Declaration::Theorem { ty, val, .. } | Declaration::Opaque { ty, val, .. } => (*ty, Some(*val)),
            _ => return Err(KernelError::InvalidInductive("only the kernel can add inductive types and quotients".into())),
        };
        self.require_shallow([ty].into_iter().chain(val))?;
        if self.defer {
            // Admit now, type-check later in `check_deferred`. Requiring every referenced constant
            // to exist already rules out self-reference and forward references, so the later
            // check sees exactly the environment a sequential check would have seen.
            self.require_known_consts(ty)?;
            if let Some(v) = val { self.require_known_consts(v)?; }
            self.decls.insert(name, decl);
            self.deferred.push(name);
            self.arena.reset_limits(); // the terms of the next declaration count from here
        } else {
            let mark = self.arena.mark();
            self.arena.reset_limits();
            let res = TypeChecker::new(&self.decls, &mut self.arena).check_decl(&decl);
            // An error names terms made during the check; keep them, so that it can be printed.
            if res.is_ok() { self.arena.rewind(mark); }
            self.arena.reset_limits();
            res?;
            self.decls.insert(name, decl);
        }
        self.note_builtin(name);
        Ok(())
    }

    /// Terms at the height limit could not be checked; say so before recursing into them.
    fn require_shallow(&self, terms: impl IntoIterator<Item = ExprId>) -> Result<(), KernelError> {
        let max = self.arena.limits.max_height;
        if terms.into_iter().any(|e| self.arena.get_expr_meta(e).height > max) { return Err(KernelError::ResourceLimit("term nested too deeply")); }
        Ok(())
    }

    /// Validate an inductive (or mutual inductive) block, enforce strict positivity and
    /// predicativity, generate constructors and recursors, and insert them atomically.
    pub fn add_inductive(&mut self, spec: InductiveSpec) -> Result<(), KernelError> {
        self.require_shallow(spec.types.iter().flat_map(|t| std::iter::once(t.ty).chain(t.ctors.iter().map(|c| c.1))))?;
        self.arena.reset_limits();
        let res = check_inductive_block(&mut self.decls, &mut self.arena, &spec);
        let halted = self.arena.halted();
        self.arena.reset_limits();
        if let Some(why) = halted { return Err(KernelError::ResourceLimit(why)); }
        for d in res? {
            self.decls.insert(d.name(), d);
        }
        for t in &spec.types { self.note_builtin(t.name); }
        // `Char.ofNat` and `String.mk` can be constructors
        for (c, _) in spec.types.iter().flat_map(|t| &t.ctors) { self.note_builtin(*c); }
        Ok(())
    }

    /// Compare what an export says about a generated constant (a recursor or a quotient
    /// primitive) with the one the kernel generated: same type and same computation rules
    /// up to the names of variables and universe parameters.
    pub fn check_claim(&mut self, name: NameId, level_params: &[NameId], ty: ExprId, rules: Option<(bool, &[RecursorRule])>) -> Result<(), KernelError> {
        let bad = KernelError::ClaimMismatch(name);
        let (own_params, mut pairs) = match self.decls.get(&name) {
            Some(Declaration::Quot { level_params, ty: own, .. }) if rules.is_none() => (level_params.clone(), vec![(ty, *own)]),
            Some(Declaration::Recursor(r)) => {
                let mut pairs = vec![(ty, r.ty)];
                if let Some((k, rules)) = rules {
                    if k != r.k || rules.len() != r.rules.len() { return Err(bad); }
                    for (c, o) in rules.iter().zip(r.rules.iter()) {
                        if c.ctor_name != o.ctor_name || c.num_fields != o.num_fields { return Err(bad); }
                        pairs.push((c.rhs, o.rhs));
                    }
                }
                (r.level_params.clone(), pairs)
            }
            _ => return Err(bad),
        };
        crate::check::check_unique_params(level_params)?;
        if level_params.len() != own_params.len() { return Err(bad); }
        self.require_shallow(pairs.iter().map(|p| p.0))?;
        for (claim, _) in &pairs { crate::expr::expr_check_level_params(&self.arena, *claim, level_params)?; }
        let mark = self.arena.mark();
        self.arena.reset_limits();
        let own: Vec<_> = own_params.iter().map(|&p| self.arena.lvl_param(p)).collect();
        let mut tc = TypeChecker::new(&self.decls, &mut self.arena);
        let same = pairs.drain(..).all(|(claim, ours)| {
            let claim = crate::expr::instantiate_level_params(tc.arena, claim, level_params, &own);
            crate::expr::alpha_eq(tc.arena, claim, ours)
                || (tc.infer_type(claim).is_ok() && tc.is_def_eq(claim, ours).unwrap_or(false))
        });
        let halted = self.arena.halted();
        self.arena.rewind(mark);
        self.arena.reset_limits();
        match halted {
            Some(why) => Err(KernelError::ResourceLimit(why)),
            None if same => Ok(()),
            None => Err(bad),
        }
    }

    /// Register Lean 4's four quotient primitives (`Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`).
    /// Requires `Eq` to already be declared in the environment.
    pub fn add_quot(&mut self) -> Result<(), KernelError> {
        use crate::arena::BinderInfo::{Default as BD, Implicit as BI};
        let eq_n = self.arena.name_from_path("Eq");
        let q_n = self.arena.name_from_path("Quot");
        let qmk_n = self.arena.name_from_path("Quot.mk");
        let qlift_n = self.arena.name_from_path("Quot.lift");
        let qind_n = self.arena.name_from_path("Quot.ind");
        if matches!(self.decls.get(&q_n), Some(Declaration::Quot { .. })) {
            return Ok(()); // the export has one record for each of the four constants
        }
        if let Some(&n) = [q_n, qmk_n, qlift_n, qind_n].iter().find(|n| self.decls.contains_key(n)) {
            return Err(KernelError::DuplicateDeclaration(n));
        }
        let u = self.arena.name_from_path("u");
        let v = self.arena.name_from_path("v");
        let (lu, lv) = (self.arena.lvl_param(u), self.arena.lvl_param(v));
        let (su, sv, prop) = (self.arena.sort(lu), self.arena.sort(lv), self.arena.prop());
        let (b0, b1, b2, b3, b4) = (
            self.arena.bvar(0), self.arena.bvar(1), self.arena.bvar(2), self.arena.bvar(3), self.arena.bvar(4),
        );
        let q_u = self.arena.const_(q_n, [lu]);
        let qmk_u = self.arena.const_(qmk_n, [lu]);
        let eq_v = self.arena.const_(eq_n, [lv]);
        // Right-nested anonymous Pi types: pis([(bi, A), (bi', B)], C) = (A) -> (B) -> C.
        let pis = |a: &mut Arena, bs: &[(crate::arena::BinderInfo, ExprId)], body: ExprId| {
            bs.iter().rev().fold(body, |acc, &(bi, ty)| a.pi(Arena::ANONYMOUS, bi, ty, acc))
        };
        let r_ty = pis(&mut self.arena, &[(BD, b0), (BD, b1)], prop);
        // Quot.{u} : {α : Sort u} → (r : α → α → Prop) → Sort u
        let q_ty = pis(&mut self.arena, &[(BI, su), (BD, r_ty)], su);
        // Quot.mk.{u} : {α : Sort u} → (r : α → α → Prop) → α → Quot.{u} α r
        let ret = self.arena.app_n(q_u, &[b2, b1]);
        let qmk_ty = pis(&mut self.arena, &[(BI, su), (BD, r_ty), (BD, b1)], ret);
        // Quot.lift.{u,v} : {α : Sort u} → {r : α → α → Prop} → {β : Sort v} → (f : α → β)
        //   → (∀ a b, r a b → Eq.{v} β (f a) (f b)) → Quot.{u} α r → β
        // Under (α:#6, r:#5, β:#4, f:#3, a:#2, b:#1, _:#0): Eq.{v} β (f a) (f b)
        let (fa, fb) = (self.arena.app(b3, b2), self.arena.app(b3, b1));
        let eq_fafb = self.arena.app_n(eq_v, &[b4, fa, fb]);
        let rab = self.arena.app_n(b4, &[b1, b0]);
        let resp = pis(&mut self.arena, &[(BD, b3), (BD, b4), (BD, rab)], eq_fafb);
        let f_ty = pis(&mut self.arena, &[(BD, b2)], b1);
        let q_ar = self.arena.app_n(q_u, &[b4, b3]);
        let qlift_ty = pis(&mut self.arena, &[(BI, su), (BI, r_ty), (BI, sv), (BD, f_ty), (BD, resp), (BD, q_ar)], b3);
        // Quot.ind.{u} : {α : Sort u} → {r : α → α → Prop} → {β : Quot.{u} α r → Prop}
        //   → (∀ a, β (Quot.mk α r a)) → ∀ q, β q
        let q_ar_2 = self.arena.app_n(q_u, &[b1, b0]);
        let beta_ty = pis(&mut self.arena, &[(BD, q_ar_2)], prop);
        let mk_a = self.arena.app_n(qmk_u, &[b3, b2, b0]);
        let b_mka = self.arena.app(b1, mk_a);
        let all_a = pis(&mut self.arena, &[(BD, b2)], b_mka);
        let q_ar_4 = self.arena.app_n(q_u, &[b3, b2]);
        let bq = self.arena.app(b2, b0);
        let qind_ty = pis(&mut self.arena, &[(BI, su), (BI, r_ty), (BI, beta_ty), (BD, all_a), (BD, q_ar_4)], bq);

        // `Quot.lift` states its condition with `Eq`, so that must be Lean's equality:
        // inductive Eq.{u} : {α : Sort u} → α → α → Prop | refl : ∀ {α} (a : α), Eq a a
        let eq_ty = pis(&mut self.arena, &[(BI, su), (BD, b0), (BD, b1)], prop);
        let eq_u = self.arena.const_(eq_n, [lu]);
        let eq_aa = self.arena.app_n(eq_u, &[b1, b0, b0]);
        let refl_ty = pis(&mut self.arena, &[(BI, su), (BD, b0)], eq_aa);
        let Some(Declaration::Inductive(eq)) = self.decls.get(&eq_n) else { return Err(KernelError::UnknownConstant(eq_n)) };
        let eq_ctor = eq.ctors.first().and_then(|c| self.decls.get(c)).map(Declaration::ty);
        let (eq_params, eq_n_ctors, eq_own) = (eq.level_params.clone(), eq.ctors.len(), eq.ty);
        let eq_ok = eq_params.len() == 1 && eq_n_ctors == 1 && [(Some(eq_own), eq_ty), (eq_ctor, refl_ty)].into_iter().all(|(own, want)| {
            let Some(own) = own else { return false };
            let own = crate::expr::instantiate_level_params(&mut self.arena, own, &eq_params, &[lu]);
            crate::expr::alpha_eq(&mut self.arena, own, want)
        });
        if !eq_ok { return Err(KernelError::InvalidInductive("quotients need Lean's Eq".into())); }

        self.arena.reset_limits();
        let decls = [
            Declaration::Quot { name: q_n, level_params: Box::new([u]), ty: q_ty, kind: QuotKind::Type },
            Declaration::Quot { name: qmk_n, level_params: Box::new([u]), ty: qmk_ty, kind: QuotKind::Ctor },
            Declaration::Quot { name: qlift_n, level_params: Box::new([u, v]), ty: qlift_ty, kind: QuotKind::Lift },
            Declaration::Quot { name: qind_n, level_params: Box::new([u]), ty: qind_ty, kind: QuotKind::Ind },
        ];
        let mut inserted = Vec::with_capacity(4);
        for d in decls {
            let check = {
                let mut tc = TypeChecker::new(&self.decls, &mut self.arena);
                tc.check_decl(&d)
            };
            if let Err(e) = check {
                for n in inserted {
                    self.decls.remove(&n);
                }
                return Err(e);
            }
            let n = d.name();
            self.decls.insert(n, d);
            inserted.push(n);
        }
        Ok(())
    }

    /// Defer type-checking of axioms, definitions, theorems and opaques until
    /// [`Environment::check_deferred`], which checks them in parallel. Inductives and quotients
    /// are still checked immediately. The environment must not be trusted until
    /// `check_deferred` has returned `Ok`.
    pub fn set_deferred_checking(&mut self, on: bool) { self.defer = on; }

    fn require_known_consts(&self, e: ExprId) -> Result<(), KernelError> {
        let (mut missing, mut literal) = (None, None);
        any_subexpr(&self.arena, e, |_, _| false, |d| {
            if let ExprData::Lit(l) = d {
                // a literal stands for constants too (`Nat.succ`, `String.ofList`, ...)
                literal = literal.take().or(crate::check::literal_type(&self.arena, *l).err());
                return literal.is_some();
            }
            let (ExprData::Const(n, _) | ExprData::Proj { struct_name: n, .. }) = d else { return false };
            if !self.decls.contains_key(n) { missing = Some(*n); }
            missing.is_some()
        });
        if let Some(err) = literal { return Err(err); }
        missing.map_or(Ok(()), |n| Err(KernelError::UnknownConstant(n)))
    }

    /// Type-check every deferred declaration on `threads` worker threads (each declaration in its
    /// own scratch arena over the shared, read-only environment). On failure returns the
    /// earliest failing declaration in admission order; the environment is then unusable.
    pub fn check_deferred(&mut self, threads: usize) -> Result<(), (NameId, KernelError)> {
        self.run_deferred(threads, false).into_iter().next().map_or(Ok(()), Err)
    }

    /// Like [`Environment::check_deferred`], but checks every declaration and returns all that
    /// failed, in admission order. The environment is verified only if there are none.
    pub fn check_deferred_all(&mut self, threads: usize) -> Vec<(NameId, KernelError)> { self.run_deferred(threads, true) }

    fn run_deferred(&mut self, threads: usize, all: bool) -> Vec<(NameId, KernelError)> {
        use std::sync::atomic::{AtomicUsize, Ordering};
        let pending = std::mem::take(&mut self.deferred);
        let n = pending.len();
        if n == 0 { return Vec::new(); }
        self.arena.shrink_for_sharing();
        let arena = Arc::new(std::mem::take(&mut self.arena));
        let decls = &self.decls;
        // Coprime-stride permutation spreads module-clustered heavy proofs across time instead
        // of handing adjacent 10k-node proofs to all workers at once. `min_err_idx` preserves
        // exact earliest-admission-order error reporting without locking in the passing case.
        let stride = coprime_stride(n);
        let next = AtomicUsize::new(0);
        let min_err_idx = AtomicUsize::new(usize::MAX);
        let errors: std::sync::Mutex<Vec<(usize, NameId, KernelError)>> = std::sync::Mutex::new(Vec::new());
        let n_threads = threads.max(1).min(n);
        std::thread::scope(|sc| {
            for _ in 0..n_threads {
                let (arena, pending, next, min_err_idx, errors) =
                    (&arena, &pending, &next, &min_err_idx, &errors);
                std::thread::Builder::new()
                    .stack_size(1 << 30)
                    .spawn_scoped(sc, move || loop {
                        let k = next.fetch_add(1, Ordering::Relaxed);
                        if k >= n { break; }
                        let i = ((k as u128 * stride as u128) % n as u128) as usize;
                        if !all && i >= min_err_idx.load(Ordering::Relaxed) { continue; }
                        let decl = &decls[&pending[i]];
                        let mut scratch = Arena::child(Arc::clone(arena));
                        let res = TypeChecker::new(decls, &mut scratch).check_decl(decl);
                        if let Err(e) = res {
                            min_err_idx.fetch_min(i, Ordering::Relaxed);
                            errors.lock().unwrap().push((i, pending[i], e));
                        }
                    })
                    .expect("spawn checker thread");
            }
        });
        self.arena = Arc::try_unwrap(arena).unwrap_or_else(|_| unreachable!("worker arenas are dropped"));
        let mut errors = errors.into_inner().unwrap();
        errors.sort_by_key(|(i, _, _)| *i);
        if !all { errors.truncate(1); }
        // The terms an error names were made in a worker's arena, which is gone. The check is
        // deterministic, so doing it once more in the main arena gives the same error with terms that
        // can be printed. A check that reached a limit names none and is not repeated.
        self.arena.reset_limits();
        errors.into_iter().map(|(_, name, e)| {
            if matches!(e, KernelError::ResourceLimit(_)) { return (name, e); }
            let again = TypeChecker::new(&self.decls, &mut self.arena).check_decl(&self.decls[&name]);
            self.arena.reset_limits();
            (name, again.err().unwrap_or(e))
        }).collect()
    }

    /// Consume this environment and return its underlying arena and verified declarations.
    pub fn into_parts(self) -> (Arena, FxHashMap<NameId, Declaration>) {
        (self.arena, self.decls)
    }
}

fn coprime_stride(n: usize) -> usize {
    if n <= 2 { return 1; }
    let mut s = 1009usize;
    loop {
        let (mut a, mut b) = (s, n);
        while b != 0 { (a, b) = (b, a % b); }
        if a == 1 { return s % n; }
        s += 2;
    }
}
