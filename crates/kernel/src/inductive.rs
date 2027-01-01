//! Inductive type validator, strict positivity checker (including sound nested inductive
//! elimination), Subsingleton large-elimination check, and structural recursor generator.

use crate::arena::{Arena, BinderInfo, ExprData, ExprId, FVarId, LevelId, NameId};
use crate::check::TypeChecker;
use crate::env::{ConstructorInfo, Declaration, InductiveInfo, RecursorInfo, RecursorRule};
use crate::error::KernelError;
use crate::expr::{
    abstract_fvars, alpha_eq, any_subexpr, expr_check_level_params, expr_mentions_any_const, instantiate1,
    instantiate_level_params, map_expr, replace_expr,
};
use crate::hash::FxHashMap;
use crate::level::{level_eq, level_is_nonzero, level_is_zero, level_leq};

#[derive(Debug, Clone)]
pub struct InductiveTypeSpec {
    pub name: NameId,
    pub ty: ExprId,
    pub ctors: Vec<(NameId, ExprId)>,
}

#[derive(Debug, Clone)]
pub struct InductiveSpec {
    pub level_params: Box<[NameId]>,
    pub num_params: u32,
    pub types: Vec<InductiveTypeSpec>,
}

struct Binder { name: NameId, bi: BinderInfo, ty: ExprId, fv: FVarId }
struct RecField { field_idx: usize, target_ind: usize, extra: Vec<Binder>, target_indices: Vec<ExprId> }
struct ParsedCtor {
    name: NameId,
    ind_idx: usize,
    fields: Vec<Binder>,
    rec_fields: Vec<RecField>,
    result_indices: Vec<ExprId>,
}
struct ParsedInd {
    name: NameId,
    ty: ExprId,
    indices: Vec<Binder>,
    res_lvl: LevelId,
    is_prop: bool,
    ctor_names: Vec<NameId>,
}
struct NestedAux {
    aux_name: NameId,
    orig_app: ExprId,
    ctors: Vec<(NameId, NameId, ExprId)>, // (aux_ctor_name, orig_ctor_name, orig_ctor_app)
}

fn wrap(arena: &mut Arena, binders: &[Binder], mut body: ExprId, pi: bool) -> ExprId {
    for b in binders.iter().rev() {
        let abs = abstract_fvars(arena, body, &[b.fv]);
        body = if pi { arena.pi(b.name, b.bi, b.ty, abs) } else { arena.lam(b.name, b.bi, b.ty, abs) };
    }
    body
}

fn lvls_eq(arena: &mut Arena, a: &[LevelId], b: &[LevelId]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(&x, &y)| level_eq(arena, x, y))
}

/// Open up to `max` leading Pi binders of `e` as new locals; returns them and the (whnf) rest.
fn open_pis(tc: &mut TypeChecker<'_>, mut e: ExprId, max: usize) -> (Vec<Binder>, ExprId) {
    let mut bs = Vec::new();
    while bs.len() < max {
        e = tc.whnf(e);
        let ExprData::Pi { name, binder_info, ty, body } = *tc.arena.get_expr(e) else { break };
        let fv = tc.push_local(ty, None);
        let fve = tc.arena.fvar(fv);
        bs.push(Binder { name, bi: binder_info, ty, fv });
        e = instantiate1(tc.arena, body, fve);
    }
    (bs, e)
}

/// Index locals of `ind` and the major premise type `I params indices`.
fn major_type(tc: &mut TypeChecker<'_>, ind: &ParsedInd, param_lvls: &[LevelId], param_fve: &[ExprId]) -> (Vec<ExprId>, ExprId) {
    let idx_e: Vec<ExprId> = ind.indices.iter().map(|ix| tc.arena.fvar(ix.fv)).collect();
    let head = tc.arena.const_(ind.name, param_lvls);
    let p = tc.arena.app_n(head, param_fve);
    let ty = tc.arena.app_n(p, &idx_e);
    (idx_e, ty)
}

fn ind_info(spec: &InductiveSpec, p: &ParsedInd, all: Box<[NameId]>, is_rec: bool, can_elim_large: bool) -> Declaration {
    Declaration::Inductive(InductiveInfo {
        name: p.name, level_params: spec.level_params.clone(), ty: p.ty,
        num_params: spec.num_params, num_indices: p.indices.len() as u32,
        all, ctors: p.ctor_names.clone().into(), is_rec, is_prop: p.is_prop, can_elim_large,
    })
}

/// Validate a (possibly mutual or nested) inductive block and generate Inductive, Constructor,
/// and Recursor declarations. While it runs, `decls` also holds provisional entries for the types of
/// the block; they are gone when it returns, whatever the result.
pub fn check_inductive_block(
    decls: &mut FxHashMap<NameId, Declaration>,
    arena: &mut Arena,
    spec: &InductiveSpec,
) -> Result<Vec<Declaration>, KernelError> {
    let mut provisional = Vec::new();
    let res = check_block(decls, arena, spec, &mut provisional);
    for n in provisional { decls.remove(&n); }
    res
}

fn check_block(
    decls: &mut FxHashMap<NameId, Declaration>,
    arena: &mut Arena,
    spec: &InductiveSpec,
    provisional: &mut Vec<NameId>,
) -> Result<Vec<Declaration>, KernelError> {
    if spec.types.is_empty() {
        return Err(KernelError::InvalidInductive("empty inductive block".into()));
    }
    crate::check::check_unique_params(&spec.level_params)?;

    let orig_n = spec.types.len();
    let orig_names: Vec<NameId> = spec.types.iter().map(|t| t.name).collect();
    let mut seen = Vec::new();
    for &n in orig_names.iter().chain(spec.types.iter().flat_map(|t| t.ctors.iter().map(|(c, _)| c))) {
        if decls.contains_key(&n) || seen.contains(&n) {
            return Err(KernelError::DuplicateDeclaration(n));
        }
        seen.push(n);
    }

    // 1. Validate inductive headers and register provisional inductive constants.
    let mut parsed_inds = Vec::with_capacity(orig_n);
    let param_lvls: Vec<LevelId> = spec.level_params.iter().map(|&p| arena.lvl_param(p)).collect();
    {
        let mut tc = TypeChecker::new(decls, arena);
        let mut hdr_params: Vec<Binder> = Vec::new();
        for (ti, t) in spec.types.iter().enumerate() {
            expr_check_level_params(tc.arena, t.ty, &spec.level_params)?;
            let _ = tc.infer_sort(t.ty)?;
            let mut cur = t.ty;
            for pi in 0..spec.num_params as usize {
                cur = tc.whnf(cur);
                let ExprData::Pi { name, binder_info, ty: dom, body } = *tc.arena.get_expr(cur) else {
                    return Err(KernelError::InvalidInductive("fewer binders than num_params".into()));
                };
                if ti == 0 {
                    let fv = tc.push_local(dom, None);
                    hdr_params.push(Binder { name, bi: binder_info, ty: dom, fv });
                    let fve = tc.arena.fvar(fv);
                    cur = instantiate1(tc.arena, body, fve);
                } else {
                    if !tc.is_def_eq(dom, hdr_params[pi].ty)? {
                        return Err(KernelError::InvalidInductive("mutual inductive parameter mismatch".into()));
                    }
                    let fve = tc.arena.fvar(hdr_params[pi].fv);
                    cur = instantiate1(tc.arena, body, fve);
                }
            }
            let (indices, cur) = open_pis(&mut tc, cur, usize::MAX);
            let ExprData::Sort(res_lvl) = *tc.arena.get_expr(cur) else {
                return Err(KernelError::InvalidInductive("inductive type must end in Sort".into()));
            };
            for _ in &indices { tc.pop_local(); }
            parsed_inds.push(ParsedInd {
                name: t.name, ty: t.ty, indices, res_lvl, is_prop: level_is_zero(tc.arena, res_lvl),
                ctor_names: t.ctors.iter().map(|(c, _)| *c).collect(),
            });
        }
        for _ in &hdr_params { tc.pop_local(); }
    }

    // The members of a mutual block share one universe (Lean's rule).
    for p in &parsed_inds[1..] {
        if !level_eq(arena, p.res_lvl, parsed_inds[0].res_lvl) {
            return Err(KernelError::InvalidInductive("mutual inductive types must live in the same universe".into()));
        }
    }
    for p in &parsed_inds {
        provisional.push(p.name);
        decls.insert(p.name, ind_info(spec, p, orig_names.clone().into(), false, false));
    }
    // Check the constructor types as the user wrote them, before any auxiliary name exists that
    // they could refer to.
    {
        let mut tc = TypeChecker::new(decls, arena);
        for &(_, cty) in spec.types.iter().flat_map(|t| &t.ctors) {
            expr_check_level_params(tc.arena, cty, &spec.level_params)?;
            tc.infer_sort(cty)?;
        }
    }

    // 2. Turn nested occurrences (`Array Syntax`, `List Syntax`) into auxiliary mutual types, so that
    //    strict positivity, universes, and recursors are checked uniformly.
    let (mut all_types, mut nested_aux) = (spec.types.clone(), Vec::new());
    expand_nested(decls, arena, spec, provisional, &mut all_types, &mut parsed_inds, &mut nested_aux)?;

    let all_names: Vec<NameId> = all_types.iter().map(|t| t.name).collect();
    let rec_names: Vec<NameId> = (0..all_types.len())
        .map(|i| {
            if i < orig_n { arena.name_str(all_types[i].name, "rec") }
            else { arena.name_str(all_types[0].name, &format!("rec_{}", i - orig_n + 1)) }
        })
        .collect();
    for &rn in &rec_names {
        if decls.contains_key(&rn) || seen.contains(&rn) { return Err(KernelError::DuplicateDeclaration(rn)); }
    }

    // 3. Validate all constructors (original + expanded nested) for universe bounds and strict positivity.
    let mut tc = TypeChecker::new(decls, arena);
    let (param_fvs, _) = open_pis(&mut tc, all_types[0].ty, spec.num_params as usize);
    let param_fve: Vec<ExprId> = param_fvs.iter().map(|p| tc.arena.fvar(p.fv)).collect();
    for p in &mut parsed_inds {
        let c = tc.inst_pis(p.ty, &param_fve).0;
        p.indices = open_pis(&mut tc, c, usize::MAX).0;
        for _ in &p.indices { tc.pop_local(); }
    }

    let mut parsed_ctors = Vec::new();
    let mut is_rec = false;
    for (ti, t) in all_types.iter().enumerate() {
        let ind = &parsed_inds[ti];
        for &(cname, cty) in &t.ctors {
            expr_check_level_params(tc.arena, cty, &spec.level_params)?;
            let _ = tc.infer_sort(cty)?;
            let mut cur = cty;
            for pf in &param_fvs {
                cur = tc.whnf(cur);
                let ExprData::Pi { ty: dom, body, .. } = *tc.arena.get_expr(cur) else {
                    return Err(KernelError::InvalidInductive("ctor has fewer binders than num_params".into()));
                };
                if !tc.is_def_eq(dom, pf.ty)? {
                    return Err(KernelError::InvalidInductive("ctor parameter type mismatch".into()));
                }
                let fve = tc.arena.fvar(pf.fv);
                cur = instantiate1(tc.arena, body, fve);
            }
            let mut fields = Vec::new();
            let mut rec_fields = Vec::new();
            loop {
                cur = tc.whnf(cur);
                let ExprData::Pi { name, binder_info, ty, body } = *tc.arena.get_expr(cur) else { break };
                if !ind.is_prop {
                    let field_lvl = tc.infer_sort(ty)?;
                    if !level_leq(tc.arena, field_lvl, ind.res_lvl) {
                        return Err(KernelError::UniverseTooSmall { ind: ind.name, ctor: cname });
                    }
                }
                if expr_mentions_any_const(tc.arena, ty, &all_names) {
                    is_rec = true;
                    rec_fields.extend(check_strict_positivity(
                        &mut tc, ind.name, cname, ty, &all_names, &param_lvls, &param_fve, fields.len(),
                    )?);
                }
                let fv = tc.push_local(ty, None);
                let fve = tc.arena.fvar(fv);
                fields.push(Binder { name, bi: binder_info, ty, fv });
                cur = instantiate1(tc.arena, body, fve);
            }
            let (head, args) = tc.app_spine(cur);
            let ok_head = match *tc.arena.get_expr(head) {
                ExprData::Const(hn, hl_id) => {
                    let hl: Box<[LevelId]> = tc.arena.get_level_list(hl_id).into();
                    hn == ind.name && lvls_eq(tc.arena, &hl, &param_lvls)
                }
                _ => false,
            };
            if !ok_head || args.len() != spec.num_params as usize + ind.indices.len()
                || args.iter().zip(&param_fve).any(|(&g, &e)| g != e)
            {
                return Err(KernelError::InvalidInductive("ctor return type does not match inductive".into()));
            }
            // As in Lean's kernel, `T` must not occur in the indices of its own constructor's result.
            if args[spec.num_params as usize..].iter().any(|&ix| expr_mentions_any_const(tc.arena, ix, &all_names)) {
                return Err(KernelError::NonPositiveInductive { ind: ind.name, ctor: cname });
            }
            for _ in &fields { tc.pop_local(); }
            parsed_ctors.push(ParsedCtor {
                name: cname, ind_idx: ti, fields, rec_fields,
                result_indices: args[spec.num_params as usize..].to_vec(),
            });
        }
    }

    // Subsingleton large-elimination check.
    let mut can_elim = Vec::with_capacity(parsed_inds.len());
    for (ti, ind) in parsed_inds.iter().enumerate() {
        // Not `!is_prop`: `T.{u} : Sort u` is a proposition for u = 0, and then its recursor must
        // obey the rules for propositions.
        let allowed = if level_is_nonzero(tc.arena, ind.res_lvl) { true } else if parsed_inds.len() > 1 { false } else {
            let cs: Vec<&ParsedCtor> = parsed_ctors.iter().filter(|c| c.ind_idx == ti).collect();
            if cs.is_empty() { true } else if cs.len() == 1 {
                let c0 = cs[0];
                let (mut ok, mut pushed) = (true, 0);
                for f in &c0.fields {
                    let in_prop = tc.infer_sort(f.ty).map(|l| level_is_zero(tc.arena, l)).unwrap_or(false);
                    // The field must *be* one of the result indices (as in Lean's kernel). Merely
                    // occurring inside an index (`P (f n)`) does not determine it, since `f` need not be
                    // injective, and large elimination would then contradict proof irrelevance.
                    let fv_e = tc.arena.fvar(f.fv);
                    let in_idx = c0.result_indices.contains(&fv_e);
                    if !in_prop && !in_idx { ok = false; break; }
                    tc.push_existing_local(f.fv, f.ty);
                    pushed += 1;
                }
                for _ in 0..pushed { tc.pop_local(); }
                ok
            } else { false }
        };
        can_elim.push(allowed);
    }
    for _ in &param_fvs { tc.pop_local(); }

    // Helper to restore synthetic nested names (`aux_name`, `aux_ctor`) back to real `J params` / `J.ctor params`.
    let restore = |arena: &mut Arena, mut e: ExprId| -> ExprId {
        for aux in &nested_aux {
            let ah = arena.const_(aux.aux_name, &param_lvls);
            let a_app = arena.app_n(ah, &param_fve);
            e = replace_expr(arena, e, a_app, aux.orig_app);
            for &(aux_cn, _, orig_c_app) in &aux.ctors {
                let ch = arena.const_(aux_cn, &param_lvls);
                let c_app = arena.app_n(ch, &param_fve);
                e = replace_expr(arena, e, c_app, orig_c_app);
            }
        }
        e
    };

    // 4. Emit Inductive, Constructor (only original types), and Recursor (all orig + nested) declarations.
    let mut out = Vec::new();
    let orig_all_box: Box<[NameId]> = orig_names.into();
    let mut motive_u = tc.arena.name_from_path("u_rec");
    let mut suffix = 0u64;
    while spec.level_params.contains(&motive_u) {
        suffix += 1;
        motive_u = tc.arena.name_num(motive_u, suffix);
    }
    for ti in 0..orig_n {
        out.push(ind_info(spec, &parsed_inds[ti], orig_all_box.clone(), is_rec, can_elim[ti]));
    }

    let mut ctor_idx = vec![0usize; orig_n];
    for c in parsed_ctors.iter().filter(|c| c.ind_idx < orig_n) {
        let ci = ctor_idx[c.ind_idx];
        ctor_idx[c.ind_idx] += 1;
        let orig_ty = spec.types[c.ind_idx].ctors[ci].1;
        out.push(Declaration::Constructor(ConstructorInfo {
            name: c.name, ind_name: parsed_inds[c.ind_idx].name, level_params: spec.level_params.clone(),
            ty: orig_ty, num_params: spec.num_params, num_fields: c.fields.len() as u32,
        }));
    }

    let large_block = can_elim.iter().all(|&b| b);
    let rec_lvls: Box<[NameId]> = if large_block {
        std::iter::once(motive_u).chain(spec.level_params.iter().copied()).collect()
    } else { spec.level_params.clone() };
    let mlvl = if large_block { tc.arena.lvl_param(motive_u) } else { Arena::LEVEL_ZERO };
    let motive_sort = tc.arena.sort(mlvl);
    let rec_lvl_args: Vec<LevelId> = rec_lvls.iter().map(|&p| tc.arena.lvl_param(p)).collect();

    let mut motive_fvs = Vec::with_capacity(parsed_inds.len());
    for (ti, ind) in parsed_inds.iter().enumerate() {
        let (_, major_ty) = major_type(&mut tc, ind, &param_lvls, &param_fve);
        let t_n = tc.arena.name_from_path("t");
        let mty = tc.arena.pi(t_n, BinderInfo::Default, major_ty, motive_sort);
        let mty = wrap(tc.arena, &ind.indices, mty, true);
        let mty = restore(tc.arena, mty);
        let base = tc.arena.name_from_path("motive");
        let mname = if parsed_inds.len() == 1 { base } else { tc.arena.name_num(base, ti as u64 + 1) };
        motive_fvs.push(Binder { name: mname, bi: BinderInfo::Implicit, ty: mty, fv: tc.fresh_fvar() });
    }
    let motive_fve: Vec<ExprId> = motive_fvs.iter().map(|m| tc.arena.fvar(m.fv)).collect();

    let mut minor_fvs = Vec::with_capacity(parsed_ctors.len());
    for c in &parsed_ctors {
        let ctor_c = tc.arena.const_(c.name, &param_lvls);
        let field_e: Vec<ExprId> = c.fields.iter().map(|f| tc.arena.fvar(f.fv)).collect();
        let ctor_val = { let p = tc.arena.app_n(ctor_c, &param_fve); tc.arena.app_n(p, &field_e) };
        let mut mty = tc.arena.app_n(motive_fve[c.ind_idx], &c.result_indices);
        mty = tc.arena.app(mty, ctor_val);
        for rf in c.rec_fields.iter().rev() {
            let eb_e: Vec<ExprId> = rf.extra.iter().map(|e| tc.arena.fvar(e.fv)).collect();
            let f_app = tc.arena.app_n(field_e[rf.field_idx], &eb_e);
            let ih_ret = tc.arena.app_n(motive_fve[rf.target_ind], &rf.target_indices);
            let ih_ret = tc.arena.app(ih_ret, f_app);
            let ih_ty = wrap(tc.arena, &rf.extra, ih_ret, true);
            let ih_n = tc.arena.name_from_path("ih");
            mty = tc.arena.pi(ih_n, BinderInfo::Default, ih_ty, mty);
        }
        let mty = wrap(tc.arena, &c.fields, mty, true);
        let mty = restore(tc.arena, mty);
        minor_fvs.push(Binder { name: c.name, bi: BinderInfo::Default, ty: mty, fv: tc.fresh_fvar() });
    }
    let minor_fve: Vec<ExprId> = minor_fvs.iter().map(|m| tc.arena.fvar(m.fv)).collect();

    for (ti, ind) in parsed_inds.iter().enumerate() {
        let (idx_e, major_ty) = major_type(&mut tc, ind, &param_lvls, &param_fve);
        let major_fv = tc.fresh_fvar();
        let major_e = tc.arena.fvar(major_fv);
        let ret = tc.arena.app_n(motive_fve[ti], &idx_e);
        let ret = tc.arena.app(ret, major_e);
        let t_n = tc.arena.name_from_path("t");
        let abs_m = abstract_fvars(tc.arena, ret, &[major_fv]);
        let mut rec_ty = tc.arena.pi(t_n, BinderInfo::Default, major_ty, abs_m);
        rec_ty = wrap(tc.arena, &ind.indices, rec_ty, true);
        rec_ty = restore(tc.arena, rec_ty);
        rec_ty = wrap(tc.arena, &minor_fvs, rec_ty, true);
        rec_ty = wrap(tc.arena, &motive_fvs, rec_ty, true);
        rec_ty = wrap(tc.arena, &param_fvs, rec_ty, true);

        let mut rules = Vec::new();
        for (mi, c) in parsed_ctors.iter().enumerate().filter(|(_, c)| c.ind_idx == ti) {
            let field_e: Vec<ExprId> = c.fields.iter().map(|f| tc.arena.fvar(f.fv)).collect();
            let mut rhs = tc.arena.app_n(minor_fve[mi], &field_e);
            for rf in &c.rec_fields {
                let target_rec = tc.arena.const_(rec_names[rf.target_ind], &rec_lvl_args);
                let eb_e: Vec<ExprId> = rf.extra.iter().map(|e| tc.arena.fvar(e.fv)).collect();
                let f_app = tc.arena.app_n(field_e[rf.field_idx], &eb_e);
                let mut ih = tc.arena.app_n(target_rec, &param_fve);
                ih = tc.arena.app_n(ih, &motive_fve);
                ih = tc.arena.app_n(ih, &minor_fve);
                ih = tc.arena.app_n(ih, &rf.target_indices);
                ih = tc.arena.app(ih, f_app);
                ih = wrap(tc.arena, &rf.extra, ih, false);
                rhs = tc.arena.app(rhs, ih);
            }
            rhs = wrap(tc.arena, &c.fields, rhs, false);
            rhs = restore(tc.arena, rhs);
            rhs = wrap(tc.arena, &minor_fvs, rhs, false);
            rhs = wrap(tc.arena, &motive_fvs, rhs, false);
            rhs = wrap(tc.arena, &param_fvs, rhs, false);
            let real_ctor = nested_aux.iter()
                .flat_map(|a| a.ctors.iter())
                .find(|(ac, _, _)| *ac == c.name)
                .map(|(_, oc, _)| *oc)
                .unwrap_or(c.name);
            rules.push(RecursorRule { ctor_name: real_ctor, num_fields: c.fields.len() as u32, rhs });
        }

        let k_like = parsed_inds.len() == 1 && ind.is_prop && rules.len() == 1 && rules[0].num_fields == 0;
        let mut major = ind.name;
        if ti >= orig_n {
            let (head, _) = tc.app_spine(nested_aux[ti - orig_n].orig_app);
            let ExprData::Const(n, _) = *tc.arena.get_expr(head) else { unreachable!("nested occurrence of a constant") };
            major = n;
        }
        out.push(Declaration::Recursor(RecursorInfo {
            major, name: rec_names[ti], level_params: rec_lvls.clone(), ty: rec_ty, all: orig_all_box.clone(),
            num_params: spec.num_params, num_indices: ind.indices.len() as u32,
            num_motives: parsed_inds.len() as u32, num_minors: parsed_ctors.len() as u32,
            rules: rules.into(), k: k_like,
        }));
    }
    Ok(out)
}

/// Lean's `elim_nested_inductive`. Wherever a constructor applies an inductive type `J` that is already
/// declared to parameters mentioning a type of the block, `J params` is replaced by a new type of the
/// block with the constructors of `J` at these parameters. The constructors of the new types are
/// expanded in the same way, so `J` may itself be nested, and the whole mutual block of `J` is taken over.
fn expand_nested(
    decls: &mut FxHashMap<NameId, Declaration>,
    arena: &mut Arena,
    spec: &InductiveSpec,
    provisional: &mut Vec<NameId>,
    all_types: &mut Vec<InductiveTypeSpec>,
    parsed_inds: &mut Vec<ParsedInd>,
    nested_aux: &mut Vec<NestedAux>,
) -> Result<(), KernelError> {
    let param_lvls: Vec<LevelId> = spec.level_params.iter().map(|&p| arena.lvl_param(p)).collect();
    let orig_names: Vec<NameId> = spec.types.iter().map(|t| t.name).collect();
    let taken: Vec<NameId> = spec.types.iter().flat_map(|t| t.ctors.iter().map(|c| c.0)).chain(orig_names.iter().copied()).collect();
    // The parameters are the same locals here and when the constructors are checked.
    let (p_fvs, p_fve) = {
        let mut tc = TypeChecker::new(decls, arena);
        let (p_fvs, _) = open_pis(&mut tc, spec.types[0].ty, spec.num_params as usize);
        let p_fve: Vec<ExprId> = p_fvs.iter().map(|b| tc.arena.fvar(b.fv)).collect();
        (p_fvs, p_fve)
    };
    let own_apps: Vec<ExprId> = orig_names.iter().map(|&n| {
        let head = arena.const_(n, &param_lvls);
        arena.app_n(head, &p_fve)
    }).collect();
    let (mut ti, mut first_new) = (0usize, all_types.len());
    while ti < all_types.len() {
        for ci in 0..all_types[ti].ctors.len() {
            let cty = all_types[ti].ctors[ci].1;
            let body = TypeChecker::new(decls, arena).inst_pis(cty, &p_fve).0;
            // As in Lean, a type of the block occurs only as it is being defined: at these very
            // parameters and universes, even where reduction would remove it.
            let elsewhere = |d: &ExprData| matches!(d, ExprData::Const(n, _) if orig_names.contains(n));
            if ti < spec.types.len() && any_subexpr(arena, body, |_, x| own_apps.contains(&x), elsewhere) {
                return Err(KernelError::NonPositiveInductive { ind: all_types[ti].name, ctor: all_types[ti].ctors[ci].0 });
            }
            let mut failed = None;
            let expanded = map_expr(arena, body, |arena, node, _| {
                if failed.is_some() || !matches!(arena.get_expr(node), ExprData::App(..)) { return None; }
                let (mut head, mut args) = (node, Vec::new());
                while let ExprData::App(f, a) = *arena.get_expr(head) { args.push(a); head = f; }
                args.reverse();
                let ExprData::Const(jn, j_lvls) = *arena.get_expr(head) else { return None };
                let Some(Declaration::Inductive(j)) = decls.get(&jn) else { return None };
                let np = j.num_params as usize;
                if orig_names.contains(&jn) || args.len() < np || !args[..np].iter().any(|&a| expr_mentions_any_const(arena, a, &orig_names)) { return None; }
                if args[..np].iter().any(|&a| !arena.get_expr_meta(a).is_closed()) {
                    failed = Some("the parameters of a nested inductive type must not contain local variables");
                    return None;
                }
                let orig_app = arena.app_n(head, &args[..np]);
                let known = nested_aux.iter().find(|x| alpha_eq(arena, x.orig_app, orig_app)).map(|x| x.aux_name);
                let aux_name = known.unwrap_or_else(|| {
                    let lvls: Box<[LevelId]> = arena.get_level_list(j_lvls).into();
                    let mut mine = jn;
                    for &k in j.all.iter() {
                        let Some(Declaration::Inductive(ki)) = decls.get(&k) else { unreachable!("member of a declared block") };
                        // a name nobody uses: the user may have declared `T._nested_1`
                        let mut idx = nested_aux.len() + 1;
                        let an = loop {
                            let an = arena.name_str(spec.types[0].name, &format!("_nested_{idx}"));
                            if !decls.contains_key(&an) && !taken.contains(&an) && !nested_aux.iter().any(|x: &NestedAux| x.aux_name == an) { break an; }
                            idx += 1;
                        };
                        if k == jn { mine = an; }
                        let k_head = arena.const_(k, &lvls);
                        let k_app = arena.app_n(k_head, &args[..np]);
                        let ty = instantiate_level_params(arena, ki.ty, &ki.level_params, &lvls);
                        let (mut ctors, mut ctor_map) = (Vec::new(), Vec::new());
                        for (i, &cn) in ki.ctors.iter().enumerate() {
                            let Some(Declaration::Constructor(oc)) = decls.get(&cn) else { unreachable!("constructor of a declared type") };
                            let acn = arena.name_num(an, i as u64);
                            ctors.push((acn, instantiate_level_params(arena, oc.ty, &oc.level_params, &lvls)));
                            let c_head = arena.const_(cn, &lvls);
                            ctor_map.push((acn, cn, arena.app_n(c_head, &args[..np])));
                        }
                        all_types.push(InductiveTypeSpec { name: an, ty, ctors });
                        nested_aux.push(NestedAux { aux_name: an, orig_app: k_app, ctors: ctor_map });
                    }
                    mine
                });
                let aux_head = arena.const_(aux_name, &param_lvls);
                let aux_app = arena.app_n(aux_head, &p_fve);
                Some(arena.app_n(aux_app, &args[np..]))
            });
            if let Some(why) = failed { return Err(KernelError::InvalidInductive(why.into())); }
            if expanded != body { all_types[ti].ctors[ci].1 = wrap(arena, &p_fvs, expanded, true); }
            // Give the new types their parameters, and declare them before anything is checked.
            for k in first_new..all_types.len() {
                let (orig_app, name) = (nested_aux[k - spec.types.len()].orig_app, all_types[k].name);
                let mut tc = TypeChecker::new(decls, arena);
                let (_, args) = tc.app_spine(orig_app);
                let ty = tc.inst_pis(all_types[k].ty, &args).0;
                // `J T` with indices of type `T` would be defined together with `T` and indexed by it.
                // As in Lean, the type of a member of the block must make sense without the block.
                if expr_mentions_any_const(tc.arena, ty, &orig_names) {
                    return Err(KernelError::InvalidInductive("the indices of a nested inductive type must not depend on the type being defined".into()));
                }
                let (indices, sort) = open_pis(&mut tc, ty, usize::MAX);
                let ExprData::Sort(res_lvl) = *tc.arena.get_expr(sort) else { unreachable!("declared inductive type ends in Sort") };
                let ctor_tys: Vec<ExprId> = all_types[k].ctors.iter().map(|c| tc.inst_pis(c.1, &args).0).collect();
                drop(tc);
                if !level_eq(arena, res_lvl, parsed_inds[0].res_lvl) {
                    return Err(KernelError::InvalidInductive("nested inductive types must live in the same universe".into()));
                }
                all_types[k].ty = wrap(arena, &p_fvs, ty, true);
                for (c, cty) in all_types[k].ctors.iter_mut().zip(ctor_tys) { c.1 = wrap(arena, &p_fvs, cty, true); }
                let p = ParsedInd {
                    name, ty: all_types[k].ty, indices, res_lvl, is_prop: level_is_zero(arena, res_lvl),
                    ctor_names: all_types[k].ctors.iter().map(|c| c.0).collect(),
                };
                provisional.push(name);
                decls.insert(name, ind_info(spec, &p, Box::new([name]), true, false));
                parsed_inds.push(p);
            }
            first_new = all_types.len();
        }
        ti += 1;
    }
    Ok(())
}

/// Lean's `check_positivity` for one constructor field. A field whose type, once reduced, still ends in
/// a type of the block is recursive; one that no longer mentions the block is an ordinary field.
#[allow(clippy::too_many_arguments)]
fn check_strict_positivity(
    tc: &mut TypeChecker<'_>,
    ind: NameId,
    ctor: NameId,
    mut ty: ExprId,
    all_names: &[NameId],
    param_lvls: &[LevelId],
    param_fve: &[ExprId],
    field_idx: usize,
) -> Result<Option<RecField>, KernelError> {
    let mut extra = Vec::new();
    loop {
        ty = tc.whnf(ty);
        if !expr_mentions_any_const(tc.arena, ty, all_names) {
            for _ in &extra { tc.pop_local(); }
            return Ok(None);
        }
        let ExprData::Pi { name, binder_info, ty: dom, body } = *tc.arena.get_expr(ty) else { break };
        if expr_mentions_any_const(tc.arena, dom, all_names) {
            for _ in &extra { tc.pop_local(); }
            return Err(KernelError::NonPositiveInductive { ind, ctor });
        }
        let fv = tc.push_local(dom, None);
        let fve = tc.arena.fvar(fv);
        extra.push(Binder { name, bi: binder_info, ty: dom, fv });
        ty = instantiate1(tc.arena, body, fve);
    }
    let (head, args) = tc.app_spine(ty);
    for _ in &extra { tc.pop_local(); }
    let target_ind = match *tc.arena.get_expr(head) {
        ExprData::Const(hn, hl_id) => {
            let hl: Box<[LevelId]> = tc.arena.get_level_list(hl_id).into();
            lvls_eq(tc.arena, &hl, param_lvls).then(|| all_names.iter().position(|&x| x == hn)).flatten()
        }
        _ => None,
    }
    .ok_or(KernelError::NonPositiveInductive { ind, ctor })?;

    if args.len() < param_fve.len() || args.iter().zip(param_fve).any(|(&g, &e)| g != e) {
        return Err(KernelError::NonPositiveInductive { ind, ctor });
    }
    let target_indices = args[param_fve.len()..].to_vec();
    if target_indices.iter().any(|&ix| expr_mentions_any_const(tc.arena, ix, all_names)) {
        return Err(KernelError::NonPositiveInductive { ind, ctor });
    }
    Ok(Some(RecField { field_idx, target_ind, extra, target_indices }))
}
