//! Proof-producing LCF-style tactic engine for Zet (`by { ... }`, `calc { ... }`, `by_cluster`).
//!
//! Every goal represents a single Hilbert-style deduction obligation:
//!   - empty `ctx`: `|- target`
//!   - non-empty `ctx` (`A_1, ..., A_k`): `|- (((A_1 /\ A_2) /\ ...) /\ A_k) -> target`
//!
//! Every single emitted `KProof::Apply` goes through `TacEnv::mk_apply_id`, which enforces
//! `thm.actual_axioms ⊆ active_budget`, sorts, bound-variable / disjoint-variable constraints,
//! and exact hypothesis types. Thus tactics NEVER expand the TCB and stay 100% in sync with
//! Oracle 1 (`mm0-c`) and Oracle 2 (`audit_mmb_axioms.py`).

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{self, CalcRel, CalcStep, ProofTerm, Sort, Span, Tactic};
use crate::budget::BudgetMask;
use crate::env::{Env, KExpr, KProof, LocalVarInfo, ProofBinding};
use crate::soft_type::{peel_implications, Derivation, DerivedFact, ExprKey, SimpKind};
use crate::tactic_auto::{run_arith, run_eq_chain, run_tauto, tactic_span, GoalRecorder};

const MAX_SIMP_STEPS: usize = 32;
const MAX_SIMP_EXPR_NODES: usize = 1024;

fn kexpr_size(e: &KExpr, cap: usize) -> usize {
    match e {
        KExpr::Var(_) | KExpr::Dummy(_, _) => 1,
        KExpr::App(_, args) => {
            let mut sum = 1usize;
            for a in args {
                sum = sum.saturating_add(kexpr_size(a, cap));
                if sum > cap {
                    return sum;
                }
            }
            sum
        }
    }
}

fn kproof_concl<'a>(kp: &'a KProof, top_env: &'a BTreeMap<String, (ProofBinding, KExpr)>) -> Option<&'a KExpr> {
    match kp {
        KProof::Apply { concl, .. } => Some(concl),
        KProof::Conv { target, .. } => Some(target),
        KProof::Let { body, .. } => kproof_concl(body, top_env),
        KProof::Hyp(i) => top_env.values().find_map(|(b, f)| match b {
            ProofBinding::Hyp(hi) if hi == i => Some(f),
            _ => None,
        }),
        KProof::LetRef(s) => top_env.values().find_map(|(b, f)| match b {
            ProofBinding::Let(si) if si == s => Some(f),
            _ => None,
        }),
    }
}

#[derive(Clone, Debug)]
pub(crate) struct Goal {
    pub(crate) ctx: Vec<(String, KExpr)>,
    pub(crate) target: KExpr,
    pub(crate) var_map: BTreeMap<String, u32>,
}

pub(crate) type Validator = Box<dyn FnOnce(&mut TacEnv<'_>, Vec<KProof>) -> Result<KProof, String>>;

pub(crate) struct TacEnv<'a> {
    pub(crate) env: &'a Env,
    pub(crate) vars: &'a mut Vec<LocalVarInfo>,
    pub(crate) next_bv: &'a mut u32,
    pub(crate) top_proof_env: &'a BTreeMap<String, (ProofBinding, KExpr)>,
    pub(crate) next_let_slot: &'a mut u32,
    pub(crate) used_calls: &'a mut BTreeSet<u32>,
    pub(crate) all_checked_axioms: &'a mut BudgetMask,
    pub(crate) budget: BudgetMask,
    pub(crate) recorder: Option<&'a mut GoalRecorder>,
}

#[derive(Clone)]
pub(crate) struct TacSnapshot {
    vars_len: usize,
    next_bv: u32,
    next_let_slot: u32,
    used_calls: BTreeSet<u32>,
    all_checked_axioms: BudgetMask,
    recorder_len: usize,
}

const MAX_EQ_CONGR_DEF_DEPTH: usize = 8;

fn kexpr_contains(e: &KExpr, needle: &KExpr) -> bool {
    if e == needle {
        return true;
    }
    match e {
        KExpr::App(_, args) => args.iter().any(|a| kexpr_contains(a, needle)),
        _ => false,
    }
}

impl<'a> TacEnv<'a> {
    pub(crate) fn snapshot(&self) -> TacSnapshot {
        TacSnapshot {
            vars_len: self.vars.len(),
            next_bv: *self.next_bv,
            next_let_slot: *self.next_let_slot,
            used_calls: self.used_calls.clone(),
            all_checked_axioms: *self.all_checked_axioms,
            recorder_len: self.recorder.as_ref().map_or(0, |r| r.snapshots.len()),
        }
    }

    pub(crate) fn restore(&mut self, snap: TacSnapshot) {
        self.vars.truncate(snap.vars_len);
        *self.next_bv = snap.next_bv;
        *self.next_let_slot = snap.next_let_slot;
        *self.used_calls = snap.used_calls;
        *self.all_checked_axioms = snap.all_checked_axioms;
        if let Some(ref mut r) = self.recorder {
            r.snapshots.truncate(snap.recorder_len);
        }
    }

    fn record_goals(&mut self, span: Span, after: bool, goals: &[Goal]) {
        if let Some(rec) = self.recorder.take() {
            rec.record(self, span, after, goals);
            self.recorder = Some(rec);
        }
    }

    pub(crate) fn tid_of(&self, name: &str) -> u32 {
        self.env.term_by_name[name]
    }

    fn mk_wi(&self, a: KExpr, b: KExpr) -> KExpr {
        KExpr::App(self.tid_of("wi"), vec![a, b])
    }
    fn mk_wn(&self, a: KExpr) -> KExpr {
        KExpr::App(self.tid_of("wn"), vec![a])
    }
    fn mk_wa(&self, a: KExpr, b: KExpr) -> KExpr {
        KExpr::App(self.tid_of("wa"), vec![a, b])
    }
    fn mk_wo(&self, a: KExpr, b: KExpr) -> KExpr {
        KExpr::App(self.tid_of("wo"), vec![a, b])
    }
    fn mk_wb(&self, a: KExpr, b: KExpr) -> KExpr {
        KExpr::App(self.tid_of("wb"), vec![a, b])
    }
    fn mk_wex(&self, x: KExpr, p: KExpr) -> KExpr {
        KExpr::App(self.tid_of("wex"), vec![x, p])
    }
    pub(crate) fn mk_weq(&self, a: KExpr, b: KExpr) -> KExpr {
        KExpr::App(self.tid_of("weq"), vec![a, b])
    }

    pub(crate) fn pack_ctx(&self, ctx: &[(String, KExpr)]) -> Option<KExpr> {
        let mut it = ctx.iter();
        let first = it.next()?.1.clone();
        Some(it.fold(first, |acc, (_, f)| self.mk_wa(acc, f.clone())))
    }

    pub(crate) fn goal_ty(&self, ctx: &[(String, KExpr)], target: &KExpr) -> KExpr {
        match self.pack_ctx(ctx) {
            Some(c) => self.mk_wi(c, target.clone()),
            None => target.clone(),
        }
    }

    fn ctx_deps(&self, ctx: &[(String, KExpr)]) -> u64 {
        ctx.iter()
            .fold(0u64, |acc, (_, f)| acc | self.env.expr_thm_deps(f, self.vars))
    }

    pub(crate) fn ensure_conv(&mut self, proof: KProof, got: &KExpr, want: &KExpr, span: Span) -> Result<KProof, String> {
        if got == want {
            return Ok(proof);
        }
        let conv = self
            .env
            .solve_conv(want, got, self.vars, self.next_bv, 0)
            .map_err(|_| {
                format!(
                    "{}:{}: tactic proof mismatch\n  expected: {}\n  got     : {}",
                    span.line,
                    span.col,
                    self.env.fmt_kexpr(want, self.vars),
                    self.env.fmt_kexpr(got, self.vars)
                )
            })?;
        Ok(KProof::Conv { target: want.clone(), subproof: Box::new(proof), conv })
    }

    fn mk_apply_id(
        &mut self,
        thm_id: u32,
        expr_args: Vec<KExpr>,
        proof_args: Vec<(KProof, KExpr)>,
        span: Span,
    ) -> Result<(KProof, KExpr), String> {
        let thm = &self.env.thms[thm_id as usize];
        let name = &thm.name;
        *self.all_checked_axioms = self.all_checked_axioms.union(thm.actual_axioms);
        if !thm.actual_axioms.is_subset_of(self.budget) {
            let ex = thm.actual_axioms.diff(self.budget).axiom_names();
            return Err(format!(
                "{}:{}: '{}' exceeds active budget {} (uses disallowed axioms {:?})",
                span.line, span.col, name, self.budget, ex
            ));
        }
        if proof_args.len() != thm.hyps.len() {
            return Err(format!(
                "{}:{}: internal tactic mismatch: '{}' expects {} hyp(s), got {}",
                span.line, span.col, name, thm.hyps.len(), proof_args.len()
            ));
        }
        self.env.check_thm_args_valid(thm_id, &expr_args, self.vars, span)?;
        let expected_hyps: Vec<KExpr> = thm
            .hyps
            .iter()
            .map(|(_, hf)| Env::subst_kexpr(hf, &expr_args, &[]))
            .collect();
        let concl = Env::subst_kexpr(&thm.concl, &expr_args, &[]);

        let mut checked = Vec::with_capacity(proof_args.len());
        for ((kp, got), want) in proof_args.into_iter().zip(expected_hyps.into_iter()) {
            checked.push(self.ensure_conv(kp, &got, &want, span)?);
        }
        self.used_calls.insert(thm_id);
        Ok((
            KProof::Apply { thm_id, expr_args, proof_args: checked, concl: concl.clone() },
            concl,
        ))
    }

    pub(crate) fn mk_apply(
        &mut self,
        name: &str,
        expr_args: Vec<KExpr>,
        proof_args: Vec<(KProof, KExpr)>,
        span: Span,
    ) -> Result<(KProof, KExpr), String> {
        let tid = *self.env.thm_by_name.get(name).ok_or_else(|| {
            format!(
                "{}:{}: tactic requires lemma '{}' (import \"01_fol.zet\" and/or \"01b_fol_extra.zet\")",
                span.line, span.col, name
            )
        })?;
        self.mk_apply_id(tid, expr_args, proof_args, span)
    }

    /// Build `|- pack(ctx) -> ctx[idx].1`.
    pub(crate) fn project_ctx(&mut self, ctx: &[(String, KExpr)], idx: usize, span: Span) -> Result<(KProof, KExpr), String> {
        let n = ctx.len();
        debug_assert!(idx < n);
        if n == 1 {
            let f = ctx[0].1.clone();
            return self.mk_apply("id", vec![f], vec![], span);
        }
        // Build prefixes `P_k = pack(ctx[0..=k])`
        let mut prefixes = Vec::with_capacity(n);
        prefixes.push(ctx[0].1.clone());
        for k in 1..n {
            let prev = prefixes[k - 1].clone();
            prefixes.push(self.mk_wa(prev, ctx[k].1.clone()));
        }
        let full = prefixes[n - 1].clone();
        if idx == n - 1 {
            return self.mk_apply("an_r", vec![prefixes[n - 2].clone(), ctx[n - 1].1.clone()], vec![], span);
        }
        let mut cur = self.mk_apply("an_l", vec![prefixes[n - 2].clone(), ctx[n - 1].1.clone()], vec![], span)?;
        let mut cur_len = n - 1;
        while cur_len - 1 > idx {
            let left = prefixes[cur_len - 2].clone();
            let right = ctx[cur_len - 1].1.clone();
            let step = self.mk_apply("an_l", vec![left.clone(), right], vec![], span)?;
            cur = self.mk_apply("syl", vec![full.clone(), prefixes[cur_len - 1].clone(), left], vec![cur, step], span)?;
            cur_len -= 1;
        }
        if idx > 0 {
            let left = prefixes[idx - 1].clone();
            let right = ctx[idx].1.clone();
            let step = self.mk_apply("an_r", vec![left, right.clone()], vec![], span)?;
            cur = self.mk_apply("syl", vec![full, prefixes[idx].clone(), right], vec![cur, step], span)?;
        }
        Ok(cur)
    }

    /// Build `|- pack(ctx) -> pack(ctx[indices])`.
    fn repack_ctx(&mut self, ctx: &[(String, KExpr)], indices: &[usize], span: Span) -> Result<(KProof, KExpr), String> {
        debug_assert!(!indices.is_empty());
        let c = self.pack_ctx(ctx).unwrap();
        let mut cur_p = self.project_ctx(ctx, indices[0], span)?;
        let mut cur_f = ctx[indices[0]].1.clone();
        for &i in &indices[1..] {
            let next_p = self.project_ctx(ctx, i, span)?;
            let next_f = ctx[i].1.clone();
            cur_p = self.mk_apply("an_id", vec![c.clone(), cur_f.clone(), next_f.clone()], vec![cur_p, next_p], span)?;
            cur_f = self.mk_wa(cur_f, next_f);
        }
        Ok(cur_p)
    }

    /// Lift a closed proof `|- p` to `|- pack(ctx) -> p` if `ctx` is non-empty.
    pub(crate) fn lift(&mut self, ctx: &[(String, KExpr)], proof: (KProof, KExpr), span: Span) -> Result<(KProof, KExpr), String> {
        match self.pack_ctx(ctx) {
            Some(c) => {
                let p = proof.1.clone();
                self.mk_apply("a1i", vec![p, c], vec![proof], span)
            }
            None => Ok(proof),
        }
    }

    /// Apply modus ponens under `ctx`: given `|- C -> A` and `|- C -> A -> B`, return `|- C -> B`
    /// (or `ax_mp` when `ctx` is empty).
    pub(crate) fn mp_ctx(
        &mut self,
        ctx: &[(String, KExpr)],
        a: KExpr,
        b: KExpr,
        pa: (KProof, KExpr),
        pab: (KProof, KExpr),
        span: Span,
    ) -> Result<(KProof, KExpr), String> {
        match self.pack_ctx(ctx) {
            Some(c) => self.mk_apply("mpd", vec![c, a, b], vec![pa, pab], span),
            None => self.mk_apply("ax_mp", vec![a, b], vec![pa, pab], span),
        }
    }

    /// Convert `|- pack(ctx + [A]) -> B` to `|- pack(ctx) -> A -> B` (identity if `ctx` empty).
    fn export_ctx(
        &mut self,
        ctx: &[(String, KExpr)],
        a: KExpr,
        b: KExpr,
        sub: (KProof, KExpr),
        span: Span,
    ) -> Result<(KProof, KExpr), String> {
        match self.pack_ctx(ctx) {
            Some(c) => self.mk_apply("exp", vec![c, a, b], vec![sub], span),
            None => Ok(sub),
        }
    }

    /// Look up a named hypothesis in `ctx` (newest first) or `top_proof_env`, returning
    /// `(formula, proof_under_ctx, ctx_index_if_in_ctx)`.
    fn lookup_hyp(
        &mut self,
        ctx: &[(String, KExpr)],
        name: &str,
        span: Span,
    ) -> Result<Option<(KExpr, (KProof, KExpr), Option<usize>)>, String> {
        if let Some(pos) = ctx.iter().rposition(|(hn, _)| hn == name) {
            let f = ctx[pos].1.clone();
            let p = self.project_ctx(ctx, pos, span)?;
            return Ok(Some((f, p, Some(pos))));
        }
        if let Some((binding, f)) = self.top_proof_env.get(name) {
            let f = f.clone();
            let raw = match *binding {
                ProofBinding::Hyp(i) => KProof::Hyp(i),
                ProofBinding::Let(s) => KProof::LetRef(s),
            };
            let lifted = self.lift(ctx, (raw, f.clone()), span)?;
            return Ok(Some((f, lifted, None)));
        }
        Ok(None)
    }

    /// Collect all available local facts (top-level + `ctx`) for `SB-STC` `soft_type` search.
    fn collect_facts(&self, ctx: &[(String, KExpr)]) -> (Vec<KExpr>, Vec<FactOrigin>) {
        let mut formulas = Vec::new();
        let mut origins = Vec::new();
        for (idx, (_, f)) in ctx.iter().enumerate() {
            formulas.push(f.clone());
            origins.push(FactOrigin::Ctx(idx));
        }
        for (nm, (binding, f)) in self.top_proof_env {
            let _ = nm;
            formulas.push(f.clone());
            origins.push(FactOrigin::Top(*binding, f.clone()));
        }
        (formulas, origins)
    }

    fn emit_derivation(
        &mut self,
        ctx: &[(String, KExpr)],
        origins: &[FactOrigin],
        df: &DerivedFact,
        span: Span,
    ) -> Result<(KProof, KExpr), String> {
        match &df.derivation {
            Derivation::Local(i) => match &origins[*i] {
                FactOrigin::Ctx(cidx) => self.project_ctx(ctx, *cidx, span),
                FactOrigin::Top(binding, f) => {
                    let raw = match *binding {
                        ProofBinding::Hyp(h) => KProof::Hyp(h),
                        ProofBinding::Let(s) => KProof::LetRef(s),
                    };
                    self.lift(ctx, (raw, f.clone()), span)
                }
            },
            Derivation::Rule { rule_idx, expr_args, subs } => {
                let rule = self.env.registry.rules[*rule_idx].clone();
                let mut sub_proofs = Vec::with_capacity(subs.len());
                for s in subs {
                    sub_proofs.push(self.emit_derivation(ctx, origins, s, span)?);
                }
                if rule.uses_hyp_form {
                    if !ctx.is_empty() {
                        return Err(format!(
                            "{}:{}: hypothesis-form cluster '{}' cannot be used under introduced context (use implication form `Sub(x) -> Sup(x)`)",
                            span.line, span.col, rule.thm_name
                        ));
                    }
                    self.mk_apply_id(rule.thm_id, expr_args.clone(), sub_proofs, span)
                } else {
                    let base = self.mk_apply_id(rule.thm_id, expr_args.clone(), vec![], span)?;
                    let mut cur = self.lift(ctx, base, span)?;
                    let wi_id = self.tid_of("wi");
                    let mut rem = Env::subst_kexpr(&self.env.thms[rule.thm_id as usize].concl, expr_args, &[]);
                    for sp_pair in sub_proofs {
                        let (a, b) = match rem {
                            KExpr::App(tid, ref args) if tid == wi_id && args.len() == 2 => {
                                (args[0].clone(), args[1].clone())
                            }
                            _ => unreachable!("rule conclusion matched premises count"),
                        };
                        cur = self.mp_ctx(ctx, a, b.clone(), sp_pair, cur, span)?;
                        rem = b;
                    }
                    Ok(cur)
                }
            }
        }
    }

    pub(crate) fn solve_soft_type(
        &mut self,
        ctx: &[(String, KExpr)],
        target: &KExpr,
        span: Span,
    ) -> Result<KProof, String> {
        let (facts, origins) = self.collect_facts(ctx);
        match self.env.registry.solve(self.env, &facts, target, self.budget, ctx.is_empty(), self.vars) {
            Ok(df) => {
                let (kp, got) = self.emit_derivation(ctx, &origins, &df, span)?;
                let want = self.goal_ty(ctx, target);
                self.ensure_conv(kp, &got, &want, span)
            }
            Err(blocked) => {
                let mut msg = format!(
                    "{}:{}: soft_type could not prove '{}' within budget {}",
                    span.line,
                    span.col,
                    self.env.fmt_kexpr(target, self.vars),
                    self.budget
                );
                if !blocked.is_empty() {
                    let notes: Vec<String> = blocked
                        .into_iter()
                        .take(4)
                        .map(|b| format!("{} (requires {:?})", b.thm_name, b.missing_axioms))
                        .collect();
                    msg.push_str(&format!("; blocked over-budget candidate(s): [{}]", notes.join(", ")));
                }
                Err(msg)
            }
        }
    }

    /// Elaborate a `ProofTerm` under `ctx` proving `target` (returning `|- pack(ctx) -> target`).
    fn prove_under_ctx(
        &mut self,
        ctx: &[(String, KExpr)],
        var_map: &mut BTreeMap<String, u32>,
        target: &KExpr,
        proof: &ProofTerm,
        span: Span,
    ) -> Result<KProof, String> {
        let want = self.goal_ty(ctx, target);
        match proof {
            ProofTerm::By { tactics, span: bsp } => {
                let g = Goal { ctx: ctx.to_vec(), target: target.clone(), var_map: var_map.clone() };
                execute_tactics_on_goal(self, g, tactics, *bsp)
            }
            ProofTerm::Calc { steps, span: csp } => {
                let (kp, rel_ty) = self.build_calc(ctx, var_map, steps, *csp)?;
                let got = self.goal_ty(ctx, &rel_ty);
                self.ensure_conv(kp, &got, &want, span)
            }
            ProofTerm::ByCluster(csp) => self.solve_soft_type(ctx, target, *csp),
            ProofTerm::HypRef(nm, hsp) => {
                if let Some((_f, (kp, got), _)) = self.lookup_hyp(ctx, nm, *hsp)? {
                    return self.ensure_conv(kp, &got, &want, *hsp);
                }
                // Fallback: closed zero-arg theorem reference
                let (kp, ty) = self.env.elab_proof(
                    proof,
                    Some(target),
                    var_map,
                    self.vars,
                    self.next_bv,
                    self.top_proof_env,
                    self.next_let_slot,
                    self.used_calls,
                    self.all_checked_axioms,
                    self.budget,
                    self.recorder.as_deref_mut(),
                )?;
                if ty == want {
                    Ok(kp)
                } else {
                    let (lifted, lty) = self.lift(ctx, (kp, ty), span)?;
                    self.ensure_conv(lifted, &lty, &want, span)
                }
            }
            _ => {
                let (kp, ty) = self.env.elab_proof(
                    proof,
                    Some(target),
                    var_map,
                    self.vars,
                    self.next_bv,
                    self.top_proof_env,
                    self.next_let_slot,
                    self.used_calls,
                    self.all_checked_axioms,
                    self.budget,
                    self.recorder.as_deref_mut(),
                )?;
                if !ctx.is_empty() && ty == want {
                    return Ok(kp);
                }
                let (lifted, lty) = self.lift(ctx, (kp, ty), span)?;
                self.ensure_conv(lifted, &lty, &want, span)
            }
        }
    }

    fn build_calc(
        &mut self,
        ctx: &[(String, KExpr)],
        var_map: &mut BTreeMap<String, u32>,
        steps: &[CalcStep],
        span: Span,
    ) -> Result<(KProof, KExpr), String> {
        let empty_dum = BTreeMap::new();
        let rel = steps[0].rel;
        let first_lhs_ast = steps[0].lhs.as_ref().ok_or_else(|| {
            format!("{}:{}: first 'calc' step cannot use '_'", steps[0].span.line, steps[0].span.col)
        })?;
        let (first_lhs, fs, _) = self
            .env
            .elab_expr(first_lhs_ast, var_map, &empty_dum, self.vars, false)?
            .expect("no holes");
        let expected_sort = match rel {
            CalcRel::Eq => Sort::Set,
            CalcRel::Imp | CalcRel::Iff => Sort::Wff,
        };
        if fs != expected_sort {
            return Err(format!(
                "{}:{}: 'calc' expression has sort {:?}, expected {:?}",
                steps[0].span.line, steps[0].span.col, fs, expected_sort
            ));
        }

        let mut prev_rhs = first_lhs.clone();
        let mut acc: Option<(KProof, KExpr)> = None;

        for (i, st) in steps.iter().enumerate() {
            if st.rel != rel {
                return Err(format!(
                    "{}:{}: 'calc' cannot mix different relations ({:?} vs {:?})",
                    st.span.line, st.span.col, rel, st.rel
                ));
            }
            let lhs = match &st.lhs {
                None => prev_rhs.clone(),
                Some(e) => {
                    let (ke, s, _) = self
                        .env
                        .elab_expr(e, var_map, &empty_dum, self.vars, false)?
                        .expect("no holes");
                    if s != expected_sort {
                        return Err(format!("{}:{}: 'calc' LHS sort mismatch", st.span.line, st.span.col));
                    }
                    if i > 0 && ke != prev_rhs {
                        return Err(format!(
                            "{}:{}: 'calc' step #{} LHS does not match previous RHS",
                            st.span.line, st.span.col, i + 1
                        ));
                    }
                    ke
                }
            };
            let (rhs, rs, _) = self
                .env
                .elab_expr(&st.rhs, var_map, &empty_dum, self.vars, false)?
                .expect("no holes");
            if rs != expected_sort {
                return Err(format!("{}:{}: 'calc' RHS sort mismatch", st.span.line, st.span.col));
            }
            let step_rel_ty = match rel {
                CalcRel::Eq => self.mk_weq(lhs.clone(), rhs.clone()),
                CalcRel::Imp => self.mk_wi(lhs.clone(), rhs.clone()),
                CalcRel::Iff => self.mk_wb(lhs.clone(), rhs.clone()),
            };
            let step_p = self.prove_under_ctx(ctx, var_map, &step_rel_ty, &st.proof, st.span)?;
            let step_goal_ty = self.goal_ty(ctx, &step_rel_ty);

            acc = Some(match acc {
                None => (step_p, step_rel_ty),
                Some((prev_p, prev_rel_ty)) => {
                    let prev_goal_ty = self.goal_ty(ctx, &prev_rel_ty);
                    let (combined, _) = match (rel, self.pack_ctx(ctx)) {
                        (CalcRel::Eq, Some(c)) => self.mk_apply(
                            "eqtrd",
                            vec![c, first_lhs.clone(), prev_rhs.clone(), rhs.clone()],
                            vec![(prev_p, prev_goal_ty), (step_p, step_goal_ty)],
                            st.span,
                        )?,
                        (CalcRel::Eq, None) => self.mk_apply(
                            "eqtri",
                            vec![first_lhs.clone(), prev_rhs.clone(), rhs.clone()],
                            vec![(prev_p, prev_goal_ty), (step_p, step_goal_ty)],
                            st.span,
                        )?,
                        (CalcRel::Imp, Some(c)) => self.mk_apply(
                            "syld",
                            vec![c, first_lhs.clone(), prev_rhs.clone(), rhs.clone()],
                            vec![(prev_p, prev_goal_ty), (step_p, step_goal_ty)],
                            st.span,
                        )?,
                        (CalcRel::Imp, None) => self.mk_apply(
                            "syl",
                            vec![first_lhs.clone(), prev_rhs.clone(), rhs.clone()],
                            vec![(prev_p, prev_goal_ty), (step_p, step_goal_ty)],
                            st.span,
                        )?,
                        (CalcRel::Iff, Some(c)) => self.mk_apply(
                            "bitrd",
                            vec![c, first_lhs.clone(), prev_rhs.clone(), rhs.clone()],
                            vec![(prev_p, prev_goal_ty), (step_p, step_goal_ty)],
                            st.span,
                        )?,
                        (CalcRel::Iff, None) => self.mk_apply(
                            "bitr",
                            vec![first_lhs.clone(), prev_rhs.clone(), rhs.clone()],
                            vec![(prev_p, prev_goal_ty), (step_p, step_goal_ty)],
                            st.span,
                        )?,
                    };
                    let new_rel = match rel {
                        CalcRel::Eq => self.mk_weq(first_lhs.clone(), rhs.clone()),
                        CalcRel::Imp => self.mk_wi(first_lhs.clone(), rhs.clone()),
                        CalcRel::Iff => self.mk_wb(first_lhs.clone(), rhs.clone()),
                    };
                    (combined, new_rel)
                }
            });
            prev_rhs = rhs;
        }
        let _ = span;
        Ok(acc.expect("calc steps non-empty"))
    }

    /// Build `|- C -> (e <-> e')` (or `|- e <-> e'`) replacing occurrences of `lhs` with `rhs`
    /// using `p_iff : |- C -> (lhs <-> rhs)` (or `|- lhs <-> rhs`). Returns `None` if no occurrence.
    #[allow(clippy::too_many_arguments)]
    fn build_iff_congr(
        &mut self,
        ctx: &[(String, KExpr)],
        lhs: &KExpr,
        rhs: &KExpr,
        p_iff: &(KProof, KExpr),
        e: &KExpr,
        span: Span,
    ) -> Result<Option<((KProof, KExpr), KExpr)>, String> {
        if e == lhs {
            return Ok(Some((p_iff.clone(), rhs.clone())));
        }
        let KExpr::App(tid, args) = e else {
            return Ok(None);
        };
        let tid = *tid;
        if tid == self.tid_of("wn") {
            if let Some((ps, ns)) = self.build_iff_congr(ctx, lhs, rhs, p_iff, &args[0], span)? {
                let lem = self.mk_apply("not_bi", vec![args[0].clone(), ns.clone()], vec![], span)?;
                let lem_c = self.lift(ctx, lem, span)?;
                let p = self.mp_ctx(
                    ctx,
                    self.mk_wb(args[0].clone(), ns.clone()),
                    self.mk_wb(self.mk_wn(args[0].clone()), self.mk_wn(ns.clone())),
                    ps,
                    lem_c,
                    span,
                )?;
                return Ok(Some((p, self.mk_wn(ns))));
            }
            return Ok(None);
        }
        for (nm, lem_nm) in [("wi", "im_bi"), ("wa", "an_bi"), ("wo", "or_bi"), ("wb", "bi_bi")] {
            if tid == self.tid_of(nm) {
                let r0 = self.build_iff_congr(ctx, lhs, rhs, p_iff, &args[0], span)?;
                let r1 = self.build_iff_congr(ctx, lhs, rhs, p_iff, &args[1], span)?;
                if r0.is_none() && r1.is_none() {
                    return Ok(None);
                }
                let (p0, n0) = match r0 {
                    Some(v) => v,
                    None => {
                        let b = self.mk_apply("biid", vec![args[0].clone()], vec![], span)?;
                        (self.lift(ctx, b, span)?, args[0].clone())
                    }
                };
                let (p1, n1) = match r1 {
                    Some(v) => v,
                    None => {
                        let b = self.mk_apply("biid", vec![args[1].clone()], vec![], span)?;
                        (self.lift(ctx, b, span)?, args[1].clone())
                    }
                };
                let new_e = KExpr::App(tid, vec![n0.clone(), n1.clone()]);
                let lem = self.mk_apply(lem_nm, vec![args[0].clone(), n0.clone(), args[1].clone(), n1.clone()], vec![], span)?;
                let lem_c = self.lift(ctx, lem, span)?;
                let b1 = self.mk_wb(args[1].clone(), n1.clone());
                let bout = self.mk_wb(e.clone(), new_e.clone());
                let mid = self.mp_ctx(ctx, self.mk_wb(args[0].clone(), n0), self.mk_wi(b1.clone(), bout.clone()), p0, lem_c, span)?;
                let p = self.mp_ctx(ctx, b1, bout, p1, mid, span)?;
                return Ok(Some((p, new_e)));
            }
        }
        for (qnm, lem_nm, lemi_nm) in [("wal", "al_bi", "al_bii"), ("wex", "ex_bi", "ex_bii")] {
            if tid == self.tid_of(qnm) {
                let bv = &args[0];
                let bv_dep = self.env.expr_thm_deps(bv, self.vars);
                let side_dep = self.ctx_deps(ctx)
                    | self.env.expr_thm_deps(lhs, self.vars)
                    | self.env.expr_thm_deps(rhs, self.vars);
                if (bv_dep & side_dep) != 0 {
                    return Ok(None);
                }
                if let Some((ps, ns)) = self.build_iff_congr(ctx, lhs, rhs, p_iff, &args[1], span)? {
                    let new_e = KExpr::App(tid, vec![bv.clone(), ns.clone()]);
                    let p = match self.pack_ctx(ctx) {
                        Some(c) => self.mk_apply(lem_nm, vec![bv.clone(), c, args[1].clone(), ns], vec![ps], span)?,
                        None => self.mk_apply(lemi_nm, vec![bv.clone(), args[1].clone(), ns], vec![ps], span)?,
                    };
                    return Ok(Some((p, new_e)));
                }
                return Ok(None);
            }
        }
        Ok(None)
    }

    /// Build `|- C -> (e <-> e')` replacing `a` with `b` in set positions of `e`
    /// using `p_eq : |- C -> (a = b)`.
    #[allow(clippy::too_many_arguments)]
    fn build_eq_congr(
        &mut self,
        ctx: &[(String, KExpr)],
        a: &KExpr,
        b: &KExpr,
        p_eq: &(KProof, KExpr),
        e: &KExpr,
        span: Span,
    ) -> Result<Option<((KProof, KExpr), KExpr)>, String> {
        self.build_eq_congr_rec(ctx, a, b, p_eq, e, 0, span)
    }

    #[allow(clippy::too_many_arguments)]
    fn build_eq_congr_rec(
        &mut self,
        ctx: &[(String, KExpr)],
        a: &KExpr,
        b: &KExpr,
        p_eq: &(KProof, KExpr),
        e: &KExpr,
        depth: usize,
        span: Span,
    ) -> Result<Option<((KProof, KExpr), KExpr)>, String> {
        let KExpr::App(tid, args) = e else {
            return Ok(None);
        };
        let tid = *tid;
        if tid == self.tid_of("weq") || tid == self.tid_of("wel") {
            let is_eq = tid == self.tid_of("weq");
            let mut cur_e = e.clone();
            let mut cur_p: Option<(KProof, KExpr)> = None;
            let mut c0 = args[0].clone();
            let c1 = args[1].clone();
            let mut changed = false;
            if &c0 == a {
                let lem_nm = if is_eq { "eq_weq_l" } else { "eq_wel_l" };
                let lem = self.mk_apply(lem_nm, vec![a.clone(), b.clone(), c1.clone()], vec![], span)?;
                let lem_c = self.lift(ctx, lem, span)?;
                let next_e = KExpr::App(tid, vec![b.clone(), c1.clone()]);
                let step = self.mp_ctx(
                    ctx,
                    self.mk_weq(a.clone(), b.clone()),
                    self.mk_wb(cur_e.clone(), next_e.clone()),
                    p_eq.clone(),
                    lem_c,
                    span,
                )?;
                cur_p = Some(step);
                cur_e = next_e;
                c0 = b.clone();
                changed = true;
            }
            if &c1 == a {
                let lem_nm = if is_eq { "eq_weq_r" } else { "eq_wel_r" };
                let lem = self.mk_apply(lem_nm, vec![a.clone(), b.clone(), c0.clone()], vec![], span)?;
                let lem_c = self.lift(ctx, lem, span)?;
                let next_e = KExpr::App(tid, vec![c0, b.clone()]);
                let step = self.mp_ctx(
                    ctx,
                    self.mk_weq(a.clone(), b.clone()),
                    self.mk_wb(cur_e.clone(), next_e.clone()),
                    p_eq.clone(),
                    lem_c,
                    span,
                )?;
                cur_p = Some(match cur_p {
                    None => step,
                    Some(prev) => match self.pack_ctx(ctx) {
                        Some(c) => self.mk_apply("bitrd", vec![c, e.clone(), cur_e.clone(), next_e.clone()], vec![prev, step], span)?,
                        None => self.mk_apply("bitr", vec![e.clone(), cur_e.clone(), next_e.clone()], vec![prev, step], span)?,
                    },
                });
                cur_e = next_e;
                changed = true;
            }
            return Ok(if changed { Some((cur_p.unwrap(), cur_e)) } else { None });
        }
        // Recurse through logical connectives via identical congruence combinators
        if tid == self.tid_of("wn") {
            if let Some((ps, ns)) = self.build_eq_congr_rec(ctx, a, b, p_eq, &args[0], depth, span)? {
                let lem = self.mk_apply("not_bi", vec![args[0].clone(), ns.clone()], vec![], span)?;
                let lem_c = self.lift(ctx, lem, span)?;
                let p = self.mp_ctx(
                    ctx,
                    self.mk_wb(args[0].clone(), ns.clone()),
                    self.mk_wb(self.mk_wn(args[0].clone()), self.mk_wn(ns.clone())),
                    ps,
                    lem_c,
                    span,
                )?;
                return Ok(Some((p, self.mk_wn(ns))));
            }
            return Ok(None);
        }
        for (nm, lem_nm) in [("wi", "im_bi"), ("wa", "an_bi"), ("wo", "or_bi"), ("wb", "bi_bi")] {
            if tid == self.tid_of(nm) {
                let r0 = self.build_eq_congr_rec(ctx, a, b, p_eq, &args[0], depth, span)?;
                let r1 = self.build_eq_congr_rec(ctx, a, b, p_eq, &args[1], depth, span)?;
                if r0.is_none() && r1.is_none() {
                    return Ok(None);
                }
                let (p0, n0) = match r0 {
                    Some(v) => v,
                    None => {
                        let bi = self.mk_apply("biid", vec![args[0].clone()], vec![], span)?;
                        (self.lift(ctx, bi, span)?, args[0].clone())
                    }
                };
                let (p1, n1) = match r1 {
                    Some(v) => v,
                    None => {
                        let bi = self.mk_apply("biid", vec![args[1].clone()], vec![], span)?;
                        (self.lift(ctx, bi, span)?, args[1].clone())
                    }
                };
                let new_e = KExpr::App(tid, vec![n0.clone(), n1.clone()]);
                let lem = self.mk_apply(lem_nm, vec![args[0].clone(), n0.clone(), args[1].clone(), n1.clone()], vec![], span)?;
                let lem_c = self.lift(ctx, lem, span)?;
                let b1 = self.mk_wb(args[1].clone(), n1.clone());
                let bout = self.mk_wb(e.clone(), new_e.clone());
                let mid = self.mp_ctx(ctx, self.mk_wb(args[0].clone(), n0), self.mk_wi(b1.clone(), bout.clone()), p0, lem_c, span)?;
                let p = self.mp_ctx(ctx, b1, bout, p1, mid, span)?;
                return Ok(Some((p, new_e)));
            }
        }
        for (qnm, lem_nm, lemi_nm) in [("wal", "al_bi", "al_bii"), ("wex", "ex_bi", "ex_bii")] {
            if tid == self.tid_of(qnm) {
                let bv = &args[0];
                let bv_dep = self.env.expr_thm_deps(bv, self.vars);
                let side_dep = self.ctx_deps(ctx)
                    | self.env.expr_thm_deps(a, self.vars)
                    | self.env.expr_thm_deps(b, self.vars);
                if (bv_dep & side_dep) != 0 {
                    return Ok(None);
                }
                if let Some((ps, ns)) = self.build_eq_congr_rec(ctx, a, b, p_eq, &args[1], depth, span)? {
                    let new_e = KExpr::App(tid, vec![bv.clone(), ns.clone()]);
                    let p = match self.pack_ctx(ctx) {
                        Some(c) => self.mk_apply(lem_nm, vec![bv.clone(), c, args[1].clone(), ns], vec![ps], span)?,
                        None => self.mk_apply(lemi_nm, vec![bv.clone(), args[1].clone(), ns], vec![ps], span)?,
                    };
                    return Ok(Some((p, new_e)));
                }
                return Ok(None);
            }
        }
        // Unfold conservative `def` containing `a` in a non-bound argument position (bounded depth),
        // rewrite its body, then fold both sides back via `ensure_conv` (LOW-1 fix).
        let td_args = self.env.terms[tid as usize].args.clone();
        if depth < MAX_EQ_CONGR_DEF_DEPTH
            && self.env.terms[tid as usize].def_body.is_some()
            && args.iter().zip(td_args.iter()).any(|(x, bnd)| !bnd.bound && kexpr_contains(x, a))
            && args.iter().zip(td_args.iter()).all(|(x, bnd)| !bnd.bound || (self.env.expr_thm_deps(x, self.vars) & (self.env.expr_thm_deps(a, self.vars) | self.env.expr_thm_deps(b, self.vars))) == 0)
        {
            let snap = self.snapshot();
            let new_args: Vec<KExpr> = args
                .iter()
                .zip(td_args.iter())
                .map(|(x, bnd)| if bnd.bound { x.clone() } else { subst_var_kexpr(x, a, b) })
                .collect();
            let new_e = KExpr::App(tid, new_args);
            let forb = self.ctx_deps(ctx)
                | self.env.expr_thm_deps(a, self.vars)
                | self.env.expr_thm_deps(b, self.vars)
                | self.env.expr_thm_deps(e, self.vars)
                | self.env.expr_thm_deps(&new_e, self.vars);
            if let Ok((unf, _)) = self.env.unfold_def_once(tid, args, forb, &[], self.vars, self.next_bv) {
                if let Ok(Some(((ps, got_bi), _ns))) = self.build_eq_congr_rec(ctx, a, b, p_eq, &unf, depth + 1, span) {
                    let want_bi = self.goal_ty(ctx, &self.mk_wb(e.clone(), new_e.clone()));
                    if let Ok(folded) = self.ensure_conv(ps, &got_bi, &want_bi, span) {
                        return Ok(Some(((folded, want_bi), new_e)));
                    }
                }
            }
            self.restore(snap);
        }
        Ok(None)
    }

    fn flip_rw_rule(
        &mut self,
        ctx: &[(String, KExpr)],
        is_eq: bool,
        lhs: KExpr,
        rhs: KExpr,
        p: (KProof, KExpr),
        span: Span,
    ) -> Result<((KProof, KExpr), KExpr, KExpr), String> {
        if is_eq {
            let lem = self.mk_apply("eqcom", vec![lhs.clone(), rhs.clone()], vec![], span)?;
            let lem_c = self.lift(ctx, lem, span)?;
            let fp = self.mp_ctx(ctx, self.mk_weq(lhs.clone(), rhs.clone()), self.mk_weq(rhs.clone(), lhs.clone()), p, lem_c, span)?;
            Ok((fp, rhs, lhs))
        } else {
            let fp = match self.pack_ctx(ctx) {
                Some(c) => self.mk_apply("bisymd", vec![c, lhs.clone(), rhs.clone()], vec![p], span)?,
                None => self.mk_apply("bisym", vec![lhs.clone(), rhs.clone()], vec![p], span)?,
            };
            Ok((fp, rhs, lhs))
        }
    }

    fn try_rewrite_formula_with_thm(
        &mut self,
        ctx: &[(String, KExpr)],
        thm_id: u32,
        explicit_args: &[KExpr],
        rev: bool,
        target: &KExpr,
        span: Span,
    ) -> Result<Option<((KProof, KExpr), KExpr)>, String> {
        let thm = self.env.thms[thm_id as usize].clone();
        if !thm.hyps.is_empty() || !thm.actual_axioms.is_subset_of(self.budget) {
            return Ok(None);
        }
        let wb_id = self.tid_of("wb");
        let weq_id = self.tid_of("weq");
        let (is_eq, pat_l, pat_r) = match &thm.concl {
            KExpr::App(tid, args) if *tid == wb_id && args.len() == 2 => (false, args[0].clone(), args[1].clone()),
            KExpr::App(tid, args) if *tid == weq_id && args.len() == 2 => (true, args[0].clone(), args[1].clone()),
            _ => return Ok(None),
        };
        let search_pat = if rev { &pat_r } else { &pat_l };

        let mut base_slots = vec![None; thm.args.len()];
        if !explicit_args.is_empty() {
            if explicit_args.len() != thm.args.len() {
                return Err(format!(
                    "{}:{}: '{}' expects {} expression argument(s), got {}",
                    span.line, span.col, thm.name, thm.args.len(), explicit_args.len()
                ));
            }
            for (i, a) in explicit_args.iter().enumerate() {
                base_slots[i] = Some(a.clone());
            }
        }

        let mut matches: Vec<Vec<KExpr>> = Vec::new();
        if base_slots.iter().all(|s| s.is_some()) {
            matches.push(base_slots.into_iter().map(|s| s.unwrap()).collect());
        } else {
            collect_subterm_matches(search_pat, target, &base_slots, &mut matches);
        }

        for final_args in matches {
            if self.env.check_thm_args_valid(thm_id, &final_args, self.vars, span).is_err() {
                continue;
            }
            let snap = self.snapshot();
            let inst_l = Env::subst_kexpr(&pat_l, &final_args, &[]);
            let inst_r = Env::subst_kexpr(&pat_r, &final_args, &[]);
            let attempt = (|| -> Result<Option<((KProof, KExpr), KExpr)>, String> {
                let base_p = self.mk_apply_id(thm_id, final_args, vec![], span)?;
                let lifted = self.lift(ctx, base_p, span)?;
                let (rw_p, l, r) = if rev {
                    self.flip_rw_rule(ctx, is_eq, inst_l, inst_r, lifted, span)?
                } else {
                    (lifted, inst_l, inst_r)
                };
                if is_eq {
                    self.build_eq_congr(ctx, &l, &r, &rw_p, target, span)
                } else {
                    self.build_iff_congr(ctx, &l, &r, &rw_p, target, span)
                }
            })();
            match attempt {
                Ok(Some(res)) => return Ok(Some(res)),
                Ok(None) => self.restore(snap),
                Err(e) => {
                    self.restore(snap);
                    return Err(e);
                }
            }
        }
        Ok(None)
    }
}

enum FactOrigin {
    Ctx(usize),
    Top(ProofBinding, KExpr),
}

fn collect_subterm_matches(
    pat: &KExpr,
    e: &KExpr,
    base: &[Option<KExpr>],
    out: &mut Vec<Vec<KExpr>>,
) {
    if out.len() >= 16 {
        return;
    }
    let mut trial = base.to_vec();
    if Env::match_pattern(pat, e, &mut trial) && trial.iter().all(|s| s.is_some()) {
        out.push(trial.into_iter().map(|s| s.unwrap()).collect());
    }
    if let KExpr::App(_, args) = e {
        for a in args {
            collect_subterm_matches(pat, a, base, out);
        }
    }
}

fn subst_var_kexpr(e: &KExpr, from: &KExpr, to: &KExpr) -> KExpr {
    if e == from {
        return to.clone();
    }
    match e {
        KExpr::App(tid, args) => KExpr::App(*tid, args.iter().map(|a| subst_var_kexpr(a, from, to)).collect()),
        other => other.clone(),
    }
}

/// Apply a single tactic to `goal`, returning `(new_subgoals, validator)`.
pub(crate) fn apply_tactic(
    tenv: &mut TacEnv<'_>,
    goal: Goal,
    tac: &Tactic,
) -> Result<(Vec<Goal>, Validator), String> {
    match tac {
        Tactic::Focus { tactics, span } => {
            let kp = execute_tactics_on_goal(tenv, goal, tactics, *span)?;
            Ok((vec![], Box::new(move |_, _| Ok(kp))))
        }

        Tactic::Exact { proof, span } => {
            let mut vm = goal.var_map.clone();
            let kp = tenv.prove_under_ctx(&goal.ctx, &mut vm, &goal.target, proof, *span)?;
            Ok((vec![], Box::new(move |_, _| Ok(kp))))
        }

        Tactic::Assumption { span } => {
            let want = tenv.goal_ty(&goal.ctx, &goal.target);
            for (idx, (_, f)) in goal.ctx.iter().enumerate().rev() {
                if f == &goal.target || tenv.env.solve_conv(&goal.target, f, tenv.vars, tenv.next_bv, 0).is_ok() {
                    let (p, got) = tenv.project_ctx(&goal.ctx, idx, *span)?;
                    let kp = tenv.ensure_conv(p, &got, &want, *span)?;
                    return Ok((vec![], Box::new(move |_, _| Ok(kp))));
                }
            }
            let top_keys: Vec<(ProofBinding, KExpr)> = tenv.top_proof_env.values().cloned().collect();
            for (binding, f) in top_keys {
                if f == goal.target || tenv.env.solve_conv(&goal.target, &f, tenv.vars, tenv.next_bv, 0).is_ok() {
                    let raw = match binding {
                        ProofBinding::Hyp(i) => KProof::Hyp(i),
                        ProofBinding::Let(s) => KProof::LetRef(s),
                    };
                    let (p, got) = tenv.lift(&goal.ctx, (raw, f), *span)?;
                    let kp = tenv.ensure_conv(p, &got, &want, *span)?;
                    return Ok((vec![], Box::new(move |_, _| Ok(kp))));
                }
            }
            Err(format!(
                "{}:{}: assumption failed; no hypothesis matches '{}'",
                span.line,
                span.col,
                tenv.env.fmt_kexpr(&goal.target, tenv.vars)
            ))
        }

        Tactic::Refl { span } => {
            let want = tenv.goal_ty(&goal.ctx, &goal.target);
            let weq = tenv.tid_of("weq");
            let wb = tenv.tid_of("wb");
            let wi = tenv.tid_of("wi");
            let closed = match &goal.target {
                KExpr::App(tid, args) if *tid == weq && args[0] == args[1] => {
                    tenv.mk_apply("eqid", vec![args[0].clone()], vec![], *span)?
                }
                KExpr::App(tid, args) if *tid == wb && args[0] == args[1] => {
                    tenv.mk_apply("biid", vec![args[0].clone()], vec![], *span)?
                }
                KExpr::App(tid, args) if *tid == wi && args[0] == args[1] => {
                    tenv.mk_apply("id", vec![args[0].clone()], vec![], *span)?
                }
                _ => {
                    return Err(format!(
                        "{}:{}: refl failed on '{}'",
                        span.line,
                        span.col,
                        tenv.env.fmt_kexpr(&goal.target, tenv.vars)
                    ));
                }
            };
            let (p, got) = tenv.lift(&goal.ctx, closed, *span)?;
            let kp = tenv.ensure_conv(p, &got, &want, *span)?;
            Ok((vec![], Box::new(move |_, _| Ok(kp))))
        }

        Tactic::SoftType { span } => {
            let kp = tenv.solve_soft_type(&goal.ctx, &goal.target, *span)?;
            Ok((vec![], Box::new(move |_, _| Ok(kp))))
        }

        Tactic::Calc { steps, span } => {
            let mut vm = goal.var_map.clone();
            let (kp, rel_ty) = tenv.build_calc(&goal.ctx, &mut vm, steps, *span)?;
            let got = tenv.goal_ty(&goal.ctx, &rel_ty);
            let want = tenv.goal_ty(&goal.ctx, &goal.target);
            let final_p = tenv.ensure_conv(kp, &got, &want, *span)?;
            Ok((vec![], Box::new(move |_, _| Ok(final_p))))
        }

        Tactic::Intro { names, span } => {
            let mut cur_goal = goal;
            let mut steps: Vec<Validator> = Vec::new();
            let wi = tenv.tid_of("wi");
            let wal = tenv.tid_of("wal");
            for nm in names {
                // Unfold `def` wrappers (up to 4 steps) until hitting `wi`, `wal`, or `wn`
                let wn = tenv.tid_of("wn");
                let mut conv_orig: Option<(KExpr, KExpr, Vec<(String, KExpr)>)> = None;
                let orig_t = cur_goal.target.clone();
                let mut cur_t = cur_goal.target.clone();
                let mut did_unfold = false;
                for _ in 0..4 {
                    if let KExpr::App(tid, ref args) = cur_t {
                        if tid != wi && tid != wal && tid != wn && tenv.env.terms[tid as usize].def_body.is_some() {
                            let forb = tenv.ctx_deps(&cur_goal.ctx) | tenv.env.expr_thm_deps(&cur_t, tenv.vars);
                            let (unfolded, _) = tenv.env.unfold_def_once(tid, args, forb, &[], tenv.vars, tenv.next_bv)?;
                            cur_t = unfolded;
                            did_unfold = true;
                            if matches!(&cur_t, KExpr::App(ut, _) if *ut == wi || *ut == wal || *ut == wn) {
                                break;
                            }
                            continue;
                        }
                    }
                    break;
                }
                if did_unfold && matches!(&cur_t, KExpr::App(ut, _) if *ut == wi || *ut == wal || *ut == wn) {
                    conv_orig = Some((orig_t, cur_t.clone(), cur_goal.ctx.clone()));
                } else if did_unfold {
                    cur_t = orig_t;
                }
                if let Some((orig, unf, ctx_snap)) = conv_orig {
                    let sp = *span;
                    steps.push(Box::new(move |te, mut ps| {
                        let p = ps.remove(0);
                        let got = te.goal_ty(&ctx_snap, &unf);
                        let want = te.goal_ty(&ctx_snap, &orig);
                        te.ensure_conv(p, &got, &want, sp)
                    }));
                }
                match cur_t {
                    KExpr::App(tid, args) if tid == wi => {
                        let a = args[0].clone();
                        let b = args[1].clone();
                        let old_ctx = cur_goal.ctx.clone();
                        let sp = *span;
                        cur_goal.ctx.push((nm.clone(), a.clone()));
                        cur_goal.target = b.clone();
                        let sub_ty = tenv.goal_ty(&cur_goal.ctx, &b);
                        steps.push(Box::new(move |te, mut ps| {
                            let p = ps.remove(0);
                            Ok(te.export_ctx(&old_ctx, a, b, (p, sub_ty), sp)?.0)
                        }));
                    }
                    KExpr::App(tid, args) if tid == wn => {
                        // `intro h` on `~P`: introduce `h : P` with goal `~P` via `pm2_01d` (`(C -> P -> ~P) > (C -> ~P)`)
                        let p_in = args[0].clone();
                        let np = tenv.mk_wn(p_in.clone());
                        let old_ctx = cur_goal.ctx.clone();
                        let sp = *span;
                        cur_goal.ctx.push((nm.clone(), p_in.clone()));
                        cur_goal.target = np.clone();
                        let sub_ty = tenv.goal_ty(&cur_goal.ctx, &np);
                        steps.push(Box::new(move |te, mut ps| {
                            let p = ps.remove(0);
                            let ep = te.export_ctx(&old_ctx, p_in.clone(), np.clone(), (p, sub_ty), sp)?;
                            match te.pack_ctx(&old_ctx) {
                                Some(c) => Ok(te.mk_apply("pm2_01d", vec![c, p_in], vec![ep], sp)?.0),
                                None => Ok(te.mk_apply("pm2_01i", vec![p_in], vec![ep], sp)?.0),
                            }
                        }));
                    }
                    KExpr::App(tid, args) if tid == wal => {
                        let bv = args[0].clone();
                        let body = args[1].clone();
                        let KExpr::Var(bvid) = bv else {
                            return Err(format!("{}:{}: quantifier binder must be a bound variable", span.line, span.col));
                        };
                        let bv_dep = tenv.vars[bvid as usize].deps;
                        if (bv_dep & tenv.ctx_deps(&cur_goal.ctx)) != 0 {
                            return Err(format!(
                                "{}:{}: intro '{}' failed: bound variable '{}' occurs in local context (cannot generalize)",
                                span.line, span.col, nm, tenv.vars[bvid as usize].name
                            ));
                        }
                        let old_ctx = cur_goal.ctx.clone();
                        let sp = *span;
                        cur_goal.var_map.insert(nm.clone(), bvid);
                        tenv.vars[bvid as usize].name = nm.clone();
                        cur_goal.target = body.clone();
                        let sub_ty = tenv.goal_ty(&old_ctx, &body);
                        steps.push(Box::new(move |te, mut ps| {
                            let p = ps.remove(0);
                            match te.pack_ctx(&old_ctx) {
                                Some(c) => Ok(te.mk_apply("al_gd", vec![bv, c, body], vec![(p, sub_ty)], sp)?.0),
                                None => Ok(te.mk_apply("ax_gen", vec![bv, body], vec![(p, sub_ty)], sp)?.0),
                            }
                        }));
                    }
                    other => {
                        return Err(format!(
                            "{}:{}: intro '{}' expects an implication `->` or `forall`, got '{}'",
                            span.line,
                            span.col,
                            nm,
                            tenv.env.fmt_kexpr(&other, tenv.vars)
                        ));
                    }
                }
            }
            Ok((
                vec![cur_goal],
                Box::new(move |te, mut ps| {
                    let mut p = ps.remove(0);
                    for v in steps.into_iter().rev() {
                        p = v(te, vec![p])?;
                    }
                    Ok(p)
                }),
            ))
        }

        Tactic::Split { span } => {
            let wa = tenv.tid_of("wa");
            let wb = tenv.tid_of("wb");
            let mut orig_conv: Option<KExpr> = None;
            let mut cur = goal.target.clone();
            if let KExpr::App(tid, ref args) = cur {
                if tid != wa && tid != wb && tenv.env.terms[tid as usize].def_body.is_some() {
                    let forb = tenv.ctx_deps(&goal.ctx) | tenv.env.expr_thm_deps(&cur, tenv.vars);
                    let (unf, _) = tenv.env.unfold_def_once(tid, args, forb, &[], tenv.vars, tenv.next_bv)?;
                    if matches!(&unf, KExpr::App(ut, _) if *ut == wa || *ut == wb) {
                        orig_conv = Some(cur);
                        cur = unf;
                    }
                }
            }
            match cur {
                KExpr::App(tid, args) if tid == wa => {
                    let (a, b) = (args[0].clone(), args[1].clone());
                    let g1 = Goal { ctx: goal.ctx.clone(), target: a.clone(), var_map: goal.var_map.clone() };
                    let g2 = Goal { ctx: goal.ctx.clone(), target: b.clone(), var_map: goal.var_map.clone() };
                    let ctx = goal.ctx;
                    let sp = *span;
                    Ok((
                        vec![g1, g2],
                        Box::new(move |te, mut ps| {
                            let p1 = ps.remove(0);
                            let p2 = ps.remove(0);
                            let t1 = te.goal_ty(&ctx, &a);
                            let t2 = te.goal_ty(&ctx, &b);
                            let (kp, got) = match te.pack_ctx(&ctx) {
                                Some(c) => te.mk_apply("an_id", vec![c, a, b], vec![(p1, t1), (p2, t2)], sp)?,
                                None => te.mk_apply("an_ii", vec![a, b], vec![(p1, t1), (p2, t2)], sp)?,
                            };
                            if let Some(orig) = orig_conv {
                                let want = te.goal_ty(&ctx, &orig);
                                te.ensure_conv(kp, &got, &want, sp)
                            } else {
                                Ok(kp)
                            }
                        }),
                    ))
                }
                KExpr::App(tid, args) if tid == wb => {
                    let (a, b) = (args[0].clone(), args[1].clone());
                    let ab = tenv.mk_wi(a.clone(), b.clone());
                    let ba = tenv.mk_wi(b.clone(), a.clone());
                    let g1 = Goal { ctx: goal.ctx.clone(), target: ab.clone(), var_map: goal.var_map.clone() };
                    let g2 = Goal { ctx: goal.ctx.clone(), target: ba.clone(), var_map: goal.var_map.clone() };
                    let ctx = goal.ctx;
                    let sp = *span;
                    Ok((
                        vec![g1, g2],
                        Box::new(move |te, mut ps| {
                            let p1 = ps.remove(0);
                            let p2 = ps.remove(0);
                            let t1 = te.goal_ty(&ctx, &ab);
                            let t2 = te.goal_ty(&ctx, &ba);
                            let (kp, got) = match te.pack_ctx(&ctx) {
                                Some(c) => te.mk_apply("bi_id", vec![c, a, b], vec![(p1, t1), (p2, t2)], sp)?,
                                None => te.mk_apply("bi_ii", vec![a, b], vec![(p1, t1), (p2, t2)], sp)?,
                            };
                            if let Some(orig) = orig_conv {
                                let want = te.goal_ty(&ctx, &orig);
                                te.ensure_conv(kp, &got, &want, sp)
                            } else {
                                Ok(kp)
                            }
                        }),
                    ))
                }
                other => Err(format!(
                    "{}:{}: split expects `/\\` or `<->`, got '{}'",
                    span.line,
                    span.col,
                    tenv.env.fmt_kexpr(&other, tenv.vars)
                )),
            }
        }

        Tactic::Left { span } | Tactic::Right { span } => {
            let is_left = matches!(tac, Tactic::Left { .. });
            let wo = tenv.tid_of("wo");
            let mut orig_conv: Option<KExpr> = None;
            let mut cur = goal.target.clone();
            if let KExpr::App(tid, ref args) = cur {
                if tid != wo && tenv.env.terms[tid as usize].def_body.is_some() {
                    let forb = tenv.ctx_deps(&goal.ctx) | tenv.env.expr_thm_deps(&cur, tenv.vars);
                    let (unf, _) = tenv.env.unfold_def_once(tid, args, forb, &[], tenv.vars, tenv.next_bv)?;
                    if matches!(&unf, KExpr::App(ut, _) if *ut == wo) {
                        orig_conv = Some(cur);
                        cur = unf;
                    }
                }
            }
            let KExpr::App(tid, args) = cur.clone() else {
                return Err(format!("{}:{}: left/right expects `\\/`", span.line, span.col));
            };
            if tid != wo {
                return Err(format!(
                    "{}:{}: left/right expects `\\/`, got '{}'",
                    span.line,
                    span.col,
                    tenv.env.fmt_kexpr(&cur, tenv.vars)
                ));
            }
            let (a, b) = (args[0].clone(), args[1].clone());
            let sub_t = if is_left { a.clone() } else { b.clone() };
            let g1 = Goal { ctx: goal.ctx.clone(), target: sub_t.clone(), var_map: goal.var_map };
            let ctx = goal.ctx;
            let sp = *span;
            Ok((
                vec![g1],
                Box::new(move |te, mut ps| {
                    let p = ps.remove(0);
                    let st = te.goal_ty(&ctx, &sub_t);
                    let (kp, got) = match te.pack_ctx(&ctx) {
                        Some(c) => {
                            let lem = if is_left { "or_ild" } else { "or_ird" };
                            te.mk_apply(lem, vec![c, a, b], vec![(p, st)], sp)?
                        }
                        None => {
                            let lem = if is_left { "or_il" } else { "or_ir" };
                            let l = te.mk_apply(lem, vec![a, b], vec![], sp)?;
                            te.mk_apply("ax_mp", vec![sub_t, cur.clone()], vec![(p, st), l], sp)?
                        }
                    };
                    if let Some(orig) = orig_conv {
                        let want = te.goal_ty(&ctx, &orig);
                        te.ensure_conv(kp, &got, &want, sp)
                    } else {
                        Ok(kp)
                    }
                }),
            ))
        }

        Tactic::Have { name, ty, proof, span } => {
            let empty_dum = BTreeMap::new();
            let (kty, ks, _) = tenv
                .env
                .elab_expr(ty, &goal.var_map, &empty_dum, tenv.vars, false)?
                .expect("no holes");
            if ks != Sort::Wff {
                return Err(format!("{}:{}: 'have {}' type must have sort 'wff'", span.line, span.col, name));
            }
            let mut vm = goal.var_map.clone();
            let p_have = tenv.prove_under_ctx(&goal.ctx, &mut vm, &kty, proof, *span)?;
            let mut new_ctx = goal.ctx.clone();
            new_ctx.push((name.clone(), kty.clone()));
            let g_rest = Goal { ctx: new_ctx.clone(), target: goal.target.clone(), var_map: goal.var_map };
            let old_ctx = goal.ctx;
            let target = goal.target;
            let sp = *span;
            Ok((
                vec![g_rest],
                Box::new(move |te, mut ps| {
                    let p_rest = ps.remove(0);
                    let rest_ty = te.goal_ty(&new_ctx, &target);
                    let imp_p = te.export_ctx(&old_ctx, kty.clone(), target.clone(), (p_rest, rest_ty), sp)?;
                    let have_ty = te.goal_ty(&old_ctx, &kty);
                    Ok(te.mp_ctx(&old_ctx, kty, target, (p_have, have_ty), imp_p, sp)?.0)
                }),
            ))
        }

        Tactic::Unfold { def_name, at_hyp, span } => {
            let &dtid = tenv.env.term_by_name.get(def_name).ok_or_else(|| {
                format!("{}:{}: unfold: unknown def '{}'", span.line, span.col, def_name)
            })?;
            if tenv.env.terms[dtid as usize].def_body.is_none() {
                return Err(format!("{}:{}: unfold: '{}' is a primitive term, not a def", span.line, span.col, def_name));
            }
            if let Some(hn) = at_hyp {
                let Some((hf, hp, _)) = tenv.lookup_hyp(&goal.ctx, hn, *span)? else {
                    return Err(format!("{}:{}: unfold: unknown hypothesis '{}'", span.line, span.col, hn));
                };
                let KExpr::App(tid, ref args) = hf else {
                    return Err(format!("{}:{}: unfold: hypothesis '{}' does not start with '{}'", span.line, span.col, hn, def_name));
                };
                if tid != dtid {
                    return Err(format!("{}:{}: unfold: hypothesis '{}' starts with '{}', not '{}'", span.line, span.col, hn, tenv.env.terms[tid as usize].name, def_name));
                }
                let forb = tenv.ctx_deps(&goal.ctx) | tenv.env.expr_thm_deps(&goal.target, tenv.vars);
                let (unf, _) = tenv.env.unfold_def_once(dtid, args, forb, &[], tenv.vars, tenv.next_bv)?;
                let want_hp = tenv.goal_ty(&goal.ctx, &unf);
                let p_unf = tenv.ensure_conv(hp.0, &hp.1, &want_hp, *span)?;
                let mut new_ctx = goal.ctx.clone();
                new_ctx.push((hn.clone(), unf.clone()));
                let g_rest = Goal { ctx: new_ctx.clone(), target: goal.target.clone(), var_map: goal.var_map };
                let old_ctx = goal.ctx;
                let target = goal.target;
                let sp = *span;
                return Ok((
                    vec![g_rest],
                    Box::new(move |te, mut ps| {
                        let p_rest = ps.remove(0);
                        let rest_ty = te.goal_ty(&new_ctx, &target);
                        let imp_p = te.export_ctx(&old_ctx, unf.clone(), target.clone(), (p_rest, rest_ty), sp)?;
                        Ok(te.mp_ctx(&old_ctx, unf, target, (p_unf, want_hp), imp_p, sp)?.0)
                    }),
                ));
            }
            let KExpr::App(tid, ref args) = goal.target else {
                return Err(format!("{}:{}: unfold: goal does not start with '{}'", span.line, span.col, def_name));
            };
            if tid != dtid {
                return Err(format!(
                    "{}:{}: unfold: goal starts with '{}', not '{}'",
                    span.line, span.col, tenv.env.terms[tid as usize].name, def_name
                ));
            }
            let forb = tenv.ctx_deps(&goal.ctx) | tenv.env.expr_thm_deps(&goal.target, tenv.vars);
            let (unf, _) = tenv.env.unfold_def_once(dtid, args, forb, &[], tenv.vars, tenv.next_bv)?;
            let orig = goal.target;
            let ctx = goal.ctx.clone();
            let g1 = Goal { ctx: goal.ctx, target: unf.clone(), var_map: goal.var_map };
            let sp = *span;
            Ok((
                vec![g1],
                Box::new(move |te, mut ps| {
                    let p = ps.remove(0);
                    let got = te.goal_ty(&ctx, &unf);
                    let want = te.goal_ty(&ctx, &orig);
                    te.ensure_conv(p, &got, &want, sp)
                }),
            ))
        }

        Tactic::Use { witness, span } => {
            let empty_dum = BTreeMap::new();
            let (kw, ks, kb) = tenv
                .env
                .elab_expr(witness, &goal.var_map, &empty_dum, tenv.vars, false)?
                .expect("no holes");
            if ks != Sort::Set {
                return Err(format!("{}:{}: 'use' witness must have sort 'set'", span.line, span.col));
            }
            let wex = tenv.tid_of("wex");
            let mut orig_conv: Option<KExpr> = None;
            let orig_t = goal.target.clone();
            let mut cur = goal.target.clone();
            if let KExpr::App(tid, ref args) = cur {
                if tid != wex && tenv.env.terms[tid as usize].def_body.is_some() {
                    // Note: do NOT prefer `kw` if `orig_t` didn't contain `kw`? Actually if `kw` is disjoint from `orig_t` & `ctx` it matches directly;
                    // if `kw` is in `ctx` (e.g. from `cases`), don't forbid `ctx` when `kw == bv` because `ex_intro` needs NO disjointness from `ctx`!
                    let args_forb = tenv.env.expr_thm_deps(&cur, tenv.vars);
                    let use_kw_hint = kb && (tenv.env.expr_thm_deps(&kw, tenv.vars) & args_forb) == 0;
                    let (forb, hint) = if use_kw_hint {
                        match kw { KExpr::Var(v) => (args_forb, vec![Some(v)]), _ => (args_forb, vec![]) }
                    } else {
                        (tenv.ctx_deps(&goal.ctx) | args_forb, vec![])
                    };
                    let (unf, _) = tenv.env.unfold_def_once(tid, args, forb, &hint, tenv.vars, tenv.next_bv)?;
                    if matches!(&unf, KExpr::App(ut, _) if *ut == wex) {
                        orig_conv = Some(orig_t);
                        cur = unf;
                    }
                }
            }
            let KExpr::App(tid, args) = cur.clone() else {
                return Err(format!("{}:{}: 'use' expects an existential `exists` goal", span.line, span.col));
            };
            if tid != wex {
                return Err(format!(
                    "{}:{}: 'use' expects `exists`, got '{}'",
                    span.line, span.col, tenv.env.fmt_kexpr(&cur, tenv.vars)
                ));
            }
            let bv = args[0].clone();
            let body = args[1].clone();
            let ctx = goal.ctx.clone();
            let sp = *span;
            if kw == bv {
                let g1 = Goal { ctx: goal.ctx, target: body.clone(), var_map: goal.var_map };
                return Ok((
                    vec![g1],
                    Box::new(move |te, mut ps| {
                        let p = ps.remove(0);
                        let st = te.goal_ty(&ctx, &body);
                        let ei = te.mk_apply("ex_intro", vec![bv, body.clone()], vec![], sp)?;
                        let (kp, got) = match te.pack_ctx(&ctx) {
                            Some(c) => te.mk_apply("syl", vec![c, body, cur.clone()], vec![(p, st), ei], sp)?,
                            None => te.mk_apply("ax_mp", vec![body, cur.clone()], vec![(p, st), ei], sp)?,
                        };
                        if let Some(orig) = orig_conv {
                            let want = te.goal_ty(&ctx, &orig);
                            te.ensure_conv(kp, &got, &want, sp)
                        } else {
                            Ok(kp)
                        }
                    }),
                ));
            }
            // General witness `kw != bv`: prove `body[bv := kw]`, then lift via `ax_6(bv, kw)` + `build_eq_congr`!
            let bv_dep = tenv.env.expr_thm_deps(&bv, tenv.vars);
            let body_w = subst_var_kexpr(&body, &bv, &kw);
            let forbidden = tenv.ctx_deps(&ctx) | tenv.env.expr_thm_deps(&kw, tenv.vars) | tenv.env.expr_thm_deps(&cur, tenv.vars);
            // Note: `bv` occurs in `cur = exists bv, body`, so require `orig_conv.is_some()` (closed def) when `ctx` uses `ex_elim`!
            let target_out = orig_conv.clone().unwrap_or_else(|| cur.clone());
            if (bv_dep & (tenv.ctx_deps(&ctx) | tenv.env.expr_thm_deps(&kw, tenv.vars) | tenv.env.expr_thm_deps(&target_out, tenv.vars))) != 0 {
                let _ = forbidden;
                return Err(format!(
                    "{}:{}: 'use' with general term '{}' requires a folded existential def or matching bound variable '{}'",
                    span.line, span.col, tenv.env.fmt_kexpr(&kw, tenv.vars), tenv.env.fmt_kexpr(&bv, tenv.vars)
                ));
            }
            let g1 = Goal { ctx: goal.ctx, target: body_w.clone(), var_map: goal.var_map };
            Ok((
                vec![g1],
                Box::new(move |te, mut ps| {
                    let p_w = ps.remove(0);
                    let eq_f = te.mk_weq(bv.clone(), kw.clone());
                    let eq_ctx = vec![("_eq".to_string(), eq_f.clone())];
                    let p_eq = te.mk_apply("id", vec![eq_f.clone()], vec![], sp)?;
                    let (p_bi, _new_e) = match te.build_eq_congr(&eq_ctx, &bv, &kw, &p_eq, &body, sp)? {
                        Some(v) => v,
                        None => {
                            let bi = te.mk_apply("biid", vec![body.clone()], vec![], sp)?;
                            (te.lift(&eq_ctx, bi, sp)?, body.clone())
                        }
                    };
                    // `p_bi : (bv = kw) -> (body <-> body_w)`
                    let bw_to_b = te.mk_apply("bi_rd", vec![eq_f.clone(), body.clone(), body_w.clone()], vec![p_bi], sp)?;
                    let ei = te.mk_apply("ex_intro", vec![bv.clone(), body.clone()], vec![], sp)?;
                    let bw_to_ex = te.mk_apply("syl6", vec![eq_f.clone(), body_w.clone(), body.clone(), cur.clone()], vec![bw_to_b, ei], sp)?;
                    let want_bw_to_out = te.mk_wi(eq_f.clone(), te.mk_wi(body_w.clone(), target_out.clone()));
                    let bw_to_out = te.ensure_conv(bw_to_ex.0, &bw_to_ex.1, &want_bw_to_out, sp)?;
                    let ax6 = te.mk_apply("ax_6", vec![bv.clone(), kw.clone()], vec![], sp)?;
                    let elim = te.mk_apply(
                        "ex_elim",
                        vec![bv.clone(), eq_f.clone(), te.mk_wi(body_w.clone(), target_out.clone())],
                        vec![(bw_to_out, want_bw_to_out)],
                        sp,
                    )?;
                    let imp_closed = te.mk_apply(
                        "ax_mp",
                        vec![te.mk_wex(bv, eq_f), te.mk_wi(body_w.clone(), target_out.clone())],
                        vec![ax6, elim],
                        sp,
                    )?;
                    let imp_c = te.lift(&ctx, imp_closed, sp)?;
                    let st = te.goal_ty(&ctx, &body_w);
                    Ok(te.mp_ctx(&ctx, body_w, target_out, (p_w, st), imp_c, sp)?.0)
                }),
            ))
        }

        Tactic::Cases { hyp, with_names, span } => {
            let Some((mut hf, mut hp, ctx_pos)) = tenv.lookup_hyp(&goal.ctx, hyp, *span)? else {
                return Err(format!("{}:{}: cases: unknown hypothesis '{}'", span.line, span.col, hyp));
            };
            let wa = tenv.tid_of("wa");
            let wb = tenv.tid_of("wb");
            let wo = tenv.tid_of("wo");
            let wex = tenv.tid_of("wex");
            let mut unfolded_from_def = false;
            if let KExpr::App(tid, ref args) = hf {
                if tid != wa && tid != wb && tid != wo && tid != wex && tenv.env.terms[tid as usize].def_body.is_some() {
                    let forb = tenv.ctx_deps(&goal.ctx) | tenv.env.expr_thm_deps(&goal.target, tenv.vars);
                    let (unf, _) = tenv.env.unfold_def_once(tid, args, forb, &[], tenv.vars, tenv.next_bv)?;
                    if matches!(&unf, KExpr::App(ut, _) if *ut == wa || *ut == wb || *ut == wo || *ut == wex) {
                        let want = tenv.goal_ty(&goal.ctx, &unf);
                        let p_unf = tenv.ensure_conv(hp.0, &hp.1, &want, *span)?;
                        hp = (p_unf, want);
                        hf = unf;
                        unfolded_from_def = true;
                    }
                }
            }
            let n1 = with_names.first().cloned().unwrap_or_else(|| format!("{}_1", hyp));
            let n2 = with_names.get(1).cloned().unwrap_or_else(|| format!("{}_2", hyp));
            let ctx = goal.ctx.clone();
            let target = goal.target.clone();
            let sp = *span;
            match hf {
                KExpr::App(tid, args) if tid == wa => {
                    let (a, b) = (args[0].clone(), args[1].clone());
                    let (pa, pb) = match tenv.pack_ctx(&ctx) {
                        Some(c) => (
                            tenv.mk_apply("an_ld", vec![c.clone(), a.clone(), b.clone()], vec![hp.clone()], sp)?,
                            tenv.mk_apply("an_rd", vec![c, a.clone(), b.clone()], vec![hp], sp)?,
                        ),
                        None => {
                            let l = tenv.mk_apply("an_l", vec![a.clone(), b.clone()], vec![], sp)?;
                            let r = tenv.mk_apply("an_r", vec![a.clone(), b.clone()], vec![], sp)?;
                            let ab = tenv.mk_wa(a.clone(), b.clone());
                            (
                                tenv.mk_apply("ax_mp", vec![ab.clone(), a.clone()], vec![hp.clone(), l], sp)?,
                                tenv.mk_apply("ax_mp", vec![ab, b.clone()], vec![hp, r], sp)?,
                            )
                        }
                    };
                    let mut ctx1 = ctx.clone();
                    ctx1.push((n1, a.clone()));
                    let mut ctx2 = ctx1.clone();
                    ctx2.push((n2, b.clone()));
                    let g1 = Goal { ctx: ctx2.clone(), target: target.clone(), var_map: goal.var_map };
                    Ok((
                        vec![g1],
                        Box::new(move |te, mut ps| {
                            let p = ps.remove(0);
                            let t2 = te.goal_ty(&ctx2, &target);
                            let e2 = te.export_ctx(&ctx1, b.clone(), target.clone(), (p, t2), sp)?;
                            let t1 = te.goal_ty(&ctx1, &te.mk_wi(b.clone(), target.clone()));
                            let e1 = te.export_ctx(&ctx, a.clone(), te.mk_wi(b.clone(), target.clone()), (e2.0, t1), sp)?;
                            let m1 = te.mp_ctx(&ctx, a, te.mk_wi(b.clone(), target.clone()), pa, e1, sp)?;
                            Ok(te.mp_ctx(&ctx, b, target, pb, m1, sp)?.0)
                        }),
                    ))
                }
                KExpr::App(tid, args) if tid == wb => {
                    let (a, b) = (args[0].clone(), args[1].clone());
                    let ab = tenv.mk_wi(a.clone(), b.clone());
                    let ba = tenv.mk_wi(b.clone(), a.clone());
                    let (pab, pba) = match tenv.pack_ctx(&ctx) {
                        Some(c) => (
                            tenv.mk_apply("bi_ld", vec![c.clone(), a.clone(), b.clone()], vec![hp.clone()], sp)?,
                            tenv.mk_apply("bi_rd", vec![c, a.clone(), b.clone()], vec![hp], sp)?,
                        ),
                        None => {
                            let l = tenv.mk_apply("bi_l", vec![a.clone(), b.clone()], vec![], sp)?;
                            let r = tenv.mk_apply("bi_r", vec![a.clone(), b.clone()], vec![], sp)?;
                            let bi = tenv.mk_wb(a, b);
                            (
                                tenv.mk_apply("ax_mp", vec![bi.clone(), ab.clone()], vec![hp.clone(), l], sp)?,
                                tenv.mk_apply("ax_mp", vec![bi, ba.clone()], vec![hp, r], sp)?,
                            )
                        }
                    };
                    let mut ctx1 = ctx.clone();
                    ctx1.push((n1, ab.clone()));
                    let mut ctx2 = ctx1.clone();
                    ctx2.push((n2, ba.clone()));
                    let g1 = Goal { ctx: ctx2.clone(), target: target.clone(), var_map: goal.var_map };
                    Ok((
                        vec![g1],
                        Box::new(move |te, mut ps| {
                            let p = ps.remove(0);
                            let t2 = te.goal_ty(&ctx2, &target);
                            let e2 = te.export_ctx(&ctx1, ba.clone(), target.clone(), (p, t2), sp)?;
                            let m_t = te.mk_wi(ba.clone(), target.clone());
                            let e1 = te.export_ctx(&ctx, ab.clone(), m_t.clone(), e2, sp)?;
                            let m1 = te.mp_ctx(&ctx, ab, m_t, pab, e1, sp)?;
                            Ok(te.mp_ctx(&ctx, ba, target, pba, m1, sp)?.0)
                        }),
                    ))
                }
                KExpr::App(tid, args) if tid == wo => {
                    let (a, b) = (args[0].clone(), args[1].clone());
                    let mut ctx_a = ctx.clone();
                    ctx_a.push((n1, a.clone()));
                    let mut ctx_b = ctx.clone();
                    ctx_b.push((n2, b.clone()));
                    let ga = Goal { ctx: ctx_a.clone(), target: target.clone(), var_map: goal.var_map.clone() };
                    let gb = Goal { ctx: ctx_b.clone(), target: target.clone(), var_map: goal.var_map };
                    Ok((
                        vec![ga, gb],
                        Box::new(move |te, mut ps| {
                            let pa = ps.remove(0);
                            let pb = ps.remove(0);
                            let ta = te.goal_ty(&ctx_a, &target);
                            let tb = te.goal_ty(&ctx_b, &target);
                            let ea = te.export_ctx(&ctx, a.clone(), target.clone(), (pa, ta), sp)?;
                            let eb = te.export_ctx(&ctx, b.clone(), target.clone(), (pb, tb), sp)?;
                            let elim = match te.pack_ctx(&ctx) {
                                Some(c) => te.mk_apply("or_elimd", vec![c, a.clone(), b.clone(), target.clone()], vec![ea, eb], sp)?,
                                None => te.mk_apply("or_elim", vec![a.clone(), b.clone(), target.clone()], vec![ea, eb], sp)?,
                            };
                            Ok(te.mp_ctx(&ctx, te.mk_wo(a, b), target, hp, elim, sp)?.0)
                        }),
                    ))
                }
                KExpr::App(tid, args) if tid == wex => {
                    let bv = args[0].clone();
                    let body = args[1].clone();
                    let KExpr::Var(bvid) = bv else {
                        return Err(format!("{}:{}: existential binder must be a bound variable", span.line, span.col));
                    };
                    let bv_dep = tenv.vars[bvid as usize].deps;
                    if (bv_dep & tenv.env.expr_thm_deps(&target, tenv.vars)) != 0 {
                        return Err(format!(
                            "{}:{}: cases '{}' failed: witness variable '{}' occurs in target goal '{}'",
                            span.line, span.col, hyp, tenv.vars[bvid as usize].name, tenv.env.fmt_kexpr(&target, tenv.vars)
                        ));
                    }
                    // If `hf` was unfolded from a closed `def`, `ctx` doesn't contain `bv`!
                    // Otherwise drop `ctx_pos` from `ctx_rest` so `exists bv, body` doesn't pollute `V(ctx_rest)`.
                    let (rest_indices, ctx_rest): (Vec<usize>, Vec<(String, KExpr)>) =
                        if unfolded_from_def || ctx_pos.is_none() {
                            ((0..ctx.len()).collect(), ctx.clone())
                        } else {
                            let drop_i = ctx_pos.unwrap();
                            (
                                (0..ctx.len()).filter(|&i| i != drop_i).collect(),
                                ctx.iter().enumerate().filter(|&(i, _)| i != drop_i).map(|(_, v)| v.clone()).collect(),
                            )
                        };
                    if (bv_dep & tenv.ctx_deps(&ctx_rest)) != 0 {
                        return Err(format!(
                            "{}:{}: cases '{}' failed: witness variable '{}' occurs in another local hypothesis",
                            span.line, span.col, hyp, tenv.vars[bvid as usize].name
                        ));
                    }
                    let mut new_vm = goal.var_map;
                    new_vm.insert(n1.clone(), bvid);
                    tenv.vars[bvid as usize].name = n1;
                    let mut ctx_sub = ctx_rest.clone();
                    ctx_sub.push((n2, body.clone()));
                    let g1 = Goal { ctx: ctx_sub.clone(), target: target.clone(), var_map: new_vm };
                    Ok((
                        vec![g1],
                        Box::new(move |te, mut ps| {
                            let p = ps.remove(0);
                            let ts = te.goal_ty(&ctx_sub, &target);
                            let ex_f = te.mk_wex(bv.clone(), body.clone());
                            let exp_p = te.export_ctx(&ctx_rest, body.clone(), target.clone(), (p, ts), sp)?;
                            match te.pack_ctx(&ctx_rest) {
                                Some(cr) => {
                                    let elim = te.mk_apply("ex_elimd", vec![bv, cr.clone(), body, target.clone()], vec![exp_p], sp)?;
                                    if rest_indices.len() == ctx.len() {
                                        Ok(te.mp_ctx(&ctx, ex_f, target, hp, elim, sp)?.0)
                                    } else {
                                        let rep = te.repack_ctx(&ctx, &rest_indices, sp)?;
                                        let c = te.pack_ctx(&ctx).unwrap();
                                        let elim_c = te.mk_apply(
                                            "syl",
                                            vec![c, cr, te.mk_wi(ex_f.clone(), target.clone())],
                                            vec![rep, elim],
                                            sp,
                                        )?;
                                        Ok(te.mp_ctx(&ctx, ex_f, target, hp, elim_c, sp)?.0)
                                    }
                                }
                                None => {
                                    let elim = te.mk_apply("ex_elim", vec![bv, body, target.clone()], vec![exp_p], sp)?;
                                    let elim_c = te.lift(&ctx, elim, sp)?;
                                    Ok(te.mp_ctx(&ctx, ex_f, target, hp, elim_c, sp)?.0)
                                }
                            }
                        }),
                    ))
                }
                other => Err(format!(
                    "{}:{}: cases '{}' expects `/\\`, `<->`, `\\/`, or `exists`, got '{}'",
                    span.line, span.col, hyp, tenv.env.fmt_kexpr(&other, tenv.vars)
                )),
            }
        }

        Tactic::Apply { term, expr_args, span } => {
            apply_term_or_hyp(tenv, goal, term, expr_args, None, *span)
        }

        Tactic::Induction { hyp, using_thm, span } => {
            let tid = match using_thm {
                Some(nm) => *tenv.env.thm_by_name.get(nm).ok_or_else(|| {
                    format!("{}:{}: induction: unknown theorem '{}'", span.line, span.col, nm)
                })?,
                None => tenv.env.registry.default_ind_thm.ok_or_else(|| {
                    format!("{}:{}: induction: no default induction_rule registered (use `induction using <thm>`)", span.line, span.col)
                })?,
            };
            let tname = tenv.env.thms[tid as usize].name.clone();
            apply_term_or_hyp(tenv, goal, &tname, &[], hyp.as_deref(), *span)
        }

        Tactic::Rw { rev, rule, expr_args, at_hyp, span } => {
            let empty_dum = BTreeMap::new();
            let mut kargs = Vec::with_capacity(expr_args.len());
            for ea in expr_args {
                let Some((ke, _, _)) = tenv.env.elab_expr(ea, &goal.var_map, &empty_dum, tenv.vars, false)? else {
                    return Err(format!("{}:{}: '_' not allowed in rw arguments", span.line, span.col));
                };
                kargs.push(ke);
            }
            let (subject_f, hyp_proof) = if let Some(hn) = at_hyp {
                let Some((hf, hp, _)) = tenv.lookup_hyp(&goal.ctx, hn, *span)? else {
                    return Err(format!("{}:{}: rw: unknown hypothesis '{}'", span.line, span.col, hn));
                };
                (hf, Some((hn.clone(), hp)))
            } else {
                (goal.target.clone(), None)
            };

            let rw_res = if let Some((rf, rp, _)) = tenv.lookup_hyp(&goal.ctx, rule, *span)? {
                let wb = tenv.tid_of("wb");
                let weq = tenv.tid_of("weq");
                let (is_eq, l, r) = match rf {
                    KExpr::App(tid, args) if tid == wb && args.len() == 2 => (false, args[0].clone(), args[1].clone()),
                    KExpr::App(tid, args) if tid == weq && args.len() == 2 => (true, args[0].clone(), args[1].clone()),
                    other => {
                        return Err(format!(
                            "{}:{}: rw hypothesis '{}' must be `=` or `<->`, got '{}'",
                            span.line, span.col, rule, tenv.env.fmt_kexpr(&other, tenv.vars)
                        ));
                    }
                };
                let (rp2, l2, r2) = if *rev {
                    tenv.flip_rw_rule(&goal.ctx, is_eq, l, r, rp, *span)?
                } else {
                    (rp, l, r)
                };
                if is_eq {
                    tenv.build_eq_congr(&goal.ctx, &l2, &r2, &rp2, &subject_f, *span)?
                } else {
                    tenv.build_iff_congr(&goal.ctx, &l2, &r2, &rp2, &subject_f, *span)?
                }
            } else if let Some(&tid) = tenv.env.thm_by_name.get(rule) {
                let thm = &tenv.env.thms[tid as usize];
                if !thm.actual_axioms.is_subset_of(tenv.budget) {
                    let ex = thm.actual_axioms.diff(tenv.budget).axiom_names();
                    return Err(format!(
                        "{}:{}: rw '{}' exceeds active budget {} (uses disallowed axioms {:?})",
                        span.line, span.col, rule, tenv.budget, ex
                    ));
                }
                tenv.try_rewrite_formula_with_thm(&goal.ctx, tid, &kargs, *rev, &subject_f, *span)?
            } else {
                return Err(format!("{}:{}: rw: unknown hypothesis or theorem '{}'", span.line, span.col, rule));
            };

            let Some((p_bi, new_f)) = rw_res else {
                return Err(format!(
                    "{}:{}: rw '{}' did not match '{}'",
                    span.line, span.col, rule, tenv.env.fmt_kexpr(&subject_f, tenv.vars)
                ));
            };
            let ctx = goal.ctx.clone();
            let sp = *span;
            if let Some((hn, hp)) = hyp_proof {
                let p_new = match tenv.pack_ctx(&ctx) {
                    Some(c) => tenv.mk_apply("mpbid", vec![c, subject_f, new_f.clone()], vec![hp, p_bi], sp)?,
                    None => tenv.mk_apply("mpbi", vec![subject_f, new_f.clone()], vec![hp, p_bi], sp)?,
                };
                let mut new_ctx = ctx.clone();
                new_ctx.push((hn, new_f.clone()));
                let target = goal.target;
                let g1 = Goal { ctx: new_ctx.clone(), target: target.clone(), var_map: goal.var_map };
                Ok((
                    vec![g1],
                    Box::new(move |te, mut ps| {
                        let p = ps.remove(0);
                        let t1 = te.goal_ty(&new_ctx, &target);
                        let imp_p = te.export_ctx(&ctx, new_f.clone(), target.clone(), (p, t1), sp)?;
                        Ok(te.mp_ctx(&ctx, new_f, target, p_new, imp_p, sp)?.0)
                    }),
                ))
            } else {
                let old_t = goal.target;
                let g1 = Goal { ctx: goal.ctx, target: new_f.clone(), var_map: goal.var_map };
                Ok((
                    vec![g1],
                    Box::new(move |te, mut ps| {
                        let p = ps.remove(0);
                        let t1 = te.goal_ty(&ctx, &new_f);
                        match te.pack_ctx(&ctx) {
                            Some(c) => Ok(te.mk_apply("mpbird", vec![c, old_t, new_f], vec![(p, t1), p_bi], sp)?.0),
                            None => Ok(te.mk_apply("mpbir", vec![old_t, new_f], vec![(p, t1), p_bi], sp)?.0),
                        }
                    }),
                ))
            }
        }

        Tactic::Simp { extras, span } => {
            // Validate explicit extras against active_budget
            let mut extra_ids: Vec<(u32, String, BudgetMask)> = Vec::new();
            for ex_nm in extras {
                let &tid = tenv.env.thm_by_name.get(ex_nm).ok_or_else(|| {
                    format!("{}:{}: simp: unknown lemma '{}'", span.line, span.col, ex_nm)
                })?;
                let th = &tenv.env.thms[tid as usize];
                if !th.actual_axioms.is_subset_of(tenv.budget) {
                    let dis = th.actual_axioms.diff(tenv.budget).axiom_names();
                    return Err(format!(
                        "{}:{}: simp lemma '{}' exceeds active budget {} (uses disallowed axioms {:?})",
                        span.line, span.col, ex_nm, tenv.budget, dis
                    ));
                }
                extra_ids.push((tid, th.name.clone(), th.actual_axioms));
            }
            let cands: Vec<(u32, String, BudgetMask, bool)> = {
                let mut v: Vec<(u32, String, BudgetMask, bool)> = tenv
                    .env
                    .registry
                    .simp_candidates(tenv.budget)
                    .into_iter()
                    .map(|r| (r.thm_id, r.thm_name.clone(), r.axioms, matches!(r.kind, SimpKind::Fact(_))))
                    .collect();
                for (tid, nm, mask) in extra_ids {
                    let wb = tenv.tid_of("wb");
                    let weq = tenv.tid_of("weq");
                    let is_fact = !matches!(&tenv.env.thms[tid as usize].concl, KExpr::App(t, _) if *t == wb || *t == weq);
                    v.push((tid, nm, mask, is_fact));
                }
                v.sort_by(|a, b| a.2.strength_rank().cmp(&b.2.strength_rank()).then_with(|| a.1.cmp(&b.1)));
                v
            };

            let mut cur_t = goal.target.clone();
            let mut rw_steps: Vec<(KExpr, KExpr, (KProof, KExpr))> = Vec::new();
            let mut visited: BTreeSet<ExprKey> = BTreeSet::new();
            visited.insert(ExprKey::of(&cur_t));

            if kexpr_size(&cur_t, MAX_SIMP_EXPR_NODES) <= MAX_SIMP_EXPR_NODES {
            for _ in 0..MAX_SIMP_STEPS {
                let mut fired = false;
                for &(tid, _, _, is_fact) in &cands {
                    if is_fact {
                        continue;
                    }
                    let snap = tenv.snapshot();
                    match tenv.try_rewrite_formula_with_thm(&goal.ctx, tid, &[], false, &cur_t, *span) {
                        Ok(Some((p_bi, next_t))) => {
                            if kexpr_size(&next_t, MAX_SIMP_EXPR_NODES) > MAX_SIMP_EXPR_NODES {
                                tenv.restore(snap);
                                continue;
                            }
                            let k = ExprKey::of(&next_t);
                            if visited.insert(k) {
                                rw_steps.push((cur_t.clone(), next_t.clone(), p_bi));
                                cur_t = next_t;
                                fired = true;
                                break;
                            }
                            tenv.restore(snap);
                        }
                        Ok(None) | Err(_) => {
                            tenv.restore(snap);
                        }
                    }
                }
                if !fired {
                    break;
                }
            }
            }

            // Try closing `cur_t` via `refl`, `assumption`, weakest-first `@[simp]` unit fact, or `soft_type`!
            // Roll back `TacEnv` on every rejected speculative probe so unused axioms never leak (MEDIUM-1 fix).
            let mid_goal = Goal { ctx: goal.ctx.clone(), target: cur_t.clone(), var_map: goal.var_map.clone() };
            let mut closed: Option<KProof> = None;
            for probe in [Tactic::Refl { span: *span }, Tactic::Assumption { span: *span }] {
                let snap = tenv.snapshot();
                if let Ok((_, v)) = apply_tactic(tenv, mid_goal.clone(), &probe) {
                    if let Ok(kp) = v(tenv, vec![]) {
                        closed = Some(kp);
                        break;
                    }
                }
                tenv.restore(snap);
            }
            if closed.is_none() {
                let want_cur = tenv.goal_ty(&goal.ctx, &cur_t);
                for &(tid, _, _, is_fact) in &cands {
                    if !is_fact {
                        continue;
                    }
                    let th = tenv.env.thms[tid as usize].clone();
                    if !th.hyps.is_empty() {
                        continue;
                    }
                    let mut slots = vec![None; th.args.len()];
                    if Env::match_pattern(&th.concl, &cur_t, &mut slots) && slots.iter().all(|s| s.is_some()) {
                        let fargs: Vec<KExpr> = slots.into_iter().map(|s| s.unwrap()).collect();
                        if tenv.env.check_thm_args_valid(tid, &fargs, tenv.vars, *span).is_ok() {
                            let snap = tenv.snapshot();
                            let attempt = tenv
                                .mk_apply_id(tid, fargs, vec![], *span)
                                .and_then(|bp| tenv.lift(&goal.ctx, bp, *span))
                                .and_then(|(lp, got)| tenv.ensure_conv(lp, &got, &want_cur, *span));
                            if let Ok(kp) = attempt {
                                closed = Some(kp);
                                break;
                            }
                            tenv.restore(snap);
                        }
                    }
                }
                if closed.is_none() {
                    let snap = tenv.snapshot();
                    if let Ok(kp) = tenv.solve_soft_type(&goal.ctx, &cur_t, *span) {
                        closed = Some(kp);
                    } else {
                        tenv.restore(snap);
                    }
                }
            }

            let ctx = goal.ctx;
            let sp = *span;
            let replay = move |te: &mut TacEnv<'_>, mut p: KProof| -> Result<KProof, String> {
                for (old_f, new_f, p_bi) in rw_steps.into_iter().rev() {
                    let tn = te.goal_ty(&ctx, &new_f);
                    p = match te.pack_ctx(&ctx) {
                        Some(c) => te.mk_apply("mpbird", vec![c, old_f, new_f], vec![(p, tn), p_bi], sp)?.0,
                        None => te.mk_apply("mpbir", vec![old_f, new_f], vec![(p, tn), p_bi], sp)?.0,
                    };
                }
                Ok(p)
            };

            if let Some(cp) = closed {
                let fin = replay(tenv, cp)?;
                Ok((vec![], Box::new(move |_, _| Ok(fin))))
            } else {
                Ok((vec![mid_goal], Box::new(move |te, mut ps| replay(te, ps.remove(0)))))
            }
        }

        Tactic::ByContra { name, span } => {
            let ng = tenv.mk_wn(goal.target.clone());
            let mut new_ctx = goal.ctx.clone();
            new_ctx.push((name.clone(), ng.clone()));
            let g1 = Goal { ctx: new_ctx.clone(), target: goal.target.clone(), var_map: goal.var_map };
            let old_ctx = goal.ctx;
            let target = goal.target;
            let sp = *span;
            Ok((
                vec![g1],
                Box::new(move |te, mut ps| {
                    let p = ps.remove(0);
                    let t1 = te.goal_ty(&new_ctx, &target);
                    let ep = te.export_ctx(&old_ctx, ng.clone(), target.clone(), (p, t1), sp)?;
                    match te.pack_ctx(&old_ctx) {
                        Some(c) => Ok(te.mk_apply("pm2_18d", vec![c, target], vec![ep], sp)?.0),
                        None => {
                            let l = te.mk_apply("pm2_18", vec![target.clone()], vec![], sp)?;
                            Ok(te.mk_apply("ax_mp", vec![te.mk_wi(ng, target.clone()), target], vec![ep, l], sp)?.0)
                        }
                    }
                }),
            ))
        }

        Tactic::Contradiction { span } => {
            let wn = tenv.tid_of("wn");
            let mut all: Vec<(KExpr, (KProof, KExpr))> = Vec::new();
            for i in 0..goal.ctx.len() {
                all.push((goal.ctx[i].1.clone(), tenv.project_ctx(&goal.ctx, i, *span)?));
            }
            let tops: Vec<(ProofBinding, KExpr)> = tenv.top_proof_env.values().cloned().collect();
            for (b, f) in tops {
                let raw = match b { ProofBinding::Hyp(i) => KProof::Hyp(i), ProofBinding::Let(s) => KProof::LetRef(s) };
                all.push((f.clone(), tenv.lift(&goal.ctx, (raw, f), *span)?));
            }
            for (f_neg, p_neg) in &all {
                if let KExpr::App(tid, args) = f_neg {
                    if *tid == wn {
                        let inner = &args[0];
                        for (f_pos, p_pos) in &all {
                            if f_pos == inner {
                                let lem = tenv.mk_apply("pm2_24", vec![inner.clone(), goal.target.clone()], vec![], *span)?;
                                let lem_c = tenv.lift(&goal.ctx, lem, *span)?;
                                let mid = tenv.mp_ctx(
                                    &goal.ctx,
                                    inner.clone(),
                                    tenv.mk_wi(f_neg.clone(), goal.target.clone()),
                                    p_pos.clone(),
                                    lem_c,
                                    *span,
                                )?;
                                let (kp, _) = tenv.mp_ctx(&goal.ctx, f_neg.clone(), goal.target.clone(), p_neg.clone(), mid, *span)?;
                                return Ok((vec![], Box::new(move |_, _| Ok(kp))));
                            }
                        }
                    }
                }
            }
            Err(format!("{}:{}: contradiction failed; no complementary `P` and `~P` hypotheses found", span.line, span.col))
        }

        Tactic::Trivial { span } => {
            for probe in [
                Tactic::Refl { span: *span },
                Tactic::Assumption { span: *span },
                Tactic::Contradiction { span: *span },
            ] {
                let snap = tenv.snapshot();
                if let Ok(r) = apply_tactic(tenv, goal.clone(), &probe) {
                    return Ok(r);
                }
                tenv.restore(snap);
            }
            apply_tactic(tenv, goal, &Tactic::SoftType { span: *span })
        }

        Tactic::EqChain { span } => run_eq_chain(tenv, goal, *span),

        Tactic::Arith { span } => run_arith(tenv, goal, *span),

        Tactic::Tauto { span } => run_tauto(tenv, goal, *span),
    }
}

fn apply_term_or_hyp(
    tenv: &mut TacEnv<'_>,
    goal: Goal,
    term: &str,
    expr_args: &[ast::Expr],
    auto_hyp: Option<&str>,
    span: Span,
) -> Result<(Vec<Goal>, Validator), String> {
    let wi = tenv.tid_of("wi");
    let ctx = goal.ctx.clone();
    let target = goal.target.clone();

    // Case 1: local hypothesis
    if expr_args.is_empty() {
        if let Some((hf, hp, _)) = tenv.lookup_hyp(&ctx, term, span)? {
            let (prems, tail) = peel_implications(&hf, wi);
            // Find suffix split matching `target` (preferring fewest remaining arrows = largest `k`)
            let mut split_k: Option<usize> = None;
            let mut rem_suffix = tail;
            for k in (0..=prems.len()).rev() {
                if rem_suffix == target {
                    split_k = Some(k);
                    break;
                }
                if k > 0 {
                    rem_suffix = tenv.mk_wi(prems[k - 1].clone(), rem_suffix);
                }
            }
            let Some(k) = split_k else {
                return Err(format!(
                    "{}:{}: apply hypothesis '{}' (type '{}') does not conclude '{}'",
                    span.line,
                    span.col,
                    term,
                    tenv.env.fmt_kexpr(&hf, tenv.vars),
                    tenv.env.fmt_kexpr(&target, tenv.vars)
                ));
            };
            let needed = prems[..k].to_vec();
            let subgoals: Vec<Goal> = needed
                .iter()
                .map(|nf| Goal { ctx: ctx.clone(), target: nf.clone(), var_map: goal.var_map.clone() })
                .collect();
            return Ok((
                subgoals,
                Box::new(move |te, ps| {
                    let mut cur = hp;
                    let mut rem = hf;
                    for (p, nf) in ps.into_iter().zip(needed.into_iter()) {
                        let rest = match rem {
                            KExpr::App(_, args) => args[1].clone(),
                            _ => unreachable!(),
                        };
                        let pt = te.goal_ty(&ctx, &nf);
                        cur = te.mp_ctx(&ctx, nf, rest.clone(), (p, pt), cur, span)?;
                        rem = rest;
                    }
                    Ok(cur.0)
                }),
            ));
        }
    }

    // Case 2: global axiom/theorem
    let &tid = tenv.env.thm_by_name.get(term).ok_or_else(|| {
        format!("{}:{}: apply: unknown hypothesis or theorem '{}'", span.line, span.col, term)
    })?;
    let thm = tenv.env.thms[tid as usize].clone();
    if !thm.actual_axioms.is_subset_of(tenv.budget) {
        let ex = thm.actual_axioms.diff(tenv.budget).axiom_names();
        return Err(format!(
            "{}:{}: apply '{}' exceeds active budget {} (uses disallowed axioms {:?})",
            span.line, span.col, term, tenv.budget, ex
        ));
    }
    if !thm.hyps.is_empty() && !ctx.is_empty() {
        return Err(format!(
            "{}:{}: apply '{}' has {} rule hypothesis(es) and cannot be applied under non-empty local context (use implication form `H -> C`)",
            span.line, span.col, term, thm.hyps.len()
        ));
    }

    let empty_dum = BTreeMap::new();
    let mut base_slots = vec![None; thm.args.len()];
    if !expr_args.is_empty() {
        if expr_args.len() != thm.args.len() {
            return Err(format!(
                "{}:{}: '{}' expects {} expression argument(s), got {}",
                span.line, span.col, term, thm.args.len(), expr_args.len()
            ));
        }
        for (i, ea) in expr_args.iter().enumerate() {
            if let Some((ke, _, _)) = tenv.env.elab_expr(ea, &goal.var_map, &empty_dum, tenv.vars, true)? {
                base_slots[i] = Some(ke);
            }
        }
    }

    let (prems, tail) = peel_implications(&thm.concl, wi);
    let mut chosen: Option<(usize, Vec<Option<KExpr>>)> = None;
    let mut suf = tail;
    for k in (0..=prems.len()).rev() {
        let mut trial = base_slots.clone();
        if Env::match_pattern(&suf, &target, &mut trial) {
            chosen = Some((k, trial));
            break;
        }
        if k > 0 {
            suf = tenv.mk_wi(prems[k - 1].clone(), suf);
        }
    }
    let Some((k, mut slots)) = chosen else {
        return Err(format!(
            "{}:{}: apply '{}' does not match goal '{}'",
            span.line, span.col, term, tenv.env.fmt_kexpr(&target, tenv.vars)
        ));
    };

    // If `auto_hyp` given (from `induction h`), match it against a premise to populate slots!
    let mut auto_hyp_formula: Option<(String, KExpr)> = None;
    if let Some(hn) = auto_hyp {
        if let Some((hf, _, _)) = tenv.lookup_hyp(&ctx, hn, span)? {
            for prem in &prems[..k] {
                let mut trial = slots.clone();
                if Env::match_pattern(prem, &hf, &mut trial) {
                    slots = trial;
                    break;
                }
            }
            for (_, hpat) in &thm.hyps {
                let mut trial = slots.clone();
                if Env::match_pattern(hpat, &hf, &mut trial) {
                    slots = trial;
                    break;
                }
            }
            auto_hyp_formula = Some((hn.to_string(), hf));
        } else {
            return Err(format!("{}:{}: induction: unknown hypothesis '{}'", span.line, span.col, hn));
        }
    }

    let mut final_args = Vec::with_capacity(thm.args.len());
    for (i, s) in slots.into_iter().enumerate() {
        let e = s.ok_or_else(|| {
            format!(
                "{}:{}: apply '{}' could not infer argument '{}' (#{}) (pass explicit arguments `apply {}(...)`)",
                span.line, span.col, term, thm.args[i].name, i + 1, term
            )
        })?;
        final_args.push(e);
    }
    tenv.env.check_thm_args_valid(tid, &final_args, tenv.vars, span)?;

    let inst_hyps: Vec<KExpr> = thm.hyps.iter().map(|(_, hf)| Env::subst_kexpr(hf, &final_args, &[])).collect();
    let inst_prems: Vec<KExpr> = prems[..k].iter().map(|pf| Env::subst_kexpr(pf, &final_args, &[])).collect();
    let inst_concl = Env::subst_kexpr(&thm.concl, &final_args, &[]);

    let mut subgoals: Vec<Goal> = Vec::new();
    let mut auto_discharged_hyp: Vec<bool> = Vec::new();
    for hf in &inst_hyps {
        if auto_hyp_formula.as_ref().map_or(false, |(_, f)| f == hf) {
            auto_discharged_hyp.push(true);
        } else {
            auto_discharged_hyp.push(false);
            subgoals.push(Goal { ctx: ctx.clone(), target: hf.clone(), var_map: goal.var_map.clone() });
        }
    }
    let mut auto_discharged_prem: Vec<bool> = Vec::new();
    for pf in &inst_prems {
        if auto_hyp_formula.as_ref().map_or(false, |(_, f)| f == pf) {
            auto_discharged_prem.push(true);
        } else {
            auto_discharged_prem.push(false);
            subgoals.push(Goal { ctx: ctx.clone(), target: pf.clone(), var_map: goal.var_map.clone() });
        }
    }

    Ok((
        subgoals,
        Box::new(move |te, ps| {
            let mut it = ps.into_iter();
            let mut hyp_proofs = Vec::with_capacity(inst_hyps.len());
            for (hf, is_auto) in inst_hyps.into_iter().zip(auto_discharged_hyp.into_iter()) {
                if is_auto {
                    let hn = &auto_hyp_formula.as_ref().unwrap().0;
                    let (_, hp, _) = te.lookup_hyp(&ctx, hn, span)?.unwrap();
                    hyp_proofs.push(hp);
                } else {
                    let p = it.next().unwrap();
                    let pt = te.goal_ty(&ctx, &hf);
                    hyp_proofs.push((p, pt));
                }
            }
            let base = te.mk_apply_id(tid, final_args, hyp_proofs, span)?;
            let mut cur = te.lift(&ctx, base, span)?;
            let mut rem = inst_concl;
            for (pf, is_auto) in inst_prems.into_iter().zip(auto_discharged_prem.into_iter()) {
                let rest = match rem {
                    KExpr::App(_, args) => args[1].clone(),
                    _ => unreachable!(),
                };
                let pp = if is_auto {
                    let hn = &auto_hyp_formula.as_ref().unwrap().0;
                    te.lookup_hyp(&ctx, hn, span)?.unwrap().1
                } else {
                    let p = it.next().unwrap();
                    let pt = te.goal_ty(&ctx, &pf);
                    (p, pt)
                };
                cur = te.mp_ctx(&ctx, pf, rest.clone(), pp, cur, span)?;
                rem = rest;
            }
            Ok(cur.0)
        }),
    ))
}

fn execute_tactics_on_goal(
    tenv: &mut TacEnv<'_>,
    initial: Goal,
    tactics: &[Tactic],
    span: Span,
) -> Result<KProof, String> {
    let initial_want = tenv.goal_ty(&initial.ctx, &initial.target);
    let mut goals = vec![initial];
    let mut history: Vec<(usize, Validator)> = Vec::new();
    tenv.record_goals(span, false, &goals);

    let mut last_span = span;
    for tac in tactics {
        let tsp = tactic_span(tac);
        last_span = tsp;
        tenv.record_goals(tsp, false, &goals);
        if goals.is_empty() {
            return Err(format!("{}:{}: no remaining goals to apply tactic to", tsp.line, tsp.col));
        }
        let g = goals.remove(0);
        let (subs, val) = apply_tactic(tenv, g, tac)?;
        let n_sub = subs.len();
        for (i, sg) in subs.into_iter().enumerate() {
            goals.insert(i, sg);
        }
        tenv.record_goals(tsp, true, &goals);
        history.push((n_sub, val));
    }

    if !goals.is_empty() {
        if tactics.is_empty() {
            tenv.record_goals(last_span, true, &goals);
        }
        let mut msg = format!("{}:{}: unsolved goal(s) ({} remaining):", span.line, span.col, goals.len());
        for (i, g) in goals.iter().take(3).enumerate() {
            msg.push_str(&format!("\n  goal #{}:", i + 1));
            for (hn, hf) in &g.ctx {
                msg.push_str(&format!("\n    {} : {}", hn, tenv.env.fmt_kexpr(hf, tenv.vars)));
            }
            msg.push_str(&format!("\n    |- {}", tenv.env.fmt_kexpr(&g.target, tenv.vars)));
        }
        return Err(msg);
    }

    let mut proofs: Vec<KProof> = Vec::new();
    for (n_sub, val) in history.into_iter().rev() {
        let args: Vec<KProof> = proofs.drain(0..n_sub).collect();
        let combined = val(tenv, args)?;
        proofs.insert(0, combined);
    }
    debug_assert_eq!(proofs.len(), 1);
    let final_p = proofs.pop().unwrap();
    if let Some(got) = kproof_concl(&final_p, tenv.top_proof_env) {
        if got != &initial_want {
            return Err(format!(
                "{}:{}: tactic produced unexpected conclusion (was a core FOL helper lemma shadowed?)\n  expected: {}\n  got     : {}",
                span.line,
                span.col,
                tenv.env.fmt_kexpr(&initial_want, tenv.vars),
                tenv.env.fmt_kexpr(got, tenv.vars)
            ));
        }
    }
    Ok(final_p)
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn run_tactic_block(
    env: &Env,
    tactics: &[Tactic],
    target: &KExpr,
    span: Span,
    var_map: &BTreeMap<String, u32>,
    vars: &mut Vec<LocalVarInfo>,
    next_bv: &mut u32,
    top_proof_env: &BTreeMap<String, (ProofBinding, KExpr)>,
    next_let_slot: &mut u32,
    used_calls: &mut BTreeSet<u32>,
    all_checked_axioms: &mut BudgetMask,
    budget: BudgetMask,
    recorder: Option<&mut GoalRecorder>,
) -> Result<KProof, String> {
    let mut tenv = TacEnv {
        env,
        vars,
        next_bv,
        top_proof_env,
        next_let_slot,
        used_calls,
        all_checked_axioms,
        budget,
        recorder,
    };
    let initial = Goal { ctx: Vec::new(), target: target.clone(), var_map: var_map.clone() };
    execute_tactics_on_goal(&mut tenv, initial, tactics, span)
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn run_calc_standalone(
    env: &Env,
    steps: &[CalcStep],
    span: Span,
    var_map: &mut BTreeMap<String, u32>,
    vars: &mut Vec<LocalVarInfo>,
    next_bv: &mut u32,
    top_proof_env: &BTreeMap<String, (ProofBinding, KExpr)>,
    next_let_slot: &mut u32,
    used_calls: &mut BTreeSet<u32>,
    all_checked_axioms: &mut BudgetMask,
    budget: BudgetMask,
    recorder: Option<&mut GoalRecorder>,
) -> Result<(KProof, KExpr), String> {
    let mut tenv = TacEnv {
        env,
        vars,
        next_bv,
        top_proof_env,
        next_let_slot,
        used_calls,
        all_checked_axioms,
        budget,
        recorder,
    };
    tenv.build_calc(&[], var_map, steps, span)
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn solve_by_cluster_standalone(
    env: &Env,
    target: &KExpr,
    span: Span,
    vars: &mut Vec<LocalVarInfo>,
    next_bv: &mut u32,
    top_proof_env: &BTreeMap<String, (ProofBinding, KExpr)>,
    used_calls: &mut BTreeSet<u32>,
    all_checked_axioms: &mut BudgetMask,
    budget: BudgetMask,
) -> Result<KProof, String> {
    let mut dummy_let = 0u32;
    let mut tenv = TacEnv {
        env,
        vars,
        next_bv,
        top_proof_env,
        next_let_slot: &mut dummy_let,
        used_calls,
        all_checked_axioms,
        budget,
        recorder: None,
    };
    tenv.solve_soft_type(&[], target, span)
}
