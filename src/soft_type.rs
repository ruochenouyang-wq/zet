//! Strength-Budgeted Soft-Type Calculus (`SB-STC`), tagged-structure instance registry,
//! conservative `def_unique` metadata, and budget-filtered `@[simp]` lemma table.
//!
//! Security & Determinism Guarantees:
//!   1. Every rule stores the exact `BudgetMask` (`actual_axioms`) computed from the verified
//!      theorem in `Env` — never a user-supplied annotation.
//!   2. Every query filters strictly on `rule.axioms.is_subset_of(active_budget)` BEFORE search.
//!   3. Candidate selection uses monotone branch-and-bound ordered by
//!      `(BudgetMask::strength_rank, step_count, rule_path)` — weakest-footprint first,
//!      100% deterministic (`BTreeMap`/`BTreeSet` only; zero `HashMap`/`HashSet`).
//!   4. Bounded depth (`MAX_SEARCH_DEPTH = 6`) and expansion budget (`MAX_EXPANSIONS = 2048`)
//!      with cycle detection (`visiting`) guarantee polynomial/instant termination.
//!   5. Every solution compiles down to an explicit `DerivedFact` which is turned into a
//!      verified kernel `KProof` (zero TCB expansion; still checked by `mm0-c` + Oracle 2).

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{ClusterKind, Span};
use crate::budget::BudgetMask;
use crate::env::{Env, KExpr, LocalVarInfo};

const MAX_SEARCH_DEPTH: usize = 6;
const MAX_EXPANSIONS: usize = 2048;

/// Structural totally-ordered key for `KExpr` (used for cycle detection & memoization).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum ExprKey {
    Var(u32),
    Dummy(u32),
    App(u32, Vec<ExprKey>),
}

impl ExprKey {
    pub(crate) fn of(e: &KExpr) -> Self {
        match e {
            KExpr::Var(i) => ExprKey::Var(*i),
            KExpr::Dummy(i, _) => ExprKey::Dummy(*i),
            KExpr::App(tid, args) => ExprKey::App(*tid, args.iter().map(Self::of).collect()),
        }
    }
}

/// A registered strength-budgeted soft-type rule (subtype, term-closure, attr, or instance).
#[derive(Clone, Debug)]
pub struct SoftTypeRule {
    pub kind: ClusterKind,
    pub label: Option<String>,
    pub thm_id: u32,
    pub thm_name: String,
    pub axioms: BudgetMask,
    /// `true` when `thm.hyps.len() == 1` (`premises = [hyp0]`), `false` when `thm.hyps.is_empty()`
    /// and `premises` are peeled implication antecedents `H_1 -> ... -> H_k -> C`.
    pub uses_hyp_form: bool,
    pub premises: Vec<KExpr>,
    pub conclusion: KExpr,
    pub head_term: u32,
    pub sub_term: Option<u32>,
}

/// Registered `@[simp]` rewrite or unit-closure lemma.
#[derive(Clone, Debug)]
pub enum SimpKind {
    Iff { lhs: KExpr, rhs: KExpr },
    Eq { lhs: KExpr, rhs: KExpr },
    Fact(KExpr),
}

#[derive(Clone, Debug)]
pub struct SimpRule {
    pub thm_id: u32,
    pub thm_name: String,
    pub axioms: BudgetMask,
    pub kind: SimpKind,
}

/// Conservative `def_unique` metadata pairing defining predicate with its proven `∃!` witness.
#[derive(Clone, Debug)]
pub struct UniqueDefInfo {
    pub def_id: u32,
    pub def_name: String,
    pub eu_thm_id: u32,
    pub eu_thm_name: String,
    pub axioms: BudgetMask,
}

/// Unified deterministic registry for Phase 2 `SB-STC`, `@[simp]`, `def_unique`, and induction.
#[derive(Clone, Debug, Default)]
pub struct SoftTypeRegistry {
    /// Soft-type name -> `def` term id (1+ regular `set` params, returns `wff`, `ret_deps == 0`).
    pub soft_types: BTreeMap<String, u32>,
    /// All registered cluster / instance rules.
    pub rules: Vec<SoftTypeRule>,
    /// Rules indexed by conclusion head `TermId`.
    pub rules_by_head: BTreeMap<u32, Vec<usize>>,
    /// Deduplication set `(kind_tag, thm_id)`.
    seen_rules: BTreeSet<(u8, u32)>,
    /// Registered `@[simp]` rules.
    pub simp_rules: Vec<SimpRule>,
    seen_simp: BTreeSet<u32>,
    /// Registered `def_unique` definitions.
    pub unique_defs: BTreeMap<String, UniqueDefInfo>,
    /// Optional default induction theorem id.
    pub default_ind_thm: Option<u32>,
}

/// Proof recipe returned by `SoftTypeRegistry::solve`.
#[derive(Clone, Debug)]
pub(crate) enum Derivation {
    /// Exact local fact `local_facts[idx]`.
    Local(usize),
    /// Apply `registry.rules[rule_idx]` with `expr_args` and derivations of its `premises`.
    Rule {
        rule_idx: usize,
        expr_args: Vec<KExpr>,
        subs: Vec<DerivedFact>,
    },
}

#[derive(Clone, Debug)]
pub(crate) struct DerivedFact {
    pub mask: BudgetMask,
    pub steps: usize,
    pub path: Vec<String>,
    pub derivation: Derivation,
}

impl DerivedFact {
    fn rank_key(&self) -> ((u8, u32, u32), usize, &[String]) {
        (self.mask.strength_rank(), self.steps, &self.path)
    }

    fn is_strictly_better_than(&self, other: &DerivedFact) -> bool {
        self.rank_key() < other.rank_key()
    }
}

/// Diagnostic entry for a candidate rule excluded solely by `active_budget`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct BlockedCandidate {
    pub thm_name: String,
    pub missing_axioms: Vec<&'static str>,
}

fn kind_tag(k: ClusterKind) -> u8 {
    match k {
        ClusterKind::Sub => 0,
        ClusterKind::Term => 1,
        ClusterKind::Attr => 2,
        ClusterKind::Instance => 3,
    }
}

/// Peel `wi` implication antecedents `H_1 -> ... -> H_k -> C` into `(vec![H_1..H_k], C)`.
pub(crate) fn peel_implications(e: &KExpr, wi_id: u32) -> (Vec<KExpr>, KExpr) {
    let mut prems = Vec::new();
    let mut cur = e.clone();
    while let KExpr::App(tid, ref args) = cur {
        if tid == wi_id && args.len() == 2 {
            prems.push(args[0].clone());
            cur = args[1].clone();
        } else {
            break;
        }
    }
    (prems, cur)
}

impl SoftTypeRegistry {
    pub fn register_soft_type(
        &mut self,
        name: String,
        def_id: u32,
    ) -> Result<(), String> {
        self.soft_types.insert(name, def_id);
        Ok(())
    }

    pub fn is_soft_type(&self, name: &str) -> bool {
        self.soft_types.contains_key(name)
    }

    pub fn register_unique_def(&mut self, info: UniqueDefInfo) {
        self.unique_defs.insert(info.def_name.clone(), info);
    }

    pub fn register_cluster(
        &mut self,
        env: &Env,
        kind: ClusterKind,
        label: Option<String>,
        sub_pred: Option<&str>,
        sup_pred: Option<&str>,
        thm_name: &str,
        active_budget: BudgetMask,
        span: Span,
    ) -> Result<(), String> {
        let &thm_id = env.thm_by_name.get(thm_name).ok_or_else(|| {
            format!("{}:{}: cluster/instance references unknown theorem '{}'", span.line, span.col, thm_name)
        })?;
        let thm = &env.thms[thm_id as usize];
        // Enforce active_budget at registration time as well as query time!
        if !thm.actual_axioms.is_subset_of(active_budget) {
            let ex = thm.actual_axioms.diff(active_budget).axiom_names();
            return Err(format!(
                "{}:{}: cannot register cluster/instance '{}' inside budget {} (theorem uses disallowed axioms {:?})",
                span.line, span.col, thm_name, active_budget, ex
            ));
        }

        let wi_id = env.term_by_name["wi"];
        let (uses_hyp_form, premises, conclusion) = if thm.hyps.is_empty() {
            let (p, c) = peel_implications(&thm.concl, wi_id);
            (false, p, c)
        } else if kind == ClusterKind::Sub && thm.hyps.len() == 1 {
            (true, vec![thm.hyps[0].1.clone()], thm.concl.clone())
        } else {
            return Err(format!(
                "{}:{}: cluster/instance theorem '{}' must use implication form `H1 -> ... -> C` with 0 rule hypotheses (or 1 hypothesis for `cluster sub`)",
                span.line, span.col, thm_name
            ));
        };

        let head_term = match &conclusion {
            KExpr::App(tid, _) => *tid,
            _ => {
                return Err(format!(
                    "{}:{}: conclusion of cluster/instance '{}' must be a predicate application",
                    span.line, span.col, thm_name
                ));
            }
        };

        let mut sub_term = None;
        match kind {
            ClusterKind::Sub => {
                if premises.len() != 1 {
                    return Err(format!(
                        "{}:{}: `cluster sub` theorem '{}' must have exact shape `Sub(...) -> Sup(...)` (got {} premise(s))",
                        span.line, span.col, thm_name, premises.len()
                    ));
                }
                let src_tid = match &premises[0] {
                    KExpr::App(tid, _) => *tid,
                    _ => {
                        return Err(format!(
                            "{}:{}: premise of `cluster sub` theorem '{}' must be a predicate application",
                            span.line, span.col, thm_name
                        ));
                    }
                };
                if let Some(sp_nm) = sub_pred {
                    let expected_tid = self
                        .soft_types
                        .get(sp_nm)
                        .copied()
                        .or_else(|| env.term_by_name.get(sp_nm).copied())
                        .ok_or_else(|| {
                            format!("{}:{}: unknown subtype predicate '{}'", span.line, span.col, sp_nm)
                        })?;
                    if src_tid != expected_tid {
                        return Err(format!(
                            "{}:{}: `cluster sub {} <: ...` mismatch: theorem '{}' has premise head '{}'",
                            span.line, span.col, sp_nm, thm_name, env.terms[src_tid as usize].name
                        ));
                    }
                }
                if let Some(sup_nm) = sup_pred {
                    let expected_tid = self
                        .soft_types
                        .get(sup_nm)
                        .copied()
                        .or_else(|| env.term_by_name.get(sup_nm).copied())
                        .ok_or_else(|| {
                            format!("{}:{}: unknown supertype predicate '{}'", span.line, span.col, sup_nm)
                        })?;
                    if head_term != expected_tid {
                        return Err(format!(
                            "{}:{}: `cluster sub ... <: {}` mismatch: theorem '{}' has conclusion head '{}'",
                            span.line, span.col, sup_nm, thm_name, env.terms[head_term as usize].name
                        ));
                    }
                }
                if src_tid == head_term && premises[0] == conclusion {
                    return Err(format!(
                        "{}:{}: trivial self-loop `cluster sub` theorem '{}' is rejected",
                        span.line, span.col, thm_name
                    ));
                }
                sub_term = Some(src_tid);
            }
            ClusterKind::Term => {
                if premises.is_empty() {
                    return Err(format!(
                        "{}:{}: `cluster term` theorem '{}' must have at least 1 premise (`H1 -> ... -> C`)",
                        span.line, span.col, thm_name
                    ));
                }
            }
            ClusterKind::Attr | ClusterKind::Instance => {}
        }

        if !self.seen_rules.insert((kind_tag(kind), thm_id)) {
            return Ok(());
        }
        let idx = self.rules.len();
        self.rules.push(SoftTypeRule {
            kind,
            label,
            thm_id,
            thm_name: thm.name.clone(),
            axioms: thm.actual_axioms,
            uses_hyp_form,
            premises,
            conclusion,
            head_term,
            sub_term,
        });
        self.rules_by_head.entry(head_term).or_default().push(idx);
        Ok(())
    }

    pub fn register_simp(
        &mut self,
        env: &Env,
        thm_name: &str,
        active_budget: BudgetMask,
        span: Span,
    ) -> Result<(), String> {
        let &thm_id = env.thm_by_name.get(thm_name).ok_or_else(|| {
            format!("{}:{}: @[simp] / simp_add references unknown theorem '{}'", span.line, span.col, thm_name)
        })?;
        let thm = &env.thms[thm_id as usize];
        if !thm.actual_axioms.is_subset_of(active_budget) {
            let ex = thm.actual_axioms.diff(active_budget).axiom_names();
            return Err(format!(
                "{}:{}: cannot register @[simp] '{}' inside budget {} (uses disallowed axioms {:?})",
                span.line, span.col, thm_name, active_budget, ex
            ));
        }
        if !thm.hyps.is_empty() {
            return Err(format!(
                "{}:{}: @[simp] theorem '{}' must have 0 rule hypotheses",
                span.line, span.col, thm_name
            ));
        }
        if !self.seen_simp.insert(thm_id) {
            return Ok(());
        }
        let wb_id = env.term_by_name["wb"];
        let weq_id = env.term_by_name["weq"];
        let kind = match &thm.concl {
            KExpr::App(tid, args) if *tid == wb_id && args.len() == 2 => {
                if args[0] == args[1] {
                    return Err(format!("{}:{}: @[simp] lemma '{}' is a trivial reflexive loop", span.line, span.col, thm_name));
                }
                SimpKind::Iff { lhs: args[0].clone(), rhs: args[1].clone() }
            }
            KExpr::App(tid, args) if *tid == weq_id && args.len() == 2 => {
                if args[0] == args[1] {
                    return Err(format!("{}:{}: @[simp] lemma '{}' is a trivial reflexive loop", span.line, span.col, thm_name));
                }
                SimpKind::Eq { lhs: args[0].clone(), rhs: args[1].clone() }
            }
            other => SimpKind::Fact(other.clone()),
        };
        self.simp_rules.push(SimpRule {
            thm_id,
            thm_name: thm.name.clone(),
            axioms: thm.actual_axioms,
            kind,
        });
        Ok(())
    }

    /// Return all `@[simp]` rules strictly allowed under `active_budget`, sorted by
    /// ascending `(strength_rank, thm_name)` (weakest-footprint first, deterministic).
    pub fn simp_candidates(&self, active_budget: BudgetMask) -> Vec<&SimpRule> {
        let mut out: Vec<&SimpRule> = self
            .simp_rules
            .iter()
            .filter(|r| r.axioms.is_subset_of(active_budget))
            .collect();
        out.sort_by(|a, b| {
            a.axioms
                .strength_rank()
                .cmp(&b.axioms.strength_rank())
                .then_with(|| a.thm_name.cmp(&b.thm_name))
        });
        out
    }

    /// Find the weakest-footprint derivation of `target` from `local_facts` using ONLY
    /// clusters/instances with `rule.axioms ⊆ active_budget`.
    /// On failure, returns the sorted list of matching over-budget candidates (for diagnostics only).
    pub(crate) fn solve(
        &self,
        env: &Env,
        local_facts: &[KExpr],
        target: &KExpr,
        active_budget: BudgetMask,
        allow_hyp_form: bool,
        vars: &[LocalVarInfo],
    ) -> Result<DerivedFact, Vec<BlockedCandidate>> {
        let mut visiting: BTreeSet<ExprKey> = BTreeSet::new();
        let mut blocked: BTreeSet<BlockedCandidate> = BTreeSet::new();
        let mut expansions: usize = 0;

        if let Some(df) = self.solve_rec(
            env,
            local_facts,
            target,
            active_budget,
            allow_hyp_form,
            vars,
            MAX_SEARCH_DEPTH,
            &mut visiting,
            &mut blocked,
            &mut expansions,
        ) {
            debug_assert!(df.mask.is_subset_of(active_budget));
            Ok(df)
        } else {
            Err(blocked.into_iter().collect())
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn solve_rec(
        &self,
        env: &Env,
        local_facts: &[KExpr],
        target: &KExpr,
        active_budget: BudgetMask,
        allow_hyp_form: bool,
        vars: &[LocalVarInfo],
        depth: usize,
        visiting: &mut BTreeSet<ExprKey>,
        blocked: &mut BTreeSet<BlockedCandidate>,
        expansions: &mut usize,
    ) -> Option<DerivedFact> {
        // 1. Direct local fact match (cost = EMPTY, 0 steps — always optimal!)
        for (idx, lf) in local_facts.iter().enumerate() {
            if lf == target {
                return Some(DerivedFact {
                    mask: BudgetMask::EMPTY,
                    steps: 0,
                    path: Vec::new(),
                    derivation: Derivation::Local(idx),
                });
            }
        }
        if depth == 0 || *expansions >= MAX_EXPANSIONS {
            return None;
        }
        let key = ExprKey::of(target);
        if !visiting.insert(key.clone()) {
            return None;
        }
        *expansions += 1;

        let head = match target {
            KExpr::App(tid, _) => *tid,
            _ => {
                visiting.remove(&key);
                return None;
            }
        };

        let mut best: Option<DerivedFact> = None;

        if let Some(cand_indices) = self.rules_by_head.get(&head) {
            // Partition into allowed vs blocked; sort allowed by `(strength_rank, thm_name)`
            let mut allowed: Vec<usize> = Vec::new();
            for &ridx in cand_indices {
                let rule = &self.rules[ridx];
                if rule.uses_hyp_form && !allow_hyp_form {
                    continue;
                }
                if rule.axioms.is_subset_of(active_budget) {
                    allowed.push(ridx);
                } else {
                    // Record diagnostic only if conclusion actually matches `target`
                    let thm = &env.thms[rule.thm_id as usize];
                    let mut slots = vec![None; thm.args.len()];
                    if Env::match_pattern(&rule.conclusion, target, &mut slots) {
                        blocked.insert(BlockedCandidate {
                            thm_name: rule.thm_name.clone(),
                            missing_axioms: rule.axioms.diff(active_budget).axiom_names(),
                        });
                    }
                }
            }
            allowed.sort_by(|&a, &b| {
                let ra = &self.rules[a];
                let rb = &self.rules[b];
                ra.axioms
                    .strength_rank()
                    .cmp(&rb.axioms.strength_rank())
                    .then_with(|| ra.thm_name.cmp(&rb.thm_name))
            });

            for ridx in allowed {
                if *expansions >= MAX_EXPANSIONS {
                    break;
                }
                let rule = &self.rules[ridx];
                // Monotone branch-and-bound: if `rule.axioms` alone cannot beat `best.mask`,
                // no later rule can either (since `allowed` is sorted by `strength_rank`)!
                if let Some(ref b) = best {
                    let r_rank = rule.axioms.strength_rank();
                    let b_rank = b.mask.strength_rank();
                    if r_rank > b_rank {
                        break;
                    }
                }

                let thm = &env.thms[rule.thm_id as usize];
                let mut base_slots = vec![None; thm.args.len()];
                if !Env::match_pattern(&rule.conclusion, target, &mut base_slots) {
                    continue;
                }

                // Expand all consistent bindings for any remaining unbound variables via local_facts
                // (e.g. `is_nat(a) -> is_nat(b) -> is_nat_add(a, b, r) -> is_nat(r)` binds `a, b` from `is_nat_add`!).
                let mut assignments: Vec<Vec<Option<KExpr>>> = vec![base_slots];
                let mut changed = true;
                let mut rounds = 0;
                while changed && rounds < 8 {
                    changed = false;
                    rounds += 1;
                    let mut next_assigns: Vec<Vec<Option<KExpr>>> = Vec::new();
                    for slots in assignments {
                        if slots.iter().all(|s| s.is_some()) {
                            next_assigns.push(slots);
                            continue;
                        }
                        // Find a premise containing at least one unbound slot (preferring one with the most bound slots)
                        let mut pick: Option<(usize, usize)> = None;
                        for (pi, prem) in rule.premises.iter().enumerate() {
                            if !Env::all_vars_bound(prem, &slots) {
                                let bound_cnt = count_bound_vars(prem, &slots);
                                if pick.is_none() || bound_cnt > pick.unwrap().1 {
                                    pick = Some((pi, bound_cnt));
                                }
                            }
                        }
                        let Some((pi, _)) = pick else {
                            continue;
                        };
                        let prem = &rule.premises[pi];
                        for lf in local_facts {
                            let mut trial = slots.clone();
                            if Env::match_pattern(prem, lf, &mut trial) && trial != slots {
                                changed = true;
                                next_assigns.push(trial);
                                if next_assigns.len() >= 32 {
                                    break;
                                }
                            }
                        }
                    }
                    assignments = next_assigns;
                    if assignments.is_empty() {
                        break;
                    }
                }

                for slots in assignments {
                    if !slots.iter().all(|s| s.is_some()) {
                        continue;
                    }
                    let final_args: Vec<KExpr> = slots.into_iter().map(|s| s.unwrap()).collect();
                    // Verify sort, bound-var, and MMB disjoint-variable constraints strictly!
                    if env.check_thm_args_valid(rule.thm_id, &final_args, vars, Span { line: 0, col: 0 }).is_err() {
                        continue;
                    }
                    let mut subs = Vec::with_capacity(rule.premises.len());
                    let mut total_mask = rule.axioms;
                    let mut total_steps = 1usize;
                    let mut path = vec![rule.thm_name.clone()];
                    let mut ok = true;
                    for prem in &rule.premises {
                        let inst = Env::subst_kexpr(prem, &final_args, &[]);
                        match self.solve_rec(
                            env,
                            local_facts,
                            &inst,
                            active_budget,
                            allow_hyp_form,
                            vars,
                            depth - 1,
                            visiting,
                            blocked,
                            expansions,
                        ) {
                            Some(sub_df) => {
                                total_mask = total_mask.union(sub_df.mask);
                                if !total_mask.is_subset_of(active_budget) {
                                    ok = false;
                                    break;
                                }
                                total_steps += sub_df.steps;
                                path.extend(sub_df.path.iter().cloned());
                                subs.push(sub_df);
                            }
                            None => {
                                ok = false;
                                break;
                            }
                        }
                    }
                    if ok {
                        let cand = DerivedFact {
                            mask: total_mask,
                            steps: total_steps,
                            path,
                            derivation: Derivation::Rule { rule_idx: ridx, expr_args: final_args, subs },
                        };
                        if best.as_ref().map_or(true, |b| cand.is_strictly_better_than(b)) {
                            best = Some(cand);
                        }
                    }
                }
            }
        }

        visiting.remove(&key);
        best
    }
}

fn count_bound_vars(e: &KExpr, slots: &[Option<KExpr>]) -> usize {
    match e {
        KExpr::Var(i) => usize::from(slots[*i as usize].is_some()),
        KExpr::Dummy(_, _) => 0,
        KExpr::App(_, args) => args.iter().map(|a| count_bound_vars(a, slots)).sum(),
    }
}
