//! Proof-producing equality, arithmetic, and propositional automation (`eq_chain`, `arith`,
//! `tauto`) plus LSP `GoalRecorder` snapshots.
//!
//! Zero-TCB guarantee: every proof step is synthesized via `TacEnv::mk_apply`, `apply_tactic`,
//! or `solve_soft_type`, wrapped in `TacSnapshot` rollback so failed probes never leak axioms
//! or pollute `used_calls`. Lazy equality/uniqueness recipes ensure `arith` only emits
//! non-FOL lemmas (such as `zero_unique` using `ax_ext`) when they are genuinely required on
//! the selected proof path.
//!
//! 100% deterministic (`BTreeMap`, `BTreeSet`, `VecDeque` — zero `HashMap`/`HashSet`).

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use crate::ast::{Span, Tactic};
use crate::env::{KExpr, KProof, ProofBinding};
use crate::soft_type::ExprKey;
use crate::tactic::{apply_tactic, Goal, TacEnv, Validator};

const MAX_EQ_NODES: usize = 256;
const MAX_EQ_EDGES: usize = 512;
const MAX_CC_ROUNDS: usize = 4;
const MAX_ARITH_ADD_DEPTH: usize = 8;
const MAX_TAUTO_DEPTH: usize = 6;
const MAX_TAUTO_NODES: usize = 128;

/// Formatted single open proof goal for LSP `zet/goalState`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GoalEntry {
    pub hyps: Vec<(String, String)>,
    pub target: String,
}

/// Goal list captured at a tactic source location (1-based `line`, `col`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GoalSnapshot {
    pub line: usize,
    pub col: usize,
    pub after: bool,
    pub thm_name: String,
    pub goals: Vec<GoalEntry>,
}

/// Optional recorder attached during LSP analysis to capture live proof states.
#[derive(Clone, Debug, Default)]
pub struct GoalRecorder {
    pub current_thm: String,
    pub snapshots: Vec<GoalSnapshot>,
}

impl GoalRecorder {
    pub fn set_theorem(&mut self, name: impl Into<String>) {
        self.current_thm = name.into();
    }

    pub(crate) fn record(&mut self, tenv: &TacEnv<'_>, span: Span, after: bool, goals: &[Goal]) {
        // Order top-level hypotheses deterministically: Hyps by index, then Lets by slot.
        let mut top_ordered: Vec<(u8, u32, &str, &KExpr)> = tenv
            .top_proof_env
            .iter()
            .map(|(nm, (b, f))| match *b {
                ProofBinding::Hyp(i) => (0u8, i, nm.as_str(), f),
                ProofBinding::Let(s) => (1u8, s, nm.as_str(), f),
            })
            .collect();
        top_ordered.sort_by_key(|&(k, idx, _, _)| (k, idx));

        let mut entries = Vec::with_capacity(goals.len());
        for g in goals {
            let mut hyps = Vec::with_capacity(top_ordered.len() + g.ctx.len());
            for &(_, _, nm, f) in &top_ordered {
                hyps.push((nm.to_string(), tenv.env.fmt_kexpr(f, tenv.vars)));
            }
            for (nm, f) in &g.ctx {
                hyps.push((nm.clone(), tenv.env.fmt_kexpr(f, tenv.vars)));
            }
            entries.push(GoalEntry {
                hyps,
                target: tenv.env.fmt_kexpr(&g.target, tenv.vars),
            });
        }
        self.snapshots.push(GoalSnapshot {
            line: span.line,
            col: span.col,
            after,
            thm_name: self.current_thm.clone(),
            goals: entries,
        });
    }
}

/// Extract the primary source span of any `Tactic`.
pub(crate) fn tactic_span(tac: &Tactic) -> Span {
    match tac {
        Tactic::Intro { span, .. }
        | Tactic::Apply { span, .. }
        | Tactic::Exact { span, .. }
        | Tactic::Rw { span, .. }
        | Tactic::Simp { span, .. }
        | Tactic::Cases { span, .. }
        | Tactic::Induction { span, .. }
        | Tactic::Use { span, .. }
        | Tactic::Have { span, .. }
        | Tactic::Calc { span, .. }
        | Tactic::SoftType { span }
        | Tactic::Split { span }
        | Tactic::Left { span }
        | Tactic::Right { span }
        | Tactic::Unfold { span, .. }
        | Tactic::Refl { span }
        | Tactic::Assumption { span }
        | Tactic::ByContra { span, .. }
        | Tactic::Contradiction { span }
        | Tactic::Trivial { span }
        | Tactic::EqChain { span }
        | Tactic::Arith { span }
        | Tactic::Tauto { span }
        | Tactic::Focus { span, .. } => *span,
    }
}

#[derive(Clone, Debug)]
enum LocalOrigin {
    Ctx(usize),
    Top(ProofBinding, KExpr),
}

#[derive(Clone, Debug)]
struct LocalFact {
    formula: KExpr,
    origin: LocalOrigin,
}

fn collect_ordered_facts(tenv: &TacEnv<'_>, ctx: &[(String, KExpr)]) -> Vec<LocalFact> {
    let mut out = Vec::with_capacity(ctx.len() + tenv.top_proof_env.len());
    for (idx, (_, f)) in ctx.iter().enumerate() {
        out.push(LocalFact { formula: f.clone(), origin: LocalOrigin::Ctx(idx) });
    }
    let mut top: Vec<(u8, u32, ProofBinding, KExpr)> = tenv
        .top_proof_env
        .values()
        .map(|(b, f)| match *b {
            ProofBinding::Hyp(i) => (0u8, i, *b, f.clone()),
            ProofBinding::Let(s) => (1u8, s, *b, f.clone()),
        })
        .collect();
    top.sort_by_key(|&(k, idx, _, _)| (k, idx));
    for (_, _, b, f) in top {
        out.push(LocalFact { formula: f.clone(), origin: LocalOrigin::Top(b, f) });
    }
    out
}

fn emit_local_fact(
    tenv: &mut TacEnv<'_>,
    ctx: &[(String, KExpr)],
    origin: &LocalOrigin,
    span: Span,
) -> Result<(KProof, KExpr), String> {
    match origin {
        LocalOrigin::Ctx(idx) => tenv.project_ctx(ctx, *idx, span),
        LocalOrigin::Top(binding, f) => {
            let raw = match *binding {
                ProofBinding::Hyp(i) => KProof::Hyp(i),
                ProofBinding::Let(s) => KProof::LetRef(s),
            };
            tenv.lift(ctx, (raw, f.clone()), span)
        }
    }
}

/// Apply an implication-form theorem `name(expr_args): P_1 -> ... -> P_k -> Q` under `ctx`.
fn apply_imp_chain(
    tenv: &mut TacEnv<'_>,
    ctx: &[(String, KExpr)],
    name: &str,
    expr_args: Vec<KExpr>,
    premises: Vec<(KProof, KExpr)>,
    span: Span,
) -> Result<(KProof, KExpr), String> {
    let base = tenv.mk_apply(name, expr_args, vec![], span)?;
    let mut rem = base.1.clone();
    let mut cur = tenv.lift(ctx, base, span)?;
    let wi = tenv.tid_of("wi");
    for prem in premises {
        let (a, b) = match rem {
            KExpr::App(tid, ref args) if tid == wi && args.len() == 2 => {
                (args[0].clone(), args[1].clone())
            }
            _ => {
                return Err(format!(
                    "{}:{}: internal automation mismatch applying '{}'",
                    span.line, span.col, name
                ));
            }
        };
        cur = tenv.mp_ctx(ctx, a, b.clone(), prem, cur, span)?;
        rem = b;
    }
    Ok(cur)
}

fn mp_iff_ctx(
    tenv: &mut TacEnv<'_>,
    ctx: &[(String, KExpr)],
    a: KExpr,
    b: KExpr,
    pa: (KProof, KExpr),
    pab: (KProof, KExpr),
    span: Span,
) -> Result<(KProof, KExpr), String> {
    match tenv.pack_ctx(ctx) {
        Some(c) => tenv.mk_apply("mpbid", vec![c, a, b], vec![pa, pab], span),
        None => tenv.mk_apply("mpbi", vec![a, b], vec![pa, pab], span),
    }
}

fn thm_in_budget(tenv: &TacEnv<'_>, name: &str, ctx: &[(String, KExpr)]) -> bool {
    match tenv.env.thm_by_name.get(name) {
        Some(&tid) => {
            let th = &tenv.env.thms[tid as usize];
            th.actual_axioms.is_subset_of(tenv.budget) && (th.hyps.is_empty() || ctx.is_empty())
        }
        None => false,
    }
}

/// Lazy proof recipe for an equality `lhs = rhs` (so unused derived equalities never emit
/// `mk_apply` or bloat a theorem's verified axiom footprint!).
#[derive(Clone, Debug)]
enum EqRecipe {
    Local(LocalOrigin),
    ZeroUnique { za: usize, zb: usize },
    OmegaUnique { wa: usize, wb: usize },
    SuccUnique { a1: KExpr, a2: KExpr, s1: KExpr, s2: KExpr, f1: usize, f2: usize, max_edge_idx: usize },
}

#[derive(Clone, Debug)]
struct EqEdge {
    lhs: KExpr,
    rhs: KExpr,
    recipe: EqRecipe,
}

#[derive(Default)]
struct EqGraph {
    nodes: BTreeMap<ExprKey, KExpr>,
    edges: Vec<EqEdge>,
    adj: BTreeMap<ExprKey, Vec<(ExprKey, usize, bool)>>,
    seen_pairs: BTreeSet<(ExprKey, ExprKey)>,
}

impl EqGraph {
    fn from_local_facts(weq: u32, facts: &[LocalFact]) -> Self {
        let mut g = EqGraph::default();
        for f in facts {
            if let KExpr::App(tid, args) = &f.formula {
                if *tid == weq && args.len() == 2 && args[0] != args[1] {
                    g.add_edge(args[0].clone(), args[1].clone(), EqRecipe::Local(f.origin.clone()));
                }
            }
        }
        g
    }

    fn add_edge(&mut self, lhs: KExpr, rhs: KExpr, recipe: EqRecipe) -> bool {
        if self.edges.len() >= MAX_EQ_EDGES || self.nodes.len() >= MAX_EQ_NODES {
            return false;
        }
        let kl = ExprKey::of(&lhs);
        let kr = ExprKey::of(&rhs);
        if kl == kr {
            return false;
        }
        let pair = if kl <= kr { (kl.clone(), kr.clone()) } else { (kr.clone(), kl.clone()) };
        if !self.seen_pairs.insert(pair) {
            return false;
        }
        self.nodes.entry(kl.clone()).or_insert_with(|| lhs.clone());
        self.nodes.entry(kr.clone()).or_insert_with(|| rhs.clone());
        let eidx = self.edges.len();
        self.edges.push(EqEdge { lhs, rhs, recipe });
        self.adj.entry(kl.clone()).or_default().push((kr.clone(), eidx, false));
        self.adj.entry(kr).or_default().push((kl, eidx, true));
        true
    }

    /// Return shortest undirected edge path `(edge_idx, reversed)` from `src` to `dst`
    /// restricted to edges with index `< max_edge_idx` (enforces well-founded acyclicity).
    fn find_path_bounded(&self, src: &KExpr, dst: &KExpr, max_edge_idx: usize) -> Option<Vec<(usize, bool)>> {
        let ks = ExprKey::of(src);
        let kd = ExprKey::of(dst);
        if ks == kd {
            return Some(Vec::new());
        }
        let mut prev: BTreeMap<ExprKey, (ExprKey, usize, bool)> = BTreeMap::new();
        let mut visited: BTreeSet<ExprKey> = BTreeSet::new();
        let mut q: VecDeque<ExprKey> = VecDeque::new();
        visited.insert(ks.clone());
        q.push_back(ks.clone());
        while let Some(cur) = q.pop_front() {
            if cur == kd {
                let mut path = Vec::new();
                let mut node = kd;
                while node != ks {
                    let (p, eidx, rev) = prev[&node].clone();
                    path.push((eidx, rev));
                    node = p;
                }
                path.reverse();
                return Some(path);
            }
            if let Some(nbrs) = self.adj.get(&cur) {
                for (nxt, eidx, rev) in nbrs {
                    if *eidx >= max_edge_idx {
                        continue;
                    }
                    if visited.len() >= MAX_EQ_NODES {
                        break;
                    }
                    if visited.insert(nxt.clone()) {
                        prev.insert(nxt.clone(), (cur.clone(), *eidx, *rev));
                        q.push_back(nxt.clone());
                    }
                }
            }
        }
        None
    }

    fn connected(&self, a: &KExpr, b: &KExpr) -> bool {
        self.find_path_bounded(a, b, self.edges.len()).is_some()
    }

    fn emit_eq(
        &self,
        tenv: &mut TacEnv<'_>,
        ctx: &[(String, KExpr)],
        facts: &[LocalFact],
        src: &KExpr,
        dst: &KExpr,
        span: Span,
        depth: usize,
    ) -> Result<(KProof, KExpr), String> {
        self.emit_eq_bounded(tenv, ctx, facts, src, dst, span, depth, self.edges.len())
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_eq_bounded(
        &self,
        tenv: &mut TacEnv<'_>,
        ctx: &[(String, KExpr)],
        facts: &[LocalFact],
        src: &KExpr,
        dst: &KExpr,
        span: Span,
        depth: usize,
        max_edge_idx: usize,
    ) -> Result<(KProof, KExpr), String> {
        if src == dst {
            let p = tenv.mk_apply("eqid", vec![src.clone()], vec![], span)?;
            return tenv.lift(ctx, p, span);
        }
        if depth > 16 {
            return Err(format!("{}:{}: equality proof recursion limit exceeded", span.line, span.col));
        }
        let path = self.find_path_bounded(src, dst, max_edge_idx).ok_or_else(|| {
            format!(
                "{}:{}: eq_chain could not connect '{}' and '{}'",
                span.line,
                span.col,
                tenv.env.fmt_kexpr(src, tenv.vars),
                tenv.env.fmt_kexpr(dst, tenv.vars)
            )
        })?;
        let mut cur_node = src.clone();
        let mut acc: Option<(KProof, KExpr)> = None;
        for (eidx, rev) in path {
            let edge = &self.edges[eidx];
            let raw = match &edge.recipe {
                EqRecipe::Local(orig) => emit_local_fact(tenv, ctx, orig, span)?,
                EqRecipe::ZeroUnique { za, zb } => {
                    let pa = emit_local_fact(tenv, ctx, &facts[*za].origin, span)?;
                    let pb = emit_local_fact(tenv, ctx, &facts[*zb].origin, span)?;
                    apply_imp_chain(
                        tenv,
                        ctx,
                        "zero_unique",
                        vec![edge.lhs.clone(), edge.rhs.clone()],
                        vec![pa, pb],
                        span,
                    )?
                }
                EqRecipe::OmegaUnique { wa, wb } => {
                    let pa = emit_local_fact(tenv, ctx, &facts[*wa].origin, span)?;
                    let pb = emit_local_fact(tenv, ctx, &facts[*wb].origin, span)?;
                    apply_imp_chain(
                        tenv,
                        ctx,
                        "omega_unique",
                        vec![edge.lhs.clone(), edge.rhs.clone()],
                        vec![pa, pb],
                        span,
                    )?
                }
                EqRecipe::SuccUnique { a1, a2, s1, s2, f1, f2, max_edge_idx: sub_bound } => {
                    let p1 = emit_local_fact(tenv, ctx, &facts[*f1].origin, span)?;
                    let mut p2 = emit_local_fact(tenv, ctx, &facts[*f2].origin, span)?;
                    if a1 != a2 {
                        let peq = self.emit_eq_bounded(tenv, ctx, facts, a2, a1, span, depth + 1, *sub_bound)?;
                        p2 = apply_imp_chain(
                            tenv,
                            ctx,
                            "eq_succ_l_imp",
                            vec![a2.clone(), a1.clone(), s2.clone()],
                            vec![peq, p2],
                            span,
                        )?;
                    }
                    apply_imp_chain(
                        tenv,
                        ctx,
                        "succ_unique",
                        vec![a1.clone(), s1.clone(), s2.clone()],
                        vec![p1, p2],
                        span,
                    )?
                }
            };
            let (step_p, next_node) = if !rev {
                (raw, edge.rhs.clone())
            } else {
                let flipped = apply_imp_chain(
                    tenv,
                    ctx,
                    "eqcom",
                    vec![edge.lhs.clone(), edge.rhs.clone()],
                    vec![raw],
                    span,
                )?;
                (flipped, edge.lhs.clone())
            };
            acc = Some(match acc {
                None => step_p,
                Some(prev_p) => match tenv.pack_ctx(ctx) {
                    Some(c) => tenv.mk_apply(
                        "eqtrd",
                        vec![c, src.clone(), cur_node.clone(), next_node.clone()],
                        vec![prev_p, step_p],
                        span,
                    )?,
                    None => tenv.mk_apply(
                        "eqtri",
                        vec![src.clone(), cur_node.clone(), next_node.clone()],
                        vec![prev_p, step_p],
                        span,
                    )?,
                },
            });
            cur_node = next_node;
        }
        let (kp, got) = acc.expect("non-empty path");
        let want = tenv.goal_ty(ctx, &tenv.mk_weq(src.clone(), dst.clone()));
        let fixed = tenv.ensure_conv(kp, &got, &want, span)?;
        Ok((fixed, want))
    }

    fn augment_arith(&mut self, tenv: &TacEnv<'_>, ctx: &[(String, KExpr)], facts: &[LocalFact]) {
        let tid_zero = tenv.env.term_by_name.get("is_zero").copied();
        let tid_omega = tenv.env.term_by_name.get("is_omega").copied();
        let tid_succ = tenv.env.term_by_name.get("wsucc").copied();

        let mut zeros: Vec<(usize, KExpr)> = Vec::new();
        let mut omegas: Vec<(usize, KExpr)> = Vec::new();
        let mut succs: Vec<(usize, KExpr, KExpr)> = Vec::new();
        for (idx, f) in facts.iter().enumerate() {
            if let KExpr::App(tid, args) = &f.formula {
                if Some(*tid) == tid_zero && args.len() == 1 {
                    zeros.push((idx, args[0].clone()));
                } else if Some(*tid) == tid_omega && args.len() == 1 {
                    omegas.push((idx, args[0].clone()));
                } else if Some(*tid) == tid_succ && args.len() == 2 {
                    succs.push((idx, args[0].clone(), args[1].clone()));
                }
            }
        }

        if thm_in_budget(tenv, "zero_unique", ctx) {
            for i in 0..zeros.len() {
                for j in (i + 1)..zeros.len() {
                    if !self.connected(&zeros[i].1, &zeros[j].1) {
                        self.add_edge(
                            zeros[i].1.clone(),
                            zeros[j].1.clone(),
                            EqRecipe::ZeroUnique { za: zeros[i].0, zb: zeros[j].0 },
                        );
                    }
                }
            }
        }
        if thm_in_budget(tenv, "omega_unique", ctx) {
            for i in 0..omegas.len() {
                for j in (i + 1)..omegas.len() {
                    if !self.connected(&omegas[i].1, &omegas[j].1) {
                        self.add_edge(
                            omegas[i].1.clone(),
                            omegas[j].1.clone(),
                            EqRecipe::OmegaUnique { wa: omegas[i].0, wb: omegas[j].0 },
                        );
                    }
                }
            }
        }
        if thm_in_budget(tenv, "succ_unique", ctx) {
            let can_lift_l = thm_in_budget(tenv, "eq_succ_l_imp", ctx);
            for _round in 0..MAX_CC_ROUNDS {
                let mut changed = false;
                for i in 0..succs.len() {
                    for j in (i + 1)..succs.len() {
                        let (f1, ref a1, ref s1) = succs[i];
                        let (f2, ref a2, ref s2) = succs[j];
                        if self.connected(s1, s2) {
                            continue;
                        }
                        if a1 == a2 || (can_lift_l && self.connected(a1, a2)) {
                            let max_edge_idx = self.edges.len();
                            if self.add_edge(
                                s1.clone(),
                                s2.clone(),
                                EqRecipe::SuccUnique {
                                    a1: a1.clone(),
                                    a2: a2.clone(),
                                    s1: s1.clone(),
                                    s2: s2.clone(),
                                    f1,
                                    f2,
                                    max_edge_idx,
                                },
                            ) {
                                changed = true;
                            }
                        }
                    }
                }
                if !changed {
                    break;
                }
            }
        }
    }
}

/// Try proving `goal.target` using the equality graph `g` (equality, membership, unary/binary
/// arithmetic predicates, and `is_nat_add` congruence).
fn solve_with_eq_graph(
    tenv: &mut TacEnv<'_>,
    ctx: &[(String, KExpr)],
    facts: &[LocalFact],
    g: &EqGraph,
    target: &KExpr,
    span: Span,
) -> Result<(KProof, KExpr), String> {
    // 1. Direct equality `a = b`
    let weq = tenv.tid_of("weq");
    if let KExpr::App(tid, args) = target {
        if *tid == weq && args.len() == 2 {
            return g.emit_eq(tenv, ctx, facts, &args[0], &args[1], span, 0);
        }
    }

    // 2. Reflexive `<->` or `->`
    let wb = tenv.tid_of("wb");
    let wi = tenv.tid_of("wi");
    if let KExpr::App(tid, args) = target {
        if *tid == wb && args.len() == 2 && args[0] == args[1] {
            let p = tenv.mk_apply("biid", vec![args[0].clone()], vec![], span)?;
            return tenv.lift(ctx, p, span);
        }
        if *tid == wi && args.len() == 2 && args[0] == args[1] {
            let p = tenv.mk_apply("id", vec![args[0].clone()], vec![], span)?;
            return tenv.lift(ctx, p, span);
        }
    }

    // 3. Exact match with a local fact
    for f in facts {
        if &f.formula == target {
            return emit_local_fact(tenv, ctx, &f.origin, span);
        }
    }

    // 4. Membership `x in s` lifted from `y in t`
    let wel = tenv.tid_of("wel");
    if let KExpr::App(tid, args) = target {
        if *tid == wel && args.len() == 2 {
            let (x, s) = (&args[0], &args[1]);
            for f in facts {
                if let KExpr::App(ftid, fargs) = &f.formula {
                    if *ftid == wel && fargs.len() == 2 {
                        let (y, t) = (&fargs[0], &fargs[1]);
                        if !g.connected(y, x) || !g.connected(t, s) {
                            continue;
                        }
                        let snap = tenv.snapshot();
                        let attempt = (|| -> Result<(KProof, KExpr), String> {
                            let mut cur = emit_local_fact(tenv, ctx, &f.origin, span)?;
                            if y != x {
                                let peq = g.emit_eq(tenv, ctx, facts, y, x, span, 0)?;
                                let iff = apply_imp_chain(
                                    tenv,
                                    ctx,
                                    "eq_wel_l",
                                    vec![y.clone(), x.clone(), t.clone()],
                                    vec![peq],
                                    span,
                                )?;
                                let yt = KExpr::App(wel, vec![y.clone(), t.clone()]);
                                let xt = KExpr::App(wel, vec![x.clone(), t.clone()]);
                                cur = mp_iff_ctx(tenv, ctx, yt, xt, cur, iff, span)?;
                            }
                            if t != s {
                                let peq = g.emit_eq(tenv, ctx, facts, t, s, span, 0)?;
                                let iff = apply_imp_chain(
                                    tenv,
                                    ctx,
                                    "eq_wel_r",
                                    vec![t.clone(), s.clone(), x.clone()],
                                    vec![peq],
                                    span,
                                )?;
                                let xt = KExpr::App(wel, vec![x.clone(), t.clone()]);
                                let xs = KExpr::App(wel, vec![x.clone(), s.clone()]);
                                cur = mp_iff_ctx(tenv, ctx, xt, xs, cur, iff, span)?;
                            }
                            let want = tenv.goal_ty(ctx, target);
                            let kp = tenv.ensure_conv(cur.0, &cur.1, &want, span)?;
                            Ok((kp, want))
                        })();
                        match attempt {
                            Ok(ok) => return Ok(ok),
                            Err(_) => tenv.restore(snap),
                        }
                    }
                }
            }
        }
    }

    // 5. Known unary predicate congruence (`P(y)` + `y = x` |- `P(x)`)
    const UNARY_CONGR: [(&str, &str); 7] = [
        ("is_zero", "eq_zero_imp"),
        ("is_nat", "eq_nat"),
        ("is_omega", "eq_omega"),
        ("is_pos_nat", "eq_pos_nat"),
        ("is_zero_or_succ", "eq_zos"),
        ("is_trans_set", "eq_trans_set"),
        ("all_elems_nat", "eq_aen"),
    ];
    if let KExpr::App(tid, args) = target {
        let tname = tenv.env.terms[*tid as usize].name.as_str();
        if args.len() == 1 {
            if let Some((_, lemma)) = UNARY_CONGR.iter().find(|&&(p, _)| p == tname) {
                if thm_in_budget(tenv, lemma, ctx) {
                    let x = &args[0];
                    for f in facts {
                        if let KExpr::App(ftid, fargs) = &f.formula {
                            if ftid == tid && fargs.len() == 1 && g.connected(&fargs[0], x) {
                                let snap = tenv.snapshot();
                                let attempt = (|| -> Result<(KProof, KExpr), String> {
                                    let peq = g.emit_eq(tenv, ctx, facts, &fargs[0], x, span, 0)?;
                                    let pf = emit_local_fact(tenv, ctx, &f.origin, span)?;
                                    apply_imp_chain(
                                        tenv,
                                        ctx,
                                        lemma,
                                        vec![fargs[0].clone(), x.clone()],
                                        vec![peq, pf],
                                        span,
                                    )
                                })();
                                match attempt {
                                    Ok(ok) => return Ok(ok),
                                    Err(_) => tenv.restore(snap),
                                }
                            }
                        }
                    }
                }
            }
        }
        // 6. `wsucc(a, s)` congruence
        if tname == "wsucc" && args.len() == 2 {
            let (a, s) = (&args[0], &args[1]);
            for f in facts {
                if let KExpr::App(ftid, fargs) = &f.formula {
                    if ftid == tid && fargs.len() == 2 && g.connected(&fargs[0], a) && g.connected(&fargs[1], s) {
                        let snap = tenv.snapshot();
                        let attempt = (|| -> Result<(KProof, KExpr), String> {
                            let mut cur = emit_local_fact(tenv, ctx, &f.origin, span)?;
                            if &fargs[0] != a {
                                let peq = g.emit_eq(tenv, ctx, facts, &fargs[0], a, span, 0)?;
                                cur = apply_imp_chain(
                                    tenv,
                                    ctx,
                                    "eq_succ_l_imp",
                                    vec![fargs[0].clone(), a.clone(), fargs[1].clone()],
                                    vec![peq, cur],
                                    span,
                                )?;
                            }
                            if &fargs[1] != s {
                                let peq = g.emit_eq(tenv, ctx, facts, &fargs[1], s, span, 0)?;
                                cur = apply_imp_chain(
                                    tenv,
                                    ctx,
                                    "eq_succ_imp",
                                    vec![a.clone(), fargs[1].clone(), s.clone()],
                                    vec![peq, cur],
                                    span,
                                )?;
                            }
                            Ok(cur)
                        })();
                        match attempt {
                            Ok(ok) => return Ok(ok),
                            Err(_) => tenv.restore(snap),
                        }
                    }
                }
            }
        }
        // 7. `is_nat_add(a, b, r)` congruence
        if tname == "is_nat_add" && args.len() == 3 && thm_in_budget(tenv, "eq_nat_add", ctx) {
            let (a, b, r) = (&args[0], &args[1], &args[2]);
            for f in facts {
                if let KExpr::App(ftid, fargs) = &f.formula {
                    if ftid == tid
                        && fargs.len() == 3
                        && g.connected(&fargs[0], a)
                        && g.connected(&fargs[1], b)
                        && g.connected(&fargs[2], r)
                    {
                        let snap = tenv.snapshot();
                        let attempt = (|| -> Result<(KProof, KExpr), String> {
                            let pf = emit_local_fact(tenv, ctx, &f.origin, span)?;
                            lift_nat_add(tenv, ctx, facts, g, &fargs[0], &fargs[1], &fargs[2], a, b, r, pf, span)
                        })();
                        match attempt {
                            Ok(ok) => return Ok(ok),
                            Err(_) => tenv.restore(snap),
                        }
                    }
                }
            }
        }
    }

    Err(format!(
        "{}:{}: eq_chain failed to prove '{}'",
        span.line,
        span.col,
        tenv.env.fmt_kexpr(target, tenv.vars)
    ))
}

#[allow(clippy::too_many_arguments)]
fn lift_nat_add(
    tenv: &mut TacEnv<'_>,
    ctx: &[(String, KExpr)],
    facts: &[LocalFact],
    g: &EqGraph,
    a1: &KExpr,
    b1: &KExpr,
    r1: &KExpr,
    a2: &KExpr,
    b2: &KExpr,
    r2: &KExpr,
    pf: (KProof, KExpr),
    span: Span,
) -> Result<(KProof, KExpr), String> {
    if a1 == a2 && b1 == b2 && r1 == r2 {
        return Ok(pf);
    }
    let pa = g.emit_eq(tenv, ctx, facts, a1, a2, span, 0)?;
    let pb = g.emit_eq(tenv, ctx, facts, b1, b2, span, 0)?;
    let pr = g.emit_eq(tenv, ctx, facts, r1, r2, span, 0)?;
    apply_imp_chain(
        tenv,
        ctx,
        "eq_nat_add",
        vec![a1.clone(), a2.clone(), b1.clone(), b2.clone(), r1.clone(), r2.clone()],
        vec![pa, pb, pr, pf],
        span,
    )
}

fn prove_pred_with_eq_or_soft(
    tenv: &mut TacEnv<'_>,
    ctx: &[(String, KExpr)],
    facts: &[LocalFact],
    g: &EqGraph,
    pred_name: &str,
    arg: &KExpr,
    span: Span,
) -> Result<(KProof, KExpr), String> {
    let tid = *tenv.env.term_by_name.get(pred_name).ok_or_else(|| {
        format!("{}:{}: unknown predicate '{}'", span.line, span.col, pred_name)
    })?;
    let goal_f = KExpr::App(tid, vec![arg.clone()]);
    let snap = tenv.snapshot();
    if let Ok(ok) = solve_with_eq_graph(tenv, ctx, facts, g, &goal_f, span) {
        return Ok(ok);
    }
    tenv.restore(snap);
    let snap = tenv.snapshot();
    match tenv.solve_soft_type(ctx, &goal_f, span) {
        Ok(kp) => {
            let want = tenv.goal_ty(ctx, &goal_f);
            Ok((kp, want))
        }
        Err(e) => {
            tenv.restore(snap);
            Err(e)
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn prove_nat_add_rec(
    tenv: &mut TacEnv<'_>,
    ctx: &[(String, KExpr)],
    facts: &[LocalFact],
    g: &EqGraph,
    a: &KExpr,
    b: &KExpr,
    r: &KExpr,
    depth: usize,
    visited: &mut BTreeSet<(ExprKey, ExprKey, ExprKey)>,
    span: Span,
) -> Result<(KProof, KExpr), String> {
    let tid_add = *tenv.env.term_by_name.get("is_nat_add").ok_or_else(|| {
        format!("{}:{}: arith: 'is_nat_add' is not in scope", span.line, span.col)
    })?;
    let target = KExpr::App(tid_add, vec![a.clone(), b.clone(), r.clone()]);
    let key = (ExprKey::of(a), ExprKey::of(b), ExprKey::of(r));
    if !visited.insert(key) {
        return Err(format!("{}:{}: arith: cycle in is_nat_add search", span.line, span.col));
    }

    // 1. Existing local fact up to equality
    let snap = tenv.snapshot();
    if let Ok(ok) = solve_with_eq_graph(tenv, ctx, facts, g, &target, span) {
        return Ok(ok);
    }
    tenv.restore(snap);

    let tid_zero = tenv.env.term_by_name.get("is_zero").copied();
    let tid_succ = tenv.env.term_by_name.get("wsucc").copied();

    // 2. Right-zero: `a + 0 = a`
    if let Some(tz) = tid_zero {
        if thm_in_budget(tenv, "nat_add_zero", ctx) && g.connected(a, r) {
            for f in facts {
                if let KExpr::App(ft, fa) = &f.formula {
                    if *ft == tz && fa.len() == 1 && g.connected(&fa[0], b) {
                        let z = &fa[0];
                        let snap = tenv.snapshot();
                        let attempt = (|| -> Result<(KProof, KExpr), String> {
                            let hnat = prove_pred_with_eq_or_soft(tenv, ctx, facts, g, "is_nat", a, span)?;
                            let hz = emit_local_fact(tenv, ctx, &f.origin, span)?;
                            let base = apply_imp_chain(
                                tenv,
                                ctx,
                                "nat_add_zero",
                                vec![a.clone(), z.clone()],
                                vec![hnat, hz],
                                span,
                            )?;
                            lift_nat_add(tenv, ctx, facts, g, a, z, a, a, b, r, base, span)
                        })();
                        match attempt {
                            Ok(ok) => return Ok(ok),
                            Err(_) => tenv.restore(snap),
                        }
                    }
                }
            }
        }
    }

    // 3. Left-zero: `0 + b = b` (only when `ctx` is empty since `nat_zero_add` is hyp-form)
    if let Some(tz) = tid_zero {
        if ctx.is_empty() && thm_in_budget(tenv, "nat_zero_add", ctx) && g.connected(b, r) {
            for f in facts {
                if let KExpr::App(ft, fa) = &f.formula {
                    if *ft == tz && fa.len() == 1 && g.connected(&fa[0], a) {
                        let z = &fa[0];
                        let snap = tenv.snapshot();
                        let attempt = (|| -> Result<(KProof, KExpr), String> {
                            let hz = emit_local_fact(tenv, ctx, &f.origin, span)?;
                            let hnat = prove_pred_with_eq_or_soft(tenv, ctx, facts, g, "is_nat", b, span)?;
                            let base = tenv.mk_apply(
                                "nat_zero_add",
                                vec![z.clone(), b.clone()],
                                vec![hz, hnat],
                                span,
                            )?;
                            lift_nat_add(tenv, ctx, facts, g, z, b, b, a, b, r, base, span)
                        })();
                        match attempt {
                            Ok(ok) => return Ok(ok),
                            Err(_) => tenv.restore(snap),
                        }
                    }
                }
            }
        }
    }

    // 4. Successor step: `a + b0 = r0`, `wsucc(b0, b1)`, `wsucc(r0, r1)` |- `a + b1 = r1`
    if depth > 0 {
        if let Some(ts) = tid_succ {
            if thm_in_budget(tenv, "nat_add_succ_eq", ctx) {
                for fb in facts {
                    let (b0, b1) = match &fb.formula {
                        KExpr::App(ft, fa) if *ft == ts && fa.len() == 2 && g.connected(&fa[1], b) => {
                            (&fa[0], &fa[1])
                        }
                        _ => continue,
                    };
                    for fr in facts {
                        let (r0, r1) = match &fr.formula {
                            KExpr::App(ft, fa) if *ft == ts && fa.len() == 2 && g.connected(&fa[1], r) => {
                                (&fa[0], &fa[1])
                            }
                            _ => continue,
                        };
                        let snap = tenv.snapshot();
                        let mut sub_vis = visited.clone();
                        let attempt = (|| -> Result<(KProof, KExpr), String> {
                            let ih = prove_nat_add_rec(tenv, ctx, facts, g, a, b0, r0, depth - 1, &mut sub_vis, span)?;
                            let pb = emit_local_fact(tenv, ctx, &fb.origin, span)?;
                            let pr = emit_local_fact(tenv, ctx, &fr.origin, span)?;
                            let step = apply_imp_chain(
                                tenv,
                                ctx,
                                "nat_add_succ_eq",
                                vec![a.clone(), b0.clone(), b1.clone(), r0.clone(), r1.clone()],
                                vec![ih, pb, pr],
                                span,
                            )?;
                            lift_nat_add(tenv, ctx, facts, g, a, b1, r1, a, b, r, step, span)
                        })();
                        match attempt {
                            Ok(ok) => return Ok(ok),
                            Err(_) => tenv.restore(snap),
                        }
                    }
                }
            }
        }
    }

    Err(format!(
        "{}:{}: arith could not prove '{}'",
        span.line,
        span.col,
        tenv.env.fmt_kexpr(&target, tenv.vars)
    ))
}

/// Proof-producing equality-chain and congruence tactic (`eq_chain` / `congr`).
pub(crate) fn run_eq_chain(
    tenv: &mut TacEnv<'_>,
    goal: Goal,
    span: Span,
) -> Result<(Vec<Goal>, Validator), String> {
    let facts = collect_ordered_facts(tenv, &goal.ctx);
    let weq = tenv.tid_of("weq");
    let g = EqGraph::from_local_facts(weq, &facts);
    let snap = tenv.snapshot();
    match solve_with_eq_graph(tenv, &goal.ctx, &facts, &g, &goal.target, span) {
        Ok((kp, _)) => Ok((vec![], Box::new(move |_, _| Ok(kp)))),
        Err(e) => {
            tenv.restore(snap);
            Err(e)
        }
    }
}

/// Proof-producing natural-number uniqueness & relational addition tactic (`arith` / `omega_arith`).
pub(crate) fn run_arith(
    tenv: &mut TacEnv<'_>,
    goal: Goal,
    span: Span,
) -> Result<(Vec<Goal>, Validator), String> {
    // 1. Prefer pure-local `eq_chain` first (weakest axiom footprint: avoids pulling in `ax_ext`!)
    let snap = tenv.snapshot();
    if let Ok(res) = run_eq_chain(tenv, goal.clone(), span) {
        return Ok(res);
    }
    tenv.restore(snap);

    // 2. Build lazy congruence-closed graph with `zero_unique` / `omega_unique` / `succ_unique`
    let facts = collect_ordered_facts(tenv, &goal.ctx);
    let weq = tenv.tid_of("weq");
    let mut g = EqGraph::from_local_facts(weq, &facts);
    g.augment_arith(tenv, &goal.ctx, &facts);

    let snap = tenv.snapshot();
    if let Ok((kp, _)) = solve_with_eq_graph(tenv, &goal.ctx, &facts, &g, &goal.target, span) {
        return Ok((vec![], Box::new(move |_, _| Ok(kp))));
    }
    tenv.restore(snap);

    // 3. Relational `is_nat_add(a, b, r)` induction/evaluation unfolding
    if let KExpr::App(tid, ref args) = goal.target {
        if tenv.env.terms[tid as usize].name == "is_nat_add" && args.len() == 3 {
            let snap = tenv.snapshot();
            let mut visited = BTreeSet::new();
            if let Ok((kp, _)) = prove_nat_add_rec(
                tenv,
                &goal.ctx,
                &facts,
                &g,
                &args[0],
                &args[1],
                &args[2],
                MAX_ARITH_ADD_DEPTH,
                &mut visited,
                span,
            ) {
                return Ok((vec![], Box::new(move |_, _| Ok(kp))));
            }
            tenv.restore(snap);
        }
    }

    // 4. Soft-type fallback (strictly budget-filtered)
    let snap = tenv.snapshot();
    if let Ok(kp) = tenv.solve_soft_type(&goal.ctx, &goal.target, span) {
        return Ok((vec![], Box::new(move |_, _| Ok(kp))));
    }
    tenv.restore(snap);

    Err(format!(
        "{}:{}: arith could not prove '{}' within budget {}",
        span.line,
        span.col,
        tenv.env.fmt_kexpr(&goal.target, tenv.vars),
        tenv.budget
    ))
}

struct TautoState {
    nodes: usize,
    fresh_id: usize,
}

impl TautoState {
    fn fresh_name(&mut self, prefix: &str) -> String {
        let id = self.fresh_id;
        self.fresh_id += 1;
        format!("_tauto_{}_{}", prefix, id)
    }
}

fn solve_tauto_rec(
    tenv: &mut TacEnv<'_>,
    goal: Goal,
    depth: usize,
    destructed: &BTreeSet<ExprKey>,
    tried_by_contra: bool,
    st: &mut TautoState,
    span: Span,
) -> Option<KProof> {
    if st.nodes >= MAX_TAUTO_NODES {
        return None;
    }
    st.nodes += 1;

    // 1. Immediate closing tactics
    for probe in [
        Tactic::Refl { span },
        Tactic::Assumption { span },
        Tactic::Contradiction { span },
        Tactic::EqChain { span },
        Tactic::SoftType { span },
    ] {
        let snap = tenv.snapshot();
        if let Ok((subs, val)) = apply_tactic(tenv, goal.clone(), &probe) {
            if subs.is_empty() {
                if let Ok(kp) = val(tenv, vec![]) {
                    return Some(kp);
                }
            }
        }
        tenv.restore(snap);
    }

    if depth == 0 {
        return None;
    }

    let wi = tenv.tid_of("wi");
    let wa = tenv.tid_of("wa");
    let wo = tenv.tid_of("wo");
    let wb = tenv.tid_of("wb");
    let wn = tenv.tid_of("wn");

    // 2. Right implication `A -> B`
    if let KExpr::App(tid, ref args) = goal.target {
        if tid == wi && args.len() == 2 {
            let nm = st.fresh_name("h");
            let snap = tenv.snapshot();
            if let Ok((subs, val)) = apply_tactic(tenv, goal.clone(), &Tactic::Intro { names: vec![nm], span }) {
                if subs.len() == 1 {
                    if let Some(p) = solve_tauto_rec(tenv, subs[0].clone(), depth - 1, destructed, tried_by_contra, st, span) {
                        if let Ok(kp) = val(tenv, vec![p]) {
                            return Some(kp);
                        }
                    }
                }
            }
            tenv.restore(snap);
        }
        // 3. Right conjunction / biconditional `A /\ B`, `A <-> B`
        if (tid == wa || tid == wb) && args.len() == 2 {
            let snap = tenv.snapshot();
            if let Ok((subs, val)) = apply_tactic(tenv, goal.clone(), &Tactic::Split { span }) {
                if subs.len() == 2 {
                    if let Some(p1) = solve_tauto_rec(tenv, subs[0].clone(), depth - 1, destructed, tried_by_contra, st, span) {
                        if let Some(p2) = solve_tauto_rec(tenv, subs[1].clone(), depth - 1, destructed, tried_by_contra, st, span) {
                            if let Ok(kp) = val(tenv, vec![p1, p2]) {
                                return Some(kp);
                            }
                        }
                    }
                }
            }
            tenv.restore(snap);
        }
    }

    // 4. Left conjunction / biconditional elimination (`A /\ B`, `A <-> B`), respecting shadowing
    let mut seen_names: BTreeSet<String> = BTreeSet::new();
    let mut hyp_cands: Vec<(String, KExpr)> = Vec::new();
    for (hn, hf) in goal.ctx.iter().rev() {
        if seen_names.insert(hn.clone()) {
            hyp_cands.push((hn.clone(), hf.clone()));
        }
    }
    for (nm, (_, f)) in tenv.top_proof_env {
        if seen_names.insert(nm.clone()) {
            hyp_cands.push((nm.clone(), f.clone()));
        }
    }
    for (hn, hf) in &hyp_cands {
        if let KExpr::App(tid, args) = hf {
            if (*tid == wa || *tid == wb) && args.len() == 2 {
                let fk = ExprKey::of(hf);
                if destructed.contains(&fk) {
                    continue;
                }
                let n1 = st.fresh_name("l");
                let n2 = st.fresh_name("r");
                let snap = tenv.snapshot();
                if let Ok((subs, val)) = apply_tactic(
                    tenv,
                    goal.clone(),
                    &Tactic::Cases { hyp: hn.clone(), with_names: vec![n1, n2], span },
                ) {
                    if subs.len() == 1 {
                        let mut nd = destructed.clone();
                        nd.insert(fk);
                        if let Some(p) = solve_tauto_rec(tenv, subs[0].clone(), depth - 1, &nd, tried_by_contra, st, span) {
                            if let Ok(kp) = val(tenv, vec![p]) {
                                return Some(kp);
                            }
                        }
                    }
                }
                tenv.restore(snap);
            }
        }
    }

    // 5. Left disjunction elimination (`A \/ B`)
    for (hn, hf) in &hyp_cands {
        if let KExpr::App(tid, args) = hf {
            if *tid == wo && args.len() == 2 {
                let fk = ExprKey::of(hf);
                if destructed.contains(&fk) {
                    continue;
                }
                let n1 = st.fresh_name("dl");
                let n2 = st.fresh_name("dr");
                let snap = tenv.snapshot();
                if let Ok((subs, val)) = apply_tactic(
                    tenv,
                    goal.clone(),
                    &Tactic::Cases { hyp: hn.clone(), with_names: vec![n1, n2], span },
                ) {
                    if subs.len() == 2 {
                        let mut nd = destructed.clone();
                        nd.insert(fk);
                        if let Some(p1) = solve_tauto_rec(tenv, subs[0].clone(), depth - 1, &nd, tried_by_contra, st, span) {
                            if let Some(p2) = solve_tauto_rec(tenv, subs[1].clone(), depth - 1, &nd, tried_by_contra, st, span) {
                                if let Ok(kp) = val(tenv, vec![p1, p2]) {
                                    return Some(kp);
                                }
                            }
                        }
                    }
                }
                tenv.restore(snap);
            }
        }
    }

    // 6. Right disjunction (`A \/ B`): try `left`, then `right`
    if let KExpr::App(tid, ref args) = goal.target {
        if tid == wo && args.len() == 2 {
            for probe in [Tactic::Left { span }, Tactic::Right { span }] {
                let snap = tenv.snapshot();
                if let Ok((subs, val)) = apply_tactic(tenv, goal.clone(), &probe) {
                    if subs.len() == 1 {
                        if let Some(p) = solve_tauto_rec(tenv, subs[0].clone(), depth - 1, destructed, tried_by_contra, st, span) {
                            if let Ok(kp) = val(tenv, vec![p]) {
                                return Some(kp);
                            }
                        }
                    }
                }
                tenv.restore(snap);
            }
        }
        // 7. Right negation `~A` (only if `~A` not already introduced)
        if tid == wn && args.len() == 1 {
            let inner = &args[0];
            let already = hyp_cands.iter().any(|(_, f)| f == inner);
            if !already {
                let nm = st.fresh_name("hn");
                let snap = tenv.snapshot();
                if let Ok((subs, val)) = apply_tactic(tenv, goal.clone(), &Tactic::Intro { names: vec![nm], span }) {
                    if subs.len() == 1 {
                        if let Some(p) = solve_tauto_rec(tenv, subs[0].clone(), depth - 1, destructed, tried_by_contra, st, span) {
                            if let Ok(kp) = val(tenv, vec![p]) {
                                return Some(kp);
                            }
                        }
                    }
                }
                tenv.restore(snap);
            }
        }
    }

    // 8. One-shot classical `by_contra` (automatically rejected if `ax_3` excluded from budget!)
    if !tried_by_contra && !matches!(&goal.target, KExpr::App(tid, _) if *tid == wn) {
        let nm = st.fresh_name("hc");
        let snap = tenv.snapshot();
        if let Ok((subs, val)) = apply_tactic(tenv, goal.clone(), &Tactic::ByContra { name: nm, span }) {
            if subs.len() == 1 {
                if let Some(p) = solve_tauto_rec(tenv, subs[0].clone(), depth - 1, destructed, true, st, span) {
                    if let Ok(kp) = val(tenv, vec![p]) {
                        return Some(kp);
                    }
                }
            }
        }
        tenv.restore(snap);
    }

    None
}

/// Bounded depth-6 proof-producing propositional + equality solver (`tauto`).
pub(crate) fn run_tauto(
    tenv: &mut TacEnv<'_>,
    goal: Goal,
    span: Span,
) -> Result<(Vec<Goal>, Validator), String> {
    let mut st = TautoState { nodes: 0, fresh_id: 0 };
    let destructed = BTreeSet::new();
    let saved_rec = tenv.recorder.take();
    let snap = tenv.snapshot();
    let res = solve_tauto_rec(tenv, goal.clone(), MAX_TAUTO_DEPTH, &destructed, false, &mut st, span);
    if res.is_none() {
        tenv.restore(snap);
    }
    tenv.recorder = saved_rec;
    match res {
        Some(kp) => Ok((vec![], Box::new(move |_, _| Ok(kp)))),
        None => Err(format!(
            "{}:{}: tauto could not prove '{}' within depth {} and budget {}",
            span.line,
            span.col,
            tenv.env.fmt_kexpr(&goal.target, tenv.vars),
            MAX_TAUTO_DEPTH,
            tenv.budget
        )),
    }
}
