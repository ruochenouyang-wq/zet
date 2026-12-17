//! Zet — Strength-Budgeted First-Order Set-Theoretic Proof Language Compiler.
//!
//! Zero external crate dependencies (`std`-only Rust). Emits deterministic `.mm0` + `.mmb`
//! + `.budget.json` certificates verified by the mandatory Dual-Oracle pipeline:
//!   - Oracle 1: official upstream `tools/mm0-c` (logical soundness)
//!   - Oracle 2: independent `tools/audit_mmb_axioms.py` (frozen prefix + binary budget soundness)

pub mod ast;
pub mod budget;
pub mod cache;
pub mod env;
pub mod json;
pub mod lexer;
pub mod lsp;
pub mod mm0_emit;
pub mod mmb_emit;
pub mod oracle;
pub mod parser;
pub mod soft_type;
pub mod tactic;
pub mod tactic_auto;

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Component, Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use crate::ast::{Item, Span};
use crate::budget::BudgetMask;
use crate::env::{eval_budget, Env};
use crate::lexer::{Token, TokenKind};
use crate::oracle::{run_dual_oracles, DualOracleResult};
use crate::tactic_auto::{GoalRecorder, GoalSnapshot};

static TMP_COUNTER: AtomicU64 = AtomicU64::new(0);

/// Located read-only frozen specification and Dual-Oracle executables.
#[derive(Clone, Debug)]
pub struct ZetToolchain {
    pub root: PathBuf,
    pub spec_mm0: PathBuf,
    pub spec_sha256: PathBuf,
    pub mm0_c: PathBuf,
    pub auditor: PathBuf,
}

impl ZetToolchain {
    fn from_candidate_root(root: &Path) -> Option<Self> {
        let spec_mm0 = root.join("spec").join("zet_zfc.mm0");
        let spec_sha256 = root.join("spec").join("zet_zfc.sha256");
        let mm0_c = root.join("tools").join("mm0-c");
        let auditor = root.join("tools").join("audit_mmb_axioms.py");
        if spec_mm0.is_file() && spec_sha256.is_file() && mm0_c.is_file() && auditor.is_file() {
            Some(Self {
                root: root.to_path_buf(),
                spec_mm0,
                spec_sha256,
                mm0_c,
                auditor,
            })
        } else {
            None
        }
    }

    /// Discover the Zet toolchain root deterministically from explicit `--root`,
    /// `ZET_HOME`, current working directory ancestors, executable ancestors, or compile dir.
    pub fn discover(explicit_root: Option<&Path>) -> Result<Self, String> {
        if let Some(r) = explicit_root {
            return Self::from_candidate_root(r).ok_or_else(|| {
                format!(
                    "invalid --root '{}': expected spec/zet_zfc.mm0, spec/zet_zfc.sha256, tools/mm0-c, and tools/audit_mmb_axioms.py",
                    r.display()
                )
            });
        }
        if let Ok(home) = std::env::var("ZET_HOME") {
            let p = PathBuf::from(home);
            if let Some(tc) = Self::from_candidate_root(&p) {
                return Ok(tc);
            }
        }
        if let Ok(cwd) = std::env::current_dir() {
            let mut cur = Some(cwd.as_path());
            for _ in 0..6 {
                if let Some(d) = cur {
                    if let Some(tc) = Self::from_candidate_root(d) {
                        return Ok(tc);
                    }
                    cur = d.parent();
                }
            }
        }
        if let Ok(exe) = std::env::current_exe() {
            let mut cur = exe.parent();
            for _ in 0..6 {
                if let Some(d) = cur {
                    if let Some(tc) = Self::from_candidate_root(d) {
                        return Ok(tc);
                    }
                    cur = d.parent();
                }
            }
        }
        if let Some(manifest_dir) = option_env!("CARGO_MANIFEST_DIR") {
            if let Some(tc) = Self::from_candidate_root(Path::new(manifest_dir)) {
                return Ok(tc);
            }
        }
        Err(
            "could not locate Zet toolchain root (spec/zet_zfc.mm0, tools/mm0-c, tools/audit_mmb_axioms.py); pass --root <dir> or set ZET_HOME".into(),
        )
    }
}

/// Normalize a path using `fs::canonicalize` when on disk. For non-existent paths (such as
/// unsaved in-memory LSP overlay files), lexically clean `.`/`..`, canonicalize the longest
/// existing ancestor (so symlinked parents like macOS `/tmp` -> `/private/tmp` match disk
/// paths), and re-append the non-existent suffix.
pub fn normalize_path(path: &Path) -> PathBuf {
    if let Ok(c) = fs::canonicalize(path) {
        return c;
    }
    let abs = if path.is_absolute() {
        path.to_path_buf()
    } else if let Ok(cwd) = std::env::current_dir() {
        cwd.join(path)
    } else {
        path.to_path_buf()
    };
    let mut cleaned = PathBuf::new();
    for comp in abs.components() {
        match comp {
            Component::CurDir => {}
            Component::ParentDir => {
                cleaned.pop();
            }
            other => cleaned.push(other.as_os_str()),
        }
    }
    let mut tail = Vec::new();
    let mut cur = cleaned.as_path();
    loop {
        if let Ok(mut canon) = fs::canonicalize(cur) {
            for part in tail.into_iter().rev() {
                canon.push(part);
            }
            return canon;
        }
        match (cur.file_name(), cur.parent()) {
            (Some(name), Some(parent)) => {
                tail.push(name.to_os_string());
                cur = parent;
            }
            _ => return cleaned,
        }
    }
}

/// Compile a `.zet` file (and all transitive `import`s) into a checked `Env`.
pub fn compile_file(entry_path: &Path) -> Result<Env, String> {
    let empty = BTreeMap::new();
    compile_file_with_overlays(entry_path, &empty)
}

/// Compile a `.zet` file with optional unsaved in-memory file overlays (keyed by normalized path).
pub fn compile_file_with_overlays(
    entry_path: &Path,
    overlays: &BTreeMap<PathBuf, String>,
) -> Result<Env, String> {
    let mut env = Env::with_frozen_base();
    let mut loaded: BTreeSet<PathBuf> = BTreeSet::new();
    let mut loading_stack: Vec<PathBuf> = Vec::new();
    load_module(entry_path, overlays, &mut env, &mut loaded, &mut loading_stack)?;
    Ok(env)
}

/// Compile a single `.zet` source string directly (no file-system `import`s).
pub fn compile_source(src: &str) -> Result<Env, String> {
    if src.as_bytes().contains(&0) {
        return Err("source contains NUL byte (0x00)".into());
    }
    let prog = parser::parse_source(src)?;
    let mut env = Env::with_frozen_base();
    let default_budget = BudgetMask::from_profile("ZFC").expect("ZFC profile");
    let empty = BTreeMap::new();
    let mut dummy_loaded = BTreeSet::new();
    let mut dummy_stack = Vec::new();
    process_items(
        &prog.items,
        None,
        &empty,
        default_budget,
        false,
        &mut env,
        &mut dummy_loaded,
        &mut dummy_stack,
    )?;
    Ok(env)
}

fn load_module(
    path: &Path,
    overlays: &BTreeMap<PathBuf, String>,
    env: &mut Env,
    loaded: &mut BTreeSet<PathBuf>,
    loading_stack: &mut Vec<PathBuf>,
) -> Result<(), String> {
    let norm = normalize_path(path);
    let canon = if overlays.contains_key(&norm) {
        norm
    } else {
        fs::canonicalize(path)
            .map_err(|e| format!("failed to resolve '{}': {}", path.display(), e))?
    };
    if loaded.contains(&canon) {
        return Ok(());
    }
    if loading_stack.contains(&canon) {
        let chain: Vec<String> = loading_stack
            .iter()
            .chain(std::iter::once(&canon))
            .map(|p| p.display().to_string())
            .collect();
        return Err(format!("cyclic import detected: {}", chain.join(" -> ")));
    }
    let src = if let Some(s) = overlays.get(&canon) {
        if s.as_bytes().contains(&0) {
            return Err(format!("'{}': source file contains NUL byte (0x00)", canon.display()));
        }
        s.clone()
    } else {
        let bytes = fs::read(&canon)
            .map_err(|e| format!("failed to read '{}': {}", canon.display(), e))?;
        if bytes.contains(&0) {
            return Err(format!("'{}': source file contains NUL byte (0x00)", canon.display()));
        }
        String::from_utf8(bytes)
            .map_err(|e| format!("'{}': invalid UTF-8: {}", canon.display(), e))?
    };
    let prog = parser::parse_source(&src)
        .map_err(|e| format!("{}: {}", canon.display(), e))?;

    loading_stack.push(canon.clone());
    let default_budget = BudgetMask::from_profile("ZFC").expect("ZFC profile");
    let res = process_items(
        &prog.items,
        canon.parent(),
        overlays,
        default_budget,
        false,
        env,
        loaded,
        loading_stack,
    )
    .map_err(|e| format!("{}: {}", canon.display(), e));
    loading_stack.pop();
    res?;
    loaded.insert(canon);
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn process_items(
    items: &[Item],
    base_dir: Option<&Path>,
    overlays: &BTreeMap<PathBuf, String>,
    active_budget: BudgetMask,
    in_budget_block: bool,
    env: &mut Env,
    loaded: &mut BTreeSet<PathBuf>,
    loading_stack: &mut Vec<PathBuf>,
) -> Result<(), String> {
    for item in items {
        match item {
            Item::Import { path, span } => {
                if in_budget_block {
                    return Err(format!(
                        "{}:{}: 'import' is only allowed at top level, not inside a budget block",
                        span.line, span.col
                    ));
                }
                let dir = base_dir.ok_or_else(|| {
                    format!("{}:{}: 'import' is not supported for in-memory sources", span.line, span.col)
                })?;
                let target = dir.join(path);
                load_module(&target, overlays, env, loaded, loading_stack)?;
            }
            Item::BudgetBlock { budget, items: inner_items, span } => {
                let inner_budget = eval_budget(budget)
                    .map_err(|e| format!("{}:{}: {}", span.line, span.col, e))?;
                // Anti-smuggling invariant: nested budget blocks may ONLY tighten monotonically!
                if in_budget_block && !inner_budget.is_subset_of(active_budget) {
                    let widened = inner_budget.diff(active_budget).axiom_names();
                    return Err(format!(
                        "{}:{}: nested budget block cannot widen enclosing budget {} (attempted to add {:?}; use a top-level sibling budget block instead)",
                        span.line, span.col, active_budget, widened
                    ));
                }
                process_items(
                    inner_items,
                    base_dir,
                    overlays,
                    inner_budget,
                    true,
                    env,
                    loaded,
                    loading_stack,
                )?;
            }
            Item::Def { name, params, ret_sort, body, span } => {
                env.add_def(name.clone(), params, *ret_sort, body, *span)?;
            }
            Item::Theorem { name, params, hyps, concl, proof, is_simp, span } => {
                env.add_theorem(
                    name.clone(),
                    params,
                    hyps,
                    concl,
                    proof,
                    active_budget,
                    *is_simp,
                    *span,
                )?;
            }
            Item::DefUnique { name, params, body, witness_proof, span } => {
                env.add_def_unique(name.clone(), params, body, witness_proof, active_budget, *span)?;
            }
            Item::SoftTypeDecl { name, alias_of, span } => {
                env.add_soft_type(name.clone(), alias_of.clone(), *span)?;
            }
            Item::Cluster { kind, label, sub_pred, sup_pred, thm_name, span } => {
                env.add_cluster(
                    *kind,
                    label.clone(),
                    sub_pred.as_deref(),
                    sup_pred.as_deref(),
                    thm_name,
                    active_budget,
                    *span,
                )?;
            }
            Item::SimpAdd { thm_name, span } => {
                env.add_simp(thm_name, active_budget, *span)?;
            }
            Item::InductionRule { thm_name, span } => {
                env.set_induction_rule(thm_name, active_budget, *span)?;
            }
            Item::AssertBudget { thm_name, budget, span } => {
                let allowed = eval_budget(budget)
                    .map_err(|e| format!("{}:{}: {}", span.line, span.col, e))?;
                env.check_assert_budget(thm_name, allowed, *span)?;
            }
        }
    }
    Ok(())
}

/// Severity matching LSP 3.17 (`1` = Error, `2` = Warning).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DiagSeverity {
    Error = 1,
    Warning = 2,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AnalysisDiagnostic {
    /// 1-based line and column
    pub line: usize,
    pub col: usize,
    pub severity: DiagSeverity,
    pub code: String,
    pub message: String,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SymbolKind {
    Budget,
    Def,
    Theorem,
    SoftType,
    Cluster,
}

#[derive(Clone, Debug)]
pub struct SymbolInfo {
    pub name: String,
    pub kind: SymbolKind,
    pub line: usize,
    pub col: usize,
    pub end_line: usize,
    pub declared_budget: Option<BudgetMask>,
    pub local_binders: Vec<(String, String)>,
}

/// Fault-tolerant analysis output for LSP (diagnostics, symbols, live goal snapshots, partial `Env`).
pub struct AnalysisResult {
    pub env: Env,
    pub diagnostics: Vec<AnalysisDiagnostic>,
    pub symbols: Vec<SymbolInfo>,
    pub goal_snapshots: Vec<GoalSnapshot>,
}

fn parse_line_col_prefix(msg: &str, fallback: Span) -> (usize, usize, String) {
    let mut parts = msg.splitn(3, ':');
    if let (Some(ls), Some(cs), Some(rest)) = (parts.next(), parts.next(), parts.next()) {
        if let (Ok(l), Ok(c)) = (ls.trim().parse::<usize>(), cs.trim().parse::<usize>()) {
            if l > 0 && c > 0 {
                return (l, c, rest.trim().to_string());
            }
        }
    }
    (fallback.line.max(1), fallback.col.max(1), msg.trim().to_string())
}

fn classify_error_code(msg: &str) -> &'static str {
    if msg.contains("budget violation")
        || msg.contains("exceeds active budget")
        || msg.contains("assert_budget FAILED")
        || msg.contains("cannot widen enclosing budget")
        || msg.contains("over-budget")
    {
        "budget-violation"
    } else if msg.contains("unsolved goal") {
        "unsolved-goal"
    } else if msg.contains("does not match") || msg.contains("proof mismatch") {
        "proof-mismatch"
    } else {
        "error"
    }
}

fn find_item_end_line(tokens: &[Token], start: Span, is_block: bool, total_lines: usize) -> usize {
    let mut i = 0;
    while i < tokens.len() && (tokens[i].span.line, tokens[i].span.col) < (start.line, start.col) {
        i += 1;
    }
    let mut brace_depth = 0usize;
    let mut saw_brace = false;
    while i < tokens.len() {
        let tok = &tokens[i];
        match tok.kind {
            TokenKind::LBrace => {
                brace_depth += 1;
                saw_brace = true;
            }
            TokenKind::RBrace => {
                brace_depth = brace_depth.saturating_sub(1);
                if is_block && saw_brace && brace_depth == 0 {
                    return tok.span.line.max(start.line);
                }
            }
            TokenKind::Semi if !is_block && brace_depth == 0 => {
                return tok.span.line.max(start.line);
            }
            TokenKind::Eof => break,
            _ => {}
        }
        i += 1;
    }
    total_lines.max(start.line)
}

/// Analyze an entry `.zet` document (with per-item error recovery and live `GoalRecorder` hooks)
/// for LSP diagnostics, hover, document symbols, `zet/goalState`, and `zet/budgetMeter`.
pub fn analyze_file(
    entry_path: &Path,
    src: &str,
    overlays: &BTreeMap<PathBuf, String>,
) -> AnalysisResult {
    let mut env = Env::with_frozen_base();
    let mut diagnostics = Vec::new();
    let mut symbols = Vec::new();
    let mut recorder = GoalRecorder::default();

    if src.as_bytes().contains(&0) {
        diagnostics.push(AnalysisDiagnostic {
            line: 1,
            col: 1,
            severity: DiagSeverity::Error,
            code: "syntax-error".into(),
            message: "source file contains NUL byte (0x00)".into(),
        });
        return AnalysisResult { env, diagnostics, symbols, goal_snapshots: recorder.snapshots };
    }

    let tokens = match lexer::lex(src) {
        Ok(t) => t,
        Err(e) => {
            let (l, c, m) = parse_line_col_prefix(&e, Span { line: 1, col: 1 });
            diagnostics.push(AnalysisDiagnostic {
                line: l,
                col: c,
                severity: DiagSeverity::Error,
                code: "syntax-error".into(),
                message: m,
            });
            return AnalysisResult { env, diagnostics, symbols, goal_snapshots: recorder.snapshots };
        }
    };

    let prog = match parser::parse_source(src) {
        Ok(p) => p,
        Err(e) => {
            let (l, c, m) = parse_line_col_prefix(&e, Span { line: 1, col: 1 });
            diagnostics.push(AnalysisDiagnostic {
                line: l,
                col: c,
                severity: DiagSeverity::Error,
                code: "syntax-error".into(),
                message: m,
            });
            return AnalysisResult { env, diagnostics, symbols, goal_snapshots: recorder.snapshots };
        }
    };

    let canon = normalize_path(entry_path);
    let total_lines = src.lines().count().max(1);
    let mut loaded: BTreeSet<PathBuf> = BTreeSet::new();
    let mut loading_stack: Vec<PathBuf> = vec![canon.clone()];
    let default_budget = BudgetMask::from_profile("ZFC").expect("ZFC profile");

    analyze_items(
        &prog.items,
        &tokens,
        total_lines,
        canon.parent(),
        overlays,
        default_budget,
        false,
        &mut env,
        &mut loaded,
        &mut loading_stack,
        &mut diagnostics,
        &mut symbols,
        &mut recorder,
    );

    // Emit yellow warnings (severity 2) for over-provisioned theorem budgets (strictly weaker
    // minimal named tier than the theorem's final declared budget after `assert_budget`).
    for sym in &symbols {
        if sym.kind != SymbolKind::Theorem {
            continue;
        }
        if let Some(&tid) = env.thm_by_name.get(&sym.name) {
            let th = &env.thms[tid as usize];
            if !th.is_base
                && !th.is_axiom
                && th.actual_axioms.strength_rank().0 < th.declared_budget.strength_rank().0
            {
                let act_tier = th.actual_axioms.minimal_tier_name();
                let decl_tier = th.declared_budget.minimal_tier_name();
                let act_desc = {
                    let s = th.actual_axioms.set_axiom_names();
                    if s.is_empty() {
                        "FOL only".to_string()
                    } else {
                        format!("{} ({})", act_tier, s.join(", "))
                    }
                };
                diagnostics.push(AnalysisDiagnostic {
                    line: sym.line,
                    col: sym.col,
                    severity: DiagSeverity::Warning,
                    code: "over-provisioned-budget".into(),
                    message: format!(
                        "over-provisioned budget in theorem '{}': declared {} (tier {}), but proof only needs {}",
                        sym.name, th.declared_budget, decl_tier, act_desc
                    ),
                });
            }
        }
    }

    AnalysisResult { env, diagnostics, symbols, goal_snapshots: recorder.snapshots }
}

fn push_err_diag(diagnostics: &mut Vec<AnalysisDiagnostic>, err: &str, fallback: Span) {
    let (l, c, m) = parse_line_col_prefix(err, fallback);
    let code = classify_error_code(&m).to_string();
    diagnostics.push(AnalysisDiagnostic {
        line: l,
        col: c,
        severity: DiagSeverity::Error,
        code,
        message: m,
    });
}

fn collect_local_binders(
    env: &Env,
    params: &[ast::Param],
    hyps: &[ast::HypDecl],
) -> Vec<(String, String)> {
    let mut out = Vec::new();
    for p in params {
        let kind_desc = match &p.kind {
            ast::BinderKind::Bound => format!("bound {{{}: {}}}", p.name, p.sort.as_mm0()),
            ast::BinderKind::Dummy => format!("dummy {{.{}: {}}}", p.name, p.sort.as_mm0()),
            ast::BinderKind::Regular { deps } if deps.is_empty() => {
                format!("parameter ({}: {})", p.name, p.sort.as_mm0())
            }
            ast::BinderKind::Regular { deps } => {
                format!("parameter ({}: {} {})", p.name, p.sort.as_mm0(), deps.join(" "))
            }
        };
        out.push((p.name.clone(), kind_desc));
    }
    for h in hyps {
        match &h.formula {
            ast::Expr::Var(nm, _) if env.registry.soft_types.contains_key(nm) => {
                let tid = env.registry.soft_types[nm];
                let pred = &env.terms[tid as usize].name;
                out.push((
                    h.name.clone(),
                    format!("soft-type binder ({}: {}) — predicate `{}({})`, sort `set`", h.name, nm, pred, h.name),
                ));
            }
            ast::Expr::App { head, args, .. } if env.registry.soft_types.contains_key(head) => {
                let tid = env.registry.soft_types[head];
                if args.len() + 1 == env.terms[tid as usize].args.len() {
                    let pred = &env.terms[tid as usize].name;
                    out.push((
                        h.name.clone(),
                        format!("soft-type binder ({}: {}(...)) — predicate `{}`, sort `set`", h.name, head, pred),
                    ));
                    continue;
                }
                out.push((h.name.clone(), format!("hypothesis `{}`", h.name)));
            }
            _ => out.push((h.name.clone(), format!("hypothesis `{}`", h.name))),
        }
    }
    out
}

#[allow(clippy::too_many_arguments)]
fn analyze_items(
    items: &[Item],
    tokens: &[Token],
    total_lines: usize,
    base_dir: Option<&Path>,
    overlays: &BTreeMap<PathBuf, String>,
    active_budget: BudgetMask,
    in_budget_block: bool,
    env: &mut Env,
    loaded: &mut BTreeSet<PathBuf>,
    loading_stack: &mut Vec<PathBuf>,
    diagnostics: &mut Vec<AnalysisDiagnostic>,
    symbols: &mut Vec<SymbolInfo>,
    recorder: &mut GoalRecorder,
) {
    for item in items {
        match item {
            Item::Import { path, span } => {
                if in_budget_block {
                    diagnostics.push(AnalysisDiagnostic {
                        line: span.line,
                        col: span.col,
                        severity: DiagSeverity::Error,
                        code: "error".into(),
                        message: "'import' is only allowed at top level, not inside a budget block".into(),
                    });
                    continue;
                }
                let Some(dir) = base_dir else {
                    diagnostics.push(AnalysisDiagnostic {
                        line: span.line,
                        col: span.col,
                        severity: DiagSeverity::Error,
                        code: "error".into(),
                        message: "'import' is not supported for unsaved documents without a parent directory".into(),
                    });
                    continue;
                };
                if let Err(e) = load_module(&dir.join(path), overlays, env, loaded, loading_stack) {
                    diagnostics.push(AnalysisDiagnostic {
                        line: span.line,
                        col: span.col,
                        severity: DiagSeverity::Error,
                        code: classify_error_code(&e).into(),
                        message: format!("import '{}': {}", path, e),
                    });
                }
            }
            Item::BudgetBlock { budget, items: inner_items, span } => {
                let end_line = find_item_end_line(tokens, *span, true, total_lines);
                match eval_budget(budget) {
                    Err(e) => {
                        push_err_diag(diagnostics, &e, *span);
                    }
                    Ok(inner_budget) => {
                        if in_budget_block && !inner_budget.is_subset_of(active_budget) {
                            let widened = inner_budget.diff(active_budget).axiom_names();
                            diagnostics.push(AnalysisDiagnostic {
                                line: span.line,
                                col: span.col,
                                severity: DiagSeverity::Error,
                                code: "budget-violation".into(),
                                message: format!(
                                    "nested budget block cannot widen enclosing budget {} (attempted to add {:?})",
                                    active_budget, widened
                                ),
                            });
                            continue;
                        }
                        symbols.push(SymbolInfo {
                            name: format!("budget [{}]", inner_budget.minimal_tier_name()),
                            kind: SymbolKind::Budget,
                            line: span.line,
                            col: span.col,
                            end_line,
                            declared_budget: Some(inner_budget),
                            local_binders: Vec::new(),
                        });
                        analyze_items(
                            inner_items,
                            tokens,
                            total_lines,
                            base_dir,
                            overlays,
                            inner_budget,
                            true,
                            env,
                            loaded,
                            loading_stack,
                            diagnostics,
                            symbols,
                            recorder,
                        );
                    }
                }
            }
            Item::Def { name, params, ret_sort, body, span } => {
                let end_line = find_item_end_line(tokens, *span, false, total_lines);
                let binders = collect_local_binders(env, params, &[]);
                symbols.push(SymbolInfo {
                    name: name.clone(),
                    kind: SymbolKind::Def,
                    line: span.line,
                    col: span.col,
                    end_line,
                    declared_budget: None,
                    local_binders: binders,
                });
                if let Err(e) = env.add_def(name.clone(), params, *ret_sort, body, *span) {
                    push_err_diag(diagnostics, &e, *span);
                }
            }
            Item::Theorem { name, params, hyps, concl, proof, is_simp, span } => {
                let end_line = find_item_end_line(tokens, *span, false, total_lines);
                let binders = collect_local_binders(env, params, hyps);
                symbols.push(SymbolInfo {
                    name: name.clone(),
                    kind: SymbolKind::Theorem,
                    line: span.line,
                    col: span.col,
                    end_line,
                    declared_budget: Some(active_budget),
                    local_binders: binders,
                });
                if let Err(e) = env.add_theorem_recorded(
                    name.clone(),
                    params,
                    hyps,
                    concl,
                    proof,
                    active_budget,
                    *is_simp,
                    *span,
                    Some(recorder),
                ) {
                    push_err_diag(diagnostics, &e, *span);
                }
            }
            Item::DefUnique { name, params, body, witness_proof, span } => {
                let end_line = find_item_end_line(tokens, *span, false, total_lines);
                let binders = collect_local_binders(env, params, &[]);
                symbols.push(SymbolInfo {
                    name: name.clone(),
                    kind: SymbolKind::Def,
                    line: span.line,
                    col: span.col,
                    end_line,
                    declared_budget: None,
                    local_binders: binders,
                });
                symbols.push(SymbolInfo {
                    name: format!("{}_eu", name),
                    kind: SymbolKind::Theorem,
                    line: span.line,
                    col: span.col,
                    end_line,
                    declared_budget: Some(active_budget),
                    local_binders: Vec::new(),
                });
                if let Err(e) = env.add_def_unique_recorded(
                    name.clone(),
                    params,
                    body,
                    witness_proof,
                    active_budget,
                    *span,
                    Some(recorder),
                ) {
                    push_err_diag(diagnostics, &e, *span);
                }
            }
            Item::SoftTypeDecl { name, alias_of, span } => {
                let end_line = find_item_end_line(tokens, *span, false, total_lines);
                symbols.push(SymbolInfo {
                    name: name.clone(),
                    kind: SymbolKind::SoftType,
                    line: span.line,
                    col: span.col,
                    end_line,
                    declared_budget: None,
                    local_binders: Vec::new(),
                });
                if let Err(e) = env.add_soft_type(name.clone(), alias_of.clone(), *span) {
                    push_err_diag(diagnostics, &e, *span);
                }
            }
            Item::Cluster { kind, label, sub_pred, sup_pred, thm_name, span } => {
                let end_line = find_item_end_line(tokens, *span, false, total_lines);
                let disp = label.clone().unwrap_or_else(|| thm_name.clone());
                symbols.push(SymbolInfo {
                    name: format!("cluster {}", disp),
                    kind: SymbolKind::Cluster,
                    line: span.line,
                    col: span.col,
                    end_line,
                    declared_budget: Some(active_budget),
                    local_binders: Vec::new(),
                });
                if let Err(e) = env.add_cluster(
                    *kind,
                    label.clone(),
                    sub_pred.as_deref(),
                    sup_pred.as_deref(),
                    thm_name,
                    active_budget,
                    *span,
                ) {
                    push_err_diag(diagnostics, &e, *span);
                }
            }
            Item::SimpAdd { thm_name, span } => {
                if let Err(e) = env.add_simp(thm_name, active_budget, *span) {
                    push_err_diag(diagnostics, &e, *span);
                }
            }
            Item::InductionRule { thm_name, span } => {
                if let Err(e) = env.set_induction_rule(thm_name, active_budget, *span) {
                    push_err_diag(diagnostics, &e, *span);
                }
            }
            Item::AssertBudget { thm_name, budget, span } => match eval_budget(budget) {
                Err(e) => push_err_diag(diagnostics, &e, *span),
                Ok(allowed) => {
                    if let Err(e) = env.check_assert_budget(thm_name, allowed, *span) {
                        push_err_diag(diagnostics, &e, *span);
                    }
                }
            },
        }
    }
}

#[derive(Clone, Debug)]
pub struct BuildArtifacts {
    pub mm0_path: PathBuf,
    pub mmb_path: PathBuf,
    pub manifest_path: PathBuf,
}

/// Sanitize a file stem to safe ASCII `[A-Za-z0-9_-]` for output filenames.
pub fn safe_stem(entry_path: &Path) -> String {
    let raw = entry_path
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("output");
    let clean: String = raw
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() || c == '_' || c == '-' { c } else { '_' })
        .collect();
    if clean.is_empty() { "output".into() } else { clean }
}

/// Emit deterministic `<stem>.mm0`, `<stem>.mmb`, and `<stem>.budget.json` into `out_dir`.
pub fn build_artifacts(
    env: &Env,
    stem: &str,
    out_dir: &Path,
    toolchain: &ZetToolchain,
) -> Result<BuildArtifacts, String> {
    fs::create_dir_all(out_dir)
        .map_err(|e| format!("failed to create output directory '{}': {}", out_dir.display(), e))?;

    let mm0_bytes = mm0_emit::emit_mm0(env, &toolchain.spec_mm0)?;
    let mmb_bytes = mmb_emit::emit_mmb(env);
    let manifest_str = mm0_emit::emit_budget_manifest(env);

    let mm0_path = out_dir.join(format!("{}.mm0", stem));
    let mmb_path = out_dir.join(format!("{}.mmb", stem));
    let manifest_path = out_dir.join(format!("{}.budget.json", stem));

    fs::write(&mm0_path, mm0_bytes)
        .map_err(|e| format!("failed to write '{}': {}", mm0_path.display(), e))?;
    fs::write(&mmb_path, mmb_bytes)
        .map_err(|e| format!("failed to write '{}': {}", mmb_path.display(), e))?;
    fs::write(&manifest_path, manifest_str)
        .map_err(|e| format!("failed to write '{}': {}", manifest_path.display(), e))?;

    Ok(BuildArtifacts { mm0_path, mmb_path, manifest_path })
}

/// Compile and emit artifacts using an optional SHA-256-verified incremental build cache.
/// Returns `(def_count, thm_count, artifacts, cache_hit)`.
pub fn build_with_cache(
    entry_path: &Path,
    out_dir: &Path,
    cache_dir: Option<&Path>,
    toolchain: &ZetToolchain,
) -> Result<(usize, usize, BuildArtifacts, bool), String> {
    let stem = safe_stem(entry_path);
    let cache_key = match cache_dir {
        Some(cdir) => {
            if let Ok(key) = cache::compute_cache_key(entry_path, toolchain) {
                if let Some(hit) = cache::try_restore_cache(cdir, &key, &stem, out_dir) {
                    return Ok((hit.def_count, hit.thm_count, hit.artifacts, true));
                }
                Some((cdir, key))
            } else {
                None
            }
        }
        None => None,
    };

    let env = compile_file(entry_path)?;
    let def_cnt = env.terms.iter().filter(|t| !t.is_base).count();
    let thm_cnt = env.thms.iter().filter(|t| !t.is_base).count();
    let arts = build_artifacts(&env, &stem, out_dir, toolchain)?;
    if let Some((cdir, key)) = cache_key {
        cache::store_cache(cdir, &key, &arts, def_cnt, thm_cnt)?;
    }
    Ok((def_cnt, thm_cnt, arts, false))
}

/// Compile, emit certificates, and execute the MANDATORY Dual-Oracle verification pipeline!
pub fn verify_file(
    entry_path: &Path,
    out_dir: Option<&Path>,
    toolchain: &ZetToolchain,
) -> Result<(Env, Option<BuildArtifacts>, DualOracleResult), String> {
    let env = compile_file(entry_path)?;
    let stem = safe_stem(entry_path);

    match out_dir {
        Some(dir) => {
            let arts = build_artifacts(&env, &stem, dir, toolchain)?;
            let res = run_dual_oracles(
                &toolchain.mm0_c,
                &toolchain.auditor,
                &toolchain.spec_mm0,
                &toolchain.spec_sha256,
                &arts.mm0_path,
                &arts.mmb_path,
                &arts.manifest_path,
            )?;
            Ok((env, Some(arts), res))
        }
        None => {
            let seq = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
            let tmp_dir = std::env::temp_dir().join(format!(
                "zet_verify_{}_{}",
                std::process::id(),
                seq
            ));
            let arts = build_artifacts(&env, &stem, &tmp_dir, toolchain)?;
            let res = run_dual_oracles(
                &toolchain.mm0_c,
                &toolchain.auditor,
                &toolchain.spec_mm0,
                &toolchain.spec_sha256,
                &arts.mm0_path,
                &arts.mmb_path,
                &arts.manifest_path,
            );
            let _ = fs::remove_dir_all(&tmp_dir);
            let ok = res?;
            Ok((env, None, ok))
        }
    }
}

/// Build (with optional cache) and ALWAYS execute BOTH Oracle 1 (`mm0-c`) and Oracle 2
/// (`audit_mmb_axioms.py`) — including on warm cache hits! If a restored cache entry fails
/// either oracle (e.g. attacker tampered both `.mmb` and `.meta.json`), it is evicted and an
/// error is returned.
pub fn verify_with_cache(
    entry_path: &Path,
    out_dir: Option<&Path>,
    cache_dir: Option<&Path>,
    toolchain: &ZetToolchain,
) -> Result<(usize, usize, Option<BuildArtifacts>, DualOracleResult, bool), String> {
    let owned_tmp = if out_dir.is_none() {
        let seq = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
        Some(std::env::temp_dir().join(format!(
            "zet_verify_{}_{}",
            std::process::id(),
            seq
        )))
    } else {
        None
    };
    let target_dir = out_dir.unwrap_or_else(|| owned_tmp.as_deref().unwrap());
    let key_for_evict = cache_dir.and_then(|_| cache::compute_cache_key(entry_path, toolchain).ok());

    let build_res = build_with_cache(entry_path, target_dir, cache_dir, toolchain);
    let (def_cnt, thm_cnt, arts, cache_hit) = match build_res {
        Ok(v) => v,
        Err(e) => {
            if let Some(ref td) = owned_tmp {
                let _ = fs::remove_dir_all(td);
            }
            return Err(e);
        }
    };

    let oracle_res = run_dual_oracles(
        &toolchain.mm0_c,
        &toolchain.auditor,
        &toolchain.spec_mm0,
        &toolchain.spec_sha256,
        &arts.mm0_path,
        &arts.mmb_path,
        &arts.manifest_path,
    );
    if oracle_res.is_err() {
        if let (Some(cdir), Some(key)) = (cache_dir, key_for_evict.as_deref()) {
            cache::evict_cache(cdir, key);
        }
    }
    if let Some(ref td) = owned_tmp {
        let _ = fs::remove_dir_all(td);
    }
    let ok = oracle_res?;
    Ok((def_cnt, thm_cnt, out_dir.map(|_| arts), ok, cache_hit))
}
