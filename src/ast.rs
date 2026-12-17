//! Abstract Syntax Tree for Zet (Phase 1 Core + Budget Expressions).

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Span {
    pub line: usize,
    pub col: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Sort {
    Wff,
    Set,
}

impl Sort {
    pub fn as_mm0(self) -> &'static str {
        match self {
            Sort::Wff => "wff",
            Sort::Set => "set",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BinderKind {
    /// Bound set variable `{x: set}`
    Bound,
    /// Dummy bound set variable `{.x: set}` (only valid in `def`)
    Dummy,
    /// Regular expression variable `(a: set)` or `(ph: wff x y)`
    Regular { deps: Vec<String> },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Param {
    pub name: String,
    pub sort: Sort,
    pub kind: BinderKind,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HypDecl {
    pub name: String,
    pub formula: Expr,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BudgetExpr {
    /// Named profile: `FOL`, `BST`, `Z`, `Z_Reg`, `ZF`, `ZFC`, `Inacc1`, `Inacc2`, `TG`
    Profile(String),
    /// Explicit set of axioms (implicitly includes FOL): `[ax_ext, ax_emp]`
    Explicit(Vec<String>),
    /// Add axioms to a base budget: `Z + [ax_ac]`
    Add(Box<BudgetExpr>, Vec<String>),
    /// Exclude axioms from a base budget: `ZFC without [ax_rep, ax_ac]`
    Without(Box<BudgetExpr>, Vec<String>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Expr {
    Var(String, Span),
    Hole(Span),
    /// Prefix/function call `f(e1, e2, ...)` or sugar desugared to core terms
    App {
        head: String,
        args: Vec<Expr>,
        span: Span,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ClusterKind {
    /// `cluster sub Sub <: Sup by thm;`
    Sub,
    /// `cluster term by thm;`
    Term,
    /// `cluster attr by thm;`
    Attr,
    /// `instance Name by thm;`
    Instance,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CalcRel {
    Eq,
    Imp,
    Iff,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CalcStep {
    /// `None` denotes `_` (reuses previous step's RHS)
    pub lhs: Option<Expr>,
    pub rel: CalcRel,
    pub rhs: Expr,
    pub proof: ProofTerm,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Tactic {
    Intro { names: Vec<String>, span: Span },
    Apply { term: String, expr_args: Vec<Expr>, span: Span },
    Exact { proof: ProofTerm, span: Span },
    Rw { rev: bool, rule: String, expr_args: Vec<Expr>, at_hyp: Option<String>, span: Span },
    Simp { extras: Vec<String>, span: Span },
    Cases { hyp: String, with_names: Vec<String>, span: Span },
    Induction { hyp: Option<String>, using_thm: Option<String>, span: Span },
    Use { witness: Expr, span: Span },
    Have { name: String, ty: Expr, proof: ProofTerm, span: Span },
    Calc { steps: Vec<CalcStep>, span: Span },
    SoftType { span: Span },
    Split { span: Span },
    Left { span: Span },
    Right { span: Span },
    Unfold { def_name: String, at_hyp: Option<String>, span: Span },
    Refl { span: Span },
    Assumption { span: Span },
    ByContra { name: String, span: Span },
    Contradiction { span: Span },
    Trivial { span: Span },
    EqChain { span: Span },
    Arith { span: Span },
    Tauto { span: Span },
    Focus { tactics: Vec<Tactic>, span: Span },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProofTerm {
    /// Reference to a local hypothesis or `let`-bound subproof
    HypRef(String, Span),
    /// Apply axiom or previously proved theorem:
    /// `thm_name(expr_args...; hyp_proofs...)` — or if all args unambiguous, `thm_name(args...)`
    /// where explicit syntax splits expression args and proof args via `;`, or omits `;` when 0 hyps!
    Apply {
        name: String,
        expr_args: Vec<Expr>,
        proof_args: Vec<ProofTerm>,
        span: Span,
    },
    /// Automatic definitional conversion `conv(target_expr, subproof)`:
    /// verifies `target_expr ≡_def conclusion(subproof)` and emits exact MMB `Conv/Unfold/Cong/Refl/Symm`!
    Conv {
        target: Expr,
        subproof: Box<ProofTerm>,
        span: Span,
    },
    /// Local proof binding `let h := p1; p2` (DAG sharing + clean step-by-step proofs!)
    Let {
        name: String,
        ty: Option<Expr>,
        value: Box<ProofTerm>,
        body: Box<ProofTerm>,
        span: Span,
    },
    /// Introduce a fresh dummy bound set variable in scope of a proof: `fresh z; body`
    Fresh {
        name: String,
        body: Box<ProofTerm>,
        span: Span,
    },
    /// Interactive proof-producing tactic block: `by { tac1; tac2; ... }`
    By {
        tactics: Vec<Tactic>,
        span: Span,
    },
    /// Calculational transitivity chain: `calc { e1 = e2 := p1; _ = e3 := p2; }`
    Calc {
        steps: Vec<CalcStep>,
        span: Span,
    },
    /// Inline weakest-footprint budgeted soft-type / cluster discharge: `by_cluster`
    ByCluster(Span),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Item {
    Import {
        path: String,
        span: Span,
    },
    BudgetBlock {
        budget: BudgetExpr,
        items: Vec<Item>,
        span: Span,
    },
    Def {
        name: String,
        params: Vec<Param>,
        ret_sort: Sort,
        body: Expr,
        span: Span,
    },
    Theorem {
        name: String,
        params: Vec<Param>,
        hyps: Vec<HypDecl>,
        concl: Expr,
        proof: ProofTerm,
        is_simp: bool,
        span: Span,
    },
    /// Conservative relational definition paired with an existence-uniqueness witness proof:
    /// `def_unique name <params>: wff := <body> by <proof>;` (emits `def name` + `theorem name_eu`)
    DefUnique {
        name: String,
        params: Vec<Param>,
        body: Expr,
        witness_proof: ProofTerm,
        span: Span,
    },
    /// Register an existing `def` (returning `wff`) as a soft-type predicate (optionally via alias)
    SoftTypeDecl {
        name: String,
        alias_of: Option<String>,
        span: Span,
    },
    /// Register a strength-budgeted soft-type cluster or tagged-structure instance
    Cluster {
        kind: ClusterKind,
        label: Option<String>,
        sub_pred: Option<String>,
        sup_pred: Option<String>,
        thm_name: String,
        span: Span,
    },
    /// Register an existing theorem as a budget-filtered `@[simp]` rewrite/closure lemma
    SimpAdd {
        thm_name: String,
        span: Span,
    },
    /// Register an existing theorem as the default `induction` rule
    InductionRule {
        thm_name: String,
        span: Span,
    },
    AssertBudget {
        thm_name: String,
        budget: BudgetExpr,
        span: Span,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Program {
    pub items: Vec<Item>,
}
