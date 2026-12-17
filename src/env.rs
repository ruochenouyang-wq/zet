//! Core environment, frozen 27-axiom MM0 base, kernel AST (`KExpr` / `KProof` / `KConv`),
//! first-order unification for omitted/hole expression arguments, automatic definitional
//! conversion synthesizer (`conv`), and static axiom-budget enforcement.

use std::collections::{BTreeMap, BTreeSet};
use crate::ast::{self, BinderKind, BudgetExpr, ClusterKind, Sort, Span};
use crate::budget::BudgetMask;
use crate::soft_type::{SoftTypeRegistry, UniqueDefInfo};
use crate::tactic_auto::GoalRecorder;

pub const SORT_WFF: u8 = 0;
pub const SORT_SET: u8 = 1;
pub const MAX_BOUND_VARS: usize = 55;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Binder {
    pub name: String,
    pub sort: Sort,
    pub bound: bool,
    /// For bound var: `1 << bv_idx`. For regular var: bitmask of allowed bound vars.
    pub deps: u64,
}

impl Binder {
    pub fn to_mmb_u64(&self) -> u64 {
        let sort_id = match self.sort {
            Sort::Wff => SORT_WFF as u64,
            Sort::Set => SORT_SET as u64,
        };
        let mut v = (sort_id & 0x7F) << 56;
        if self.bound {
            v |= 1u64 << 63;
        }
        v |= self.deps & ((1u64 << 55) - 1);
        v
    }
}

/// Core kernel expression (de Bruijn-free, explicit var/dummy indices within a declaration).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum KExpr {
    /// Declared parameter `0..num_args` (or proof-local `fresh` dummy variable when `idx >= num_args`!)
    Var(u32),
    /// Dummy variable inside a `def` body (index `0..num_dummies`)
    Dummy(u32, Sort),
    /// Term or def application `term_id(args...)`
    App(u32, Vec<KExpr>),
}

#[derive(Clone, Debug)]
pub struct TermDecl {
    pub id: u32,
    pub name: String,
    pub args: Vec<Binder>,
    pub ret_sort: Sort,
    pub ret_deps: u64,
    /// For `def`: `(dummy_names, body_expr)`. `None` for primitive `term`.
    pub def_body: Option<(Vec<String>, KExpr)>,
    pub is_base: bool,
}

#[derive(Clone, Debug)]
pub enum KConv {
    Refl,
    Symm(Box<KConv>),
    Cong(Vec<KConv>),
    /// Unfold LHS `def` with explicit dummy instantiations (bound `KExpr::Var` IDs), yielding `unfolded`,
    /// followed by sub-conversion `unfolded =?= rhs`.
    Unfold {
        unfolded: KExpr,
        rest: Box<KConv>,
    },
}

#[derive(Clone, Debug)]
pub enum KProof {
    /// Reference to theorem hypothesis `0..num_hyps`
    Hyp(u32),
    /// Apply axiom or theorem `thm_id` with fully elaborated `expr_args`, `proof_args`, and `concl`
    Apply {
        thm_id: u32,
        expr_args: Vec<KExpr>,
        proof_args: Vec<KProof>,
        concl: KExpr,
    },
    /// Definitional conversion `target =?= concl(subproof)`
    Conv {
        target: KExpr,
        subproof: Box<KProof>,
        conv: KConv,
    },
    /// Shared local proof binding (lazily emitted with `Save` on first use in MMB!)
    Let {
        slot: u32,
        value: Box<KProof>,
        body: Box<KProof>,
    },
    /// Reference to `Let` slot `slot`
    LetRef(u32),
}

#[derive(Clone, Debug)]
pub struct ThmDecl {
    pub id: u32,
    pub name: String,
    pub args: Vec<Binder>,
    pub hyps: Vec<(String, KExpr)>,
    pub concl: KExpr,
    pub is_axiom: bool,
    pub is_base: bool,
    /// Number of proof-local `fresh` bound set variables (indices `args.len() .. args.len() + fresh_count`)
    pub fresh_count: u32,
    pub proof: Option<KProof>,
    /// Declared budget bitmask (for user theorems; equals `actual_axioms` for base axioms)
    pub declared_budget: BudgetMask,
    /// Exact transitive primitive axioms used in this theorem's proof
    pub actual_axioms: BudgetMask,
    /// Direct theorem/axiom IDs called in the proof (for crisp budget-violation diagnostics)
    pub direct_calls: Vec<u32>,
}

pub struct Env {
    pub terms: Vec<TermDecl>,
    pub term_by_name: BTreeMap<String, u32>,
    pub thms: Vec<ThmDecl>,
    pub thm_by_name: BTreeMap<String, u32>,
    /// Ordered declarations added after `spec/zet_zfc.mm0` (for deterministic `.mm0`/`.mmb` emission)
    pub post_base_order: Vec<DeclRef>,
    /// Phase 2 strength-budgeted soft-type, cluster, `@[simp]`, `def_unique`, and induction registry
    pub registry: SoftTypeRegistry,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DeclRef {
    Term(u32),
    Thm(u32),
}

/// Evaluate a `BudgetExpr` into an exact 27-axiom `BudgetMask`.
pub fn eval_budget(expr: &BudgetExpr) -> Result<BudgetMask, String> {
    match expr {
        BudgetExpr::Profile(p) => BudgetMask::from_profile(p).ok_or_else(|| {
            format!(
                "unknown budget profile '{}' (valid: FOL, BST, Z, Z_Reg, ZF, ZFC, Inacc1, Inacc2, TG)",
                p
            )
        }),
        BudgetExpr::Explicit(axs) => {
            let mut m = BudgetMask::FOL;
            for a in axs {
                let bit = BudgetMask::from_axiom_name(a)
                    .ok_or_else(|| format!("unknown axiom name '{}' in budget", a))?;
                m = m.union(bit);
            }
            Ok(m)
        }
        BudgetExpr::Add(base, axs) => {
            let mut m = eval_budget(base)?;
            for a in axs {
                let bit = BudgetMask::from_axiom_name(a)
                    .ok_or_else(|| format!("unknown axiom name '{}' in budget '+'", a))?;
                m = m.union(bit);
            }
            Ok(m)
        }
        BudgetExpr::Without(base, axs) => {
            let mut m = eval_budget(base)?;
            for a in axs {
                let bit = BudgetMask::from_axiom_name(a)
                    .ok_or_else(|| format!("unknown axiom name '{}' in budget 'without'", a))?;
                m = m.diff(bit);
            }
            Ok(m)
        }
    }
}

/// Variable dependency metadata during checking of a single declaration.
#[derive(Clone, Debug)]
pub(crate) struct LocalVarInfo {
    pub(crate) sort: Sort,
    pub(crate) bound: bool,
    /// `deps` bitmask (for bound/fresh var: `1 << bv_bit`; for regular var: declared `deps`)
    pub(crate) deps: u64,
    /// `name` for error messages
    pub(crate) name: String,
}

impl Env {
    /// Initialize environment with the exact frozen 27-axiom, 19-term/def `spec/zet_zfc.mm0` base!
    pub fn with_frozen_base() -> Self {
        let mut env = Env {
            terms: Vec::new(),
            term_by_name: BTreeMap::new(),
            thms: Vec::new(),
            thm_by_name: BTreeMap::new(),
            post_base_order: Vec::new(),
            registry: SoftTypeRegistry::default(),
        };
        env.populate_base();
        env
    }

    fn b_wff(name: &str, deps: u64) -> Binder {
        Binder { name: name.into(), sort: Sort::Wff, bound: false, deps }
    }
    fn b_set(name: &str, deps: u64) -> Binder {
        Binder { name: name.into(), sort: Sort::Set, bound: false, deps }
    }
    fn b_bv(name: &str, bit: u32) -> Binder {
        Binder { name: name.into(), sort: Sort::Set, bound: true, deps: 1u64 << bit }
    }

    fn add_base_term(&mut self, name: &str, args: Vec<Binder>, ret_sort: Sort) -> u32 {
        let id = self.terms.len() as u32;
        self.terms.push(TermDecl {
            id,
            name: name.into(),
            args,
            ret_sort,
            ret_deps: 0,
            def_body: None,
            is_base: true,
        });
        self.term_by_name.insert(name.into(), id);
        id
    }

    fn add_base_def(
        &mut self,
        name: &str,
        args: Vec<Binder>,
        ret_sort: Sort,
        dummies: &[&str],
        body: KExpr,
    ) -> u32 {
        let id = self.terms.len() as u32;
        self.terms.push(TermDecl {
            id,
            name: name.into(),
            args,
            ret_sort,
            ret_deps: 0,
            def_body: Some((dummies.iter().map(|s| (*s).into()).collect(), body)),
            is_base: true,
        });
        self.term_by_name.insert(name.into(), id);
        id
    }

    fn add_base_axiom(&mut self, name: &str, args: Vec<Binder>, hyps: Vec<KExpr>, concl: KExpr) -> u32 {
        let id = self.thms.len() as u32;
        let ax_mask = BudgetMask::from_axiom_name(name).expect("frozen base axiom must be in ALL_AXIOMS");
        let named_hyps = hyps
            .into_iter()
            .enumerate()
            .map(|(i, h)| (format!("h{}", i + 1), h))
            .collect();
        self.thms.push(ThmDecl {
            id,
            name: name.into(),
            args,
            hyps: named_hyps,
            concl,
            is_axiom: true,
            is_base: true,
            fresh_count: 0,
            proof: None,
            declared_budget: ax_mask,
            actual_axioms: ax_mask,
            direct_calls: Vec::new(),
        });
        self.thm_by_name.insert(name.into(), id);
        id
    }

    fn populate_base(&mut self) {
        use KExpr::{App, Dummy, Var};
        let v = Var;
        let d = |i| Dummy(i, Sort::Set);

        // 1. Propositional logic
        let t_wi = self.add_base_term("wi", vec![Self::b_wff("ph", 0), Self::b_wff("ps", 0)], Sort::Wff);
        let t_wn = self.add_base_term("wn", vec![Self::b_wff("ph", 0)], Sort::Wff);
        let wi = |a, b| App(t_wi, vec![a, b]);
        let wn = |a| App(t_wn, vec![a]);

        self.add_base_axiom("ax_1", vec![Self::b_wff("ph", 0), Self::b_wff("ps", 0)], vec![], wi(v(0), wi(v(1), v(0))));
        self.add_base_axiom(
            "ax_2",
            vec![Self::b_wff("ph", 0), Self::b_wff("ps", 0), Self::b_wff("ch", 0)],
            vec![],
            wi(wi(v(0), wi(v(1), v(2))), wi(wi(v(0), v(1)), wi(v(0), v(2)))),
        );
        self.add_base_axiom(
            "ax_3",
            vec![Self::b_wff("ph", 0), Self::b_wff("ps", 0)],
            vec![],
            wi(wi(wn(v(0)), wn(v(1))), wi(v(1), v(0))),
        );
        self.add_base_axiom(
            "ax_mp",
            vec![Self::b_wff("ph", 0), Self::b_wff("ps", 0)],
            vec![v(0), wi(v(0), v(1))],
            v(1),
        );

        let t_wb = self.add_base_def(
            "wb",
            vec![Self::b_wff("ph", 0), Self::b_wff("ps", 0)],
            Sort::Wff,
            &[],
            wn(wi(wi(v(0), v(1)), wn(wi(v(1), v(0))))),
        );
        let t_wa = self.add_base_def(
            "wa",
            vec![Self::b_wff("ph", 0), Self::b_wff("ps", 0)],
            Sort::Wff,
            &[],
            wn(wi(v(0), wn(v(1)))),
        );
        let t_wo = self.add_base_def(
            "wo",
            vec![Self::b_wff("ph", 0), Self::b_wff("ps", 0)],
            Sort::Wff,
            &[],
            wi(wn(v(0)), v(1)),
        );
        let wb = |a, b| App(t_wb, vec![a, b]);
        let wa = |a, b| App(t_wa, vec![a, b]);
        let wo = |a, b| App(t_wo, vec![a, b]);

        // 2. First-order logic
        let t_wal = self.add_base_term("wal", vec![Self::b_bv("x", 0), Self::b_wff("ph", 1)], Sort::Wff);
        let wal = |x, ph| App(t_wal, vec![x, ph]);

        let t_wex = self.add_base_def(
            "wex",
            vec![Self::b_bv("x", 0), Self::b_wff("ph", 1)],
            Sort::Wff,
            &[],
            wn(wal(v(0), wn(v(1)))),
        );
        let wex = |x, ph| App(t_wex, vec![x, ph]);

        self.add_base_axiom("ax_gen", vec![Self::b_bv("x", 0), Self::b_wff("ph", 1)], vec![v(1)], wal(v(0), v(1)));
        self.add_base_axiom(
            "ax_4",
            vec![Self::b_bv("x", 0), Self::b_wff("ph", 1), Self::b_wff("ps", 1)],
            vec![],
            wi(wal(v(0), wi(v(1), v(2))), wi(wal(v(0), v(1)), wal(v(0), v(2)))),
        );
        self.add_base_axiom(
            "ax_5",
            vec![Self::b_bv("x", 0), Self::b_wff("ph", 0)],
            vec![],
            wi(v(1), wal(v(0), v(1))),
        );

        let t_weq = self.add_base_term("weq", vec![Self::b_set("a", 0), Self::b_set("b", 0)], Sort::Wff);
        let t_wel = self.add_base_term("wel", vec![Self::b_set("a", 0), Self::b_set("b", 0)], Sort::Wff);
        let weq = |a, b| App(t_weq, vec![a, b]);
        let wel = |a, b| App(t_wel, vec![a, b]);

        let t_weu = self.add_base_def(
            "weu",
            vec![Self::b_bv("x", 0), Self::b_wff("ph", 1)],
            Sort::Wff,
            &["y"],
            wex(d(0), wal(v(0), wb(v(1), weq(v(0), d(0))))),
        );
        let weu = |x, ph| App(t_weu, vec![x, ph]);

        self.add_base_axiom("ax_6", vec![Self::b_bv("x", 0), Self::b_set("a", 0)], vec![], wex(v(0), weq(v(0), v(1))));
        self.add_base_axiom("ax_7", vec![Self::b_set("a", 0), Self::b_set("b", 0), Self::b_set("c", 0)], vec![], wi(weq(v(0), v(1)), wi(weq(v(0), v(2)), weq(v(1), v(2)))));
        self.add_base_axiom("ax_8", vec![Self::b_set("a", 0), Self::b_set("b", 0), Self::b_set("c", 0)], vec![], wi(weq(v(0), v(1)), wi(wel(v(0), v(2)), wel(v(1), v(2)))));
        self.add_base_axiom("ax_9", vec![Self::b_set("a", 0), Self::b_set("b", 0), Self::b_set("c", 0)], vec![], wi(weq(v(0), v(1)), wi(wel(v(2), v(0)), wel(v(2), v(1)))));
        self.add_base_axiom("ax_10", vec![Self::b_bv("x", 0), Self::b_wff("ph", 1)], vec![], wi(wn(wal(v(0), v(1))), wal(v(0), wn(wal(v(0), v(1))))));
        self.add_base_axiom("ax_11", vec![Self::b_bv("x", 0), Self::b_bv("y", 1), Self::b_wff("ph", 0b11)], vec![], wi(wal(v(0), wal(v(1), v(2))), wal(v(1), wal(v(0), v(2)))));
        self.add_base_axiom("ax_12", vec![Self::b_bv("x", 0), Self::b_set("a", 0), Self::b_wff("ph", 1)], vec![], wi(weq(v(0), v(1)), wi(v(2), wal(v(0), wi(weq(v(0), v(1)), v(2))))));

        // 3. Conservative helper predicates
        let t_wsub = self.add_base_def("wsub", vec![Self::b_set("a", 0), Self::b_set("b", 0)], Sort::Wff, &["z"], wal(d(0), wi(wel(d(0), v(0)), wel(d(0), v(1)))));
        let wsub = |a, b| App(t_wsub, vec![a, b]);

        let t_wemp = self.add_base_def("wemp", vec![Self::b_set("e", 0)], Sort::Wff, &["z"], wal(d(0), wn(wel(d(0), v(0)))));
        let wemp = |e| App(t_wemp, vec![e]);

        let t_wsing = self.add_base_def("wsing", vec![Self::b_set("a", 0), Self::b_set("s", 0)], Sort::Wff, &["z"], wal(d(0), wb(wel(d(0), v(1)), weq(d(0), v(0)))));
        let wsing = |a, s| App(t_wsing, vec![a, s]);

        let t_wpair = self.add_base_def("wpair", vec![Self::b_set("a", 0), Self::b_set("b", 0), Self::b_set("p", 0)], Sort::Wff, &["z"], wal(d(0), wb(wel(d(0), v(2)), wo(weq(d(0), v(0)), weq(d(0), v(1))))));
        let wpair = |a, b, p| App(t_wpair, vec![a, b, p]);

        let t_wopair = self.add_base_def(
            "wopair",
            vec![Self::b_set("a", 0), Self::b_set("b", 0), Self::b_set("p", 0)],
            Sort::Wff,
            &["s", "t"],
            wex(d(0), wex(d(1), wa(wa(wsing(v(0), d(0)), wpair(v(0), v(1), d(1))), wpair(d(0), d(1), v(2))))),
        );
        let wopair = |a, b, p| App(t_wopair, vec![a, b, p]);

        let t_wsucc = self.add_base_def("wsucc", vec![Self::b_set("a", 0), Self::b_set("b", 0)], Sort::Wff, &["z"], wal(d(0), wb(wel(d(0), v(1)), wo(wel(d(0), v(0)), weq(d(0), v(0))))));
        let wsucc = |a, b| App(t_wsucc, vec![a, b]);

        let t_wpow_rel = self.add_base_def("wpow_rel", vec![Self::b_set("a", 0), Self::b_set("p", 0)], Sort::Wff, &["y"], wal(d(0), wb(wel(d(0), v(1)), wsub(d(0), v(0)))));
        let wpow_rel = |a, p| App(t_wpow_rel, vec![a, p]);

        let t_wind = self.add_base_def(
            "winductive",
            vec![Self::b_set("x", 0)],
            Sort::Wff,
            &["y", "z"],
            wa(
                wex(d(0), wa(wel(d(0), v(0)), wemp(d(0)))),
                wal(d(0), wi(wel(d(0), v(0)), wex(d(1), wa(wel(d(1), v(0)), wsucc(d(0), d(1)))))),
            ),
        );
        let wind = |x| App(t_wind, vec![x]);

        // dummies for wgroth: x=0, y=1, z=2, i=3, f=4, v=5, p=6, w=7
        let (dx, dy, dz, di, df, dv, dp, dw) = (d(0), d(1), d(2), d(3), d(4), d(5), d(6), d(7));
        let c1 = wal(dx.clone(), wi(wel(dx.clone(), v(0)), wal(dy.clone(), wi(wel(dy.clone(), dx.clone()), wel(dy.clone(), v(0))))));
        let c2 = wal(dx.clone(), wi(wel(dx.clone(), v(0)), wal(dy.clone(), wi(wel(dy.clone(), v(0)), wex(dp.clone(), wa(wel(dp.clone(), v(0)), wpair(dx.clone(), dy.clone(), dp.clone())))))));
        let c3 = wal(dx.clone(), wi(wel(dx.clone(), v(0)), wex(dp.clone(), wa(wel(dp.clone(), v(0)), wpow_rel(dx.clone(), dp.clone())))));
        let c4_hyp = wal(dx.clone(), wi(wel(dx.clone(), di.clone()), weu(dy.clone(), wa(wel(dy.clone(), v(0)), wex(dp.clone(), wa(wel(dp.clone(), df.clone()), wopair(dx.clone(), dy.clone(), dp.clone())))))));
        let c4_concl = wex(dv.clone(), wa(wel(dv.clone(), v(0)), wal(dz.clone(), wb(
            wel(dz.clone(), dv.clone()),
            wex(dx.clone(), wa(wel(dx.clone(), di.clone()), wex(dy.clone(), wa(wa(wel(dy.clone(), v(0)), wel(dz.clone(), dy.clone())), wex(dp.clone(), wa(wel(dp.clone(), df.clone()), wopair(dx.clone(), dy.clone(), dp.clone()))))))),
        ))));
        let c4 = wal(di.clone(), wi(wel(di.clone(), v(0)), wal(df.clone(), wi(c4_hyp, c4_concl))));
        let c5 = wex(dw.clone(), wa(wel(dw.clone(), v(0)), wind(dw.clone())));
        let t_wgroth = self.add_base_def(
            "wgroth",
            vec![Self::b_set("u", 0)],
            Sort::Wff,
            &["x", "y", "z", "i", "f", "v", "p", "w"],
            wa(wa(wa(wa(c1, c2), c3), c4), c5),
        );
        let wgroth = |u| App(t_wgroth, vec![u]);

        // 4. Independent ZFC + Inacc1/Inacc2/TG axioms (13 set axioms)
        self.add_base_axiom("ax_ext", vec![Self::b_bv("x", 0), Self::b_set("a", 0), Self::b_set("b", 0)], vec![], wi(wal(v(0), wb(wel(v(0), v(1)), wel(v(0), v(2)))), weq(v(1), v(2))));
        self.add_base_axiom("ax_emp", vec![Self::b_bv("x", 0), Self::b_bv("y", 1)], vec![], wex(v(0), wal(v(1), wn(wel(v(1), v(0))))));
        self.add_base_axiom("ax_pair", vec![Self::b_bv("x", 0), Self::b_bv("y", 1), Self::b_set("a", 0), Self::b_set("b", 0)], vec![], wex(v(0), wal(v(1), wb(wel(v(1), v(0)), wo(weq(v(1), v(2)), weq(v(1), v(3)))))));
        self.add_base_axiom("ax_un", vec![Self::b_bv("x", 0), Self::b_bv("y", 1), Self::b_bv("z", 2), Self::b_set("a", 0)], vec![], wex(v(0), wal(v(1), wb(wel(v(1), v(0)), wex(v(2), wa(wel(v(1), v(2)), wel(v(2), v(3))))))));
        self.add_base_axiom("ax_pow", vec![Self::b_bv("x", 0), Self::b_bv("y", 1), Self::b_bv("z", 2), Self::b_set("a", 0)], vec![], wex(v(0), wal(v(1), wb(wel(v(1), v(0)), wal(v(2), wi(wel(v(2), v(1)), wel(v(2), v(3))))))));
        self.add_base_axiom("ax_sep", vec![Self::b_bv("x", 0), Self::b_bv("y", 1), Self::b_set("a", 0), Self::b_wff("ph", 1 << 1)], vec![], wex(v(0), wal(v(1), wb(wel(v(1), v(0)), wa(wel(v(1), v(2)), v(3))))));
        self.add_base_axiom("ax_inf", vec![Self::b_bv("x", 0)], vec![], wex(v(0), wind(v(0))));
        self.add_base_axiom("ax_reg", vec![Self::b_bv("x", 0), Self::b_bv("y", 1), Self::b_set("a", 0)], vec![], wi(wex(v(0), wel(v(0), v(2))), wex(v(0), wa(wel(v(0), v(2)), wal(v(1), wi(wel(v(1), v(0)), wn(wel(v(1), v(2)))))))));
        self.add_base_axiom(
            "ax_rep",
            vec![Self::b_bv("x", 0), Self::b_bv("y", 1), Self::b_bv("z", 2), Self::b_set("a", 0), Self::b_wff("ph", (1 << 1) | (1 << 2))],
            vec![],
            wi(
                wal(v(1), wi(wel(v(1), v(3)), wex(v(0), wal(v(2), wi(v(4), weq(v(2), v(0))))))),
                wex(v(0), wal(v(2), wb(wel(v(2), v(0)), wex(v(1), wa(wel(v(1), v(3)), v(4)))))),
            ),
        );
        self.add_base_axiom(
            "ax_ac",
            vec![Self::b_bv("f", 0), Self::b_bv("y", 1), Self::b_bv("z", 2), Self::b_bv("p", 3), Self::b_set("a", 0)],
            vec![],
            wex(v(0), wal(v(1), wi(wel(v(1), v(4)), wi(
                wex(v(2), wel(v(2), v(1))),
                weu(v(2), wa(wel(v(2), v(1)), wex(v(3), wa(wel(v(3), v(0)), wopair(v(1), v(2), v(3)))))),
            )))),
        );
        self.add_base_axiom("ax_inacc1", vec![Self::b_bv("u", 0)], vec![], wex(v(0), wgroth(v(0))));
        self.add_base_axiom("ax_inacc2", vec![Self::b_bv("u", 0), Self::b_bv("v", 1)], vec![], wex(v(0), wex(v(1), wa(wa(wgroth(v(0)), wgroth(v(1))), wel(v(0), v(1))))));
        self.add_base_axiom("ax_tg", vec![Self::b_bv("u", 0), Self::b_set("a", 0)], vec![], wex(v(0), wa(wel(v(1), v(0)), wgroth(v(0)))));

        debug_assert_eq!(self.terms.len(), 19);
        debug_assert_eq!(self.thms.len(), 27);
    }

    fn is_reserved_mm0_keyword(name: &str) -> bool {
        matches!(
            name,
            "sort" | "term" | "axiom" | "def" | "theorem" | "pub" | "abstract" | "local"
            | "pure" | "strict" | "provable" | "free" | "delimiter" | "prefix" | "infixl"
            | "infixr" | "coercion" | "notation" | "prec" | "max" | "input" | "output"
            | "wff" | "set" | "import"
        )
    }

    /// Track which dummy indices appear free or used in `e` (`Def`-mode).
    fn check_def_dummies(&self, e: &KExpr, used: &mut [bool]) -> u64 {
        match e {
            KExpr::Var(_) => 0,
            KExpr::Dummy(di, _) => {
                used[*di as usize] = true;
                1u64 << (*di as u32)
            }
            KExpr::App(tid, args) => {
                let td = &self.terms[*tid as usize];
                let mut bv_masks: Vec<u64> = Vec::new();
                let mut accum = 0u64;
                for (a, b) in args.iter().zip(td.args.iter()) {
                    let mut dm = self.check_def_dummies(a, used);
                    if b.bound {
                        bv_masks.push(dm);
                    } else {
                        for (j, &bm) in bv_masks.iter().enumerate() {
                            if (b.deps & (1u64 << j)) != 0 {
                                dm &= !bm;
                            }
                        }
                        accum |= dm;
                    }
                }
                if td.ret_deps != 0 {
                    for (j, &bm) in bv_masks.iter().enumerate() {
                        if (td.ret_deps & (1u64 << j)) != 0 {
                            accum |= bm;
                        }
                    }
                }
                accum
            }
        }
    }

    /// Defense-in-depth `Thm`-mode `deps` bitmask matching `verifier.c` L439-455 (`mode != Def`),
    /// PLUS propagating `ret_deps` if ever non-zero so `FV(e) ⊆ V(e)` always holds.
    /// (Note: `add_def` and Oracle 2 `audit_mmb_axioms.py` both strictly forbid `ret_deps != 0`
    /// to close the upstream `mm0-c @ d2ba6e7d` `verifier.c` L446-462 soundness bug.)
    pub(crate) fn expr_thm_deps(&self, e: &KExpr, vars: &[LocalVarInfo]) -> u64 {
        match e {
            KExpr::Var(i) => vars[*i as usize].deps,
            KExpr::Dummy(_, _) => 0,
            KExpr::App(tid, args) => {
                let td = &self.terms[*tid as usize];
                let mut accum = 0u64;
                let mut bv_idx = 0u32;
                for (a, b) in args.iter().zip(td.args.iter()) {
                    if b.bound {
                        if (td.ret_deps & (1u64 << bv_idx)) != 0 {
                            accum |= self.expr_thm_deps(a, vars);
                        }
                        bv_idx += 1;
                    } else {
                        accum |= self.expr_thm_deps(a, vars);
                    }
                }
                accum
            }
        }
    }

    /// Exact `Def`-mode `FV(e)` bitmask matching `verifier.c` L439-462 (`mode == Def`).
    fn expr_def_fv(&self, e: &KExpr, vars: &[LocalVarInfo]) -> u64 {
        match e {
            KExpr::Var(i) => vars[*i as usize].deps,
            KExpr::Dummy(_, _) => 0,
            KExpr::App(tid, args) => {
                let td = &self.terms[*tid as usize];
                let mut bv_fvs: Vec<u64> = Vec::new();
                let mut accum = 0u64;
                for (a, b) in args.iter().zip(td.args.iter()) {
                    let mut deps = self.expr_def_fv(a, vars);
                    if b.bound {
                        bv_fvs.push(deps);
                    } else {
                        for (j, &bfv) in bv_fvs.iter().enumerate() {
                            if (b.deps & (1u64 << j)) != 0 {
                                deps &= !bfv;
                            }
                        }
                        accum |= deps;
                    }
                }
                if td.ret_deps != 0 {
                    for (j, &bfv) in bv_fvs.iter().enumerate() {
                        if (td.ret_deps & (1u64 << j)) != 0 {
                            accum |= bfv;
                        }
                    }
                }
                accum
            }
        }
    }

    pub(crate) fn expr_sort(&self, e: &KExpr, vars: &[LocalVarInfo]) -> Sort {
        match e {
            KExpr::Var(i) => vars[*i as usize].sort,
            KExpr::Dummy(_, s) => *s,
            KExpr::App(tid, _) => self.terms[*tid as usize].ret_sort,
        }
    }

    pub(crate) fn is_bound_expr(&self, e: &KExpr, vars: &[LocalVarInfo]) -> bool {
        match e {
            KExpr::Var(i) => vars[*i as usize].bound,
            _ => false,
        }
    }

    pub(crate) fn subst_kexpr(e: &KExpr, args: &[KExpr], dummies: &[KExpr]) -> KExpr {
        match e {
            KExpr::Var(i) => args[*i as usize].clone(),
            KExpr::Dummy(i, _) => dummies[*i as usize].clone(),
            KExpr::App(tid, sub) => {
                KExpr::App(*tid, sub.iter().map(|a| Self::subst_kexpr(a, args, dummies)).collect())
            }
        }
    }

    /// Match a pattern `KExpr` (with `Var` indices `0..slots.len()`) against a concrete `KExpr`.
    pub(crate) fn match_pattern(pat: &KExpr, target: &KExpr, slots: &mut [Option<KExpr>]) -> bool {
        match pat {
            KExpr::Var(i) => {
                let idx = *i as usize;
                match &slots[idx] {
                    Some(prev) => prev == target,
                    None => {
                        slots[idx] = Some(target.clone());
                        true
                    }
                }
            }
            KExpr::Dummy(_, _) => false,
            KExpr::App(tid, pargs) => match target {
                KExpr::App(ttid, targs) if tid == ttid && pargs.len() == targs.len() => pargs
                    .iter()
                    .zip(targs.iter())
                    .all(|(p, t)| Self::match_pattern(p, t, slots)),
                _ => false,
            },
        }
    }

    /// Match `def` body (which contains `Var` for args and `Dummy(i)` for dummies) against `target`
    /// to infer exact dummy bound-variable assignments.
    fn match_def_dummies(
        body: &KExpr,
        def_args: &[KExpr],
        target: &KExpr,
        dum_slots: &mut [Option<KExpr>],
    ) {
        match body {
            KExpr::Var(_) => {}
            KExpr::Dummy(di, _) => {
                let idx = *di as usize;
                if dum_slots[idx].is_none() {
                    if let KExpr::Var(_) = target {
                        dum_slots[idx] = Some(target.clone());
                    }
                }
            }
            KExpr::App(tid, bargs) => {
                if let KExpr::App(ttid, targs) = target {
                    if tid == ttid && bargs.len() == targs.len() {
                        for (b, t) in bargs.iter().zip(targs.iter()) {
                            Self::match_def_dummies(b, def_args, t, dum_slots);
                        }
                    }
                }
            }
        }
    }

    /// Synthesize a definitional conversion proof `lhs =?= rhs` (`Conv/Unfold/Cong/Refl/Symm`).
    pub(crate) fn solve_conv(
        &self,
        lhs: &KExpr,
        rhs: &KExpr,
        vars: &mut Vec<LocalVarInfo>,
        next_bv: &mut u32,
        depth: usize,
    ) -> Result<KConv, String> {
        if lhs == rhs {
            return Ok(KConv::Refl);
        }
        if depth > 64 {
            return Err("conv: exceeded definitional unfolding depth limit (64)".into());
        }
        // Same head: try congruence first (rolling back fresh conv vars if sub-conv fails, so
        // defs that drop an argument can still fall back to unfolding!)
        if let (KExpr::App(t1, a1), KExpr::App(t2, a2)) = (lhs, rhs) {
            if t1 == t2 && a1.len() == a2.len() {
                let saved_vars = vars.len();
                let saved_bv = *next_bv;
                let mut subs = Vec::with_capacity(a1.len());
                let mut ok = true;
                for (x, y) in a1.iter().zip(a2.iter()) {
                    match self.solve_conv(x, y, vars, next_bv, depth + 1) {
                        Ok(sc) => subs.push(sc),
                        Err(_) => {
                            ok = false;
                            break;
                        }
                    }
                }
                if ok {
                    return Ok(KConv::Cong(subs));
                }
                vars.truncate(saved_vars);
                *next_bv = saved_bv;
            }
        }
        // Try unfolding LHS if it is a `def`
        if let KExpr::App(tid, args) = lhs {
            if let Some((dum_names, body)) = &self.terms[*tid as usize].def_body {
                let saved_vars = vars.len();
                let saved_bv = *next_bv;
                if let Ok(unfolded) = self.instantiate_def_for_unfold(args, dum_names, body, rhs, vars, next_bv) {
                    if let Ok(rest) = self.solve_conv(&unfolded, rhs, vars, next_bv, depth + 1) {
                        return Ok(KConv::Unfold { unfolded, rest: Box::new(rest) });
                    }
                }
                vars.truncate(saved_vars);
                *next_bv = saved_bv;
            }
        }
        // Try unfolding RHS via `Symm`
        if let KExpr::App(tid, args) = rhs {
            if let Some((dum_names, body)) = &self.terms[*tid as usize].def_body {
                let saved_vars = vars.len();
                let saved_bv = *next_bv;
                if let Ok(unfolded) = self.instantiate_def_for_unfold(args, dum_names, body, lhs, vars, next_bv) {
                    if let Ok(rest) = self.solve_conv(&unfolded, lhs, vars, next_bv, depth + 1) {
                        return Ok(KConv::Symm(Box::new(KConv::Unfold { unfolded, rest: Box::new(rest) })));
                    }
                }
                vars.truncate(saved_vars);
                *next_bv = saved_bv;
            }
        }
        Err("conv: expressions are not definitionally equal".into())
    }

    fn instantiate_def_for_unfold(
        &self,
        def_args: &[KExpr],
        dum_names: &[String],
        body: &KExpr,
        hint_other: &KExpr,
        vars: &mut Vec<LocalVarInfo>,
        next_bv: &mut u32,
    ) -> Result<KExpr, String> {
        let mut dum_slots: Vec<Option<KExpr>> = vec![None; dum_names.len()];
        Self::match_def_dummies(body, def_args, hint_other, &mut dum_slots);

        // Compute `V(args)` so every chosen dummy variable satisfies `V(e) ∩ V(d) = ∅` (MMB `UDummy` invariant!)
        let mut forbidden_mask = def_args
            .iter()
            .fold(0u64, |acc, a| acc | self.expr_thm_deps(a, vars));

        let mut chosen = Vec::with_capacity(dum_names.len());
        for (i, dnm) in dum_names.iter().enumerate() {
            let valid_hint = match &dum_slots[i] {
                Some(KExpr::Var(vi)) => {
                    let info = &vars[*vi as usize];
                    info.sort == Sort::Set && info.bound && (info.deps & forbidden_mask) == 0
                }
                _ => false,
            };
            let expr = if valid_hint {
                let e = dum_slots[i].clone().unwrap();
                forbidden_mask |= self.expr_thm_deps(&e, vars);
                e
            } else {
                // Allocate fresh proof-local dummy bound variable
                if (*next_bv as usize) >= MAX_BOUND_VARS {
                    return Err("exceeded MMB limit of 55 bound variables during conv unfold".into());
                }
                let bit = *next_bv;
                *next_bv += 1;
                let vid = vars.len() as u32;
                let mask = 1u64 << bit;
                vars.push(LocalVarInfo {
                    sort: Sort::Set,
                    bound: true,
                    deps: mask,
                    name: format!("_conv_{}_{}", dnm, vid),
                });
                forbidden_mask |= mask;
                KExpr::Var(vid)
            };
            chosen.push(expr);
        }
        Ok(Self::subst_kexpr(body, def_args, &chosen))
    }

    fn check_binders(
        &self,
        params: &[ast::Param],
        allow_dummies: bool,
    ) -> Result<(Vec<Binder>, Vec<String>, BTreeMap<String, u32>, BTreeMap<String, u32>, Vec<LocalVarInfo>, u32), String> {
        let mut binders = Vec::new();
        let mut dummies = Vec::new();
        let mut var_map: BTreeMap<String, u32> = BTreeMap::new();
        let mut dum_map: BTreeMap<String, u32> = BTreeMap::new();
        let mut bv_bit_by_name: BTreeMap<String, u32> = BTreeMap::new();
        let mut local_vars: Vec<LocalVarInfo> = Vec::new();
        let mut next_bv: u32 = 0;

        if params.len() > 256 {
            return Err(format!("exceeded maximum parameter count (256, got {})", params.len()));
        }
        for p in params {
            if Self::is_reserved_mm0_keyword(&p.name) {
                return Err(format!("{}:{}: parameter name '{}' is a reserved MM0 keyword", p.span.line, p.span.col, p.name));
            }
            if self.term_by_name.contains_key(&p.name) {
                return Err(format!(
                    "{}:{}: parameter name '{}' conflicts with existing term/def '{}' (would shadow it in MM0 formula syntax)",
                    p.span.line, p.span.col, p.name, p.name
                ));
            }
            if var_map.contains_key(&p.name) || dum_map.contains_key(&p.name) {
                return Err(format!("{}:{}: duplicate parameter '{}'", p.span.line, p.span.col, p.name));
            }
            match &p.kind {
                BinderKind::Bound => {
                    if p.sort != Sort::Set {
                        return Err(format!(
                            "{}:{}: bound variable '{}' must have sort 'set' (sort 'wff' is strict)",
                            p.span.line, p.span.col, p.name
                        ));
                    }
                    if (next_bv as usize) + dummies.len() >= MAX_BOUND_VARS {
                        return Err(format!("{}:{}: exceeded MMB limit of 55 bound/dummy variables", p.span.line, p.span.col));
                    }
                    let bit = next_bv;
                    next_bv += 1;
                    let idx = binders.len() as u32;
                    binders.push(Binder { name: p.name.clone(), sort: Sort::Set, bound: true, deps: 1u64 << bit });
                    var_map.insert(p.name.clone(), idx);
                    bv_bit_by_name.insert(p.name.clone(), bit);
                    local_vars.push(LocalVarInfo { sort: Sort::Set, bound: true, deps: 1u64 << bit, name: p.name.clone() });
                }
                BinderKind::Dummy => {
                    if !allow_dummies {
                        return Err(format!("{}:{}: dummy binder '.{}' is only allowed in 'def'", p.span.line, p.span.col, p.name));
                    }
                    if p.sort != Sort::Set {
                        return Err(format!("{}:{}: dummy variable '.{}' must have sort 'set'", p.span.line, p.span.col, p.name));
                    }
                    // G1-L1 fix: dummy vars do NOT occupy `next_bv` dependency slots of subsequent
                    // `{x: set}` binders (in MMB `load_args`, only `args` bound vars advance `g_next_bv`;
                    // dummies are allocated later via `CMD_PROOF_DUMMY`), though total bound + dummy
                    // count must still fit within `MAX_BOUND_VARS` (55).
                    if (next_bv as usize) + dummies.len() >= MAX_BOUND_VARS {
                        return Err(format!("{}:{}: exceeded MMB limit of 55 bound/dummy variables", p.span.line, p.span.col));
                    }
                    let didx = dummies.len() as u32;
                    dummies.push(p.name.clone());
                    dum_map.insert(p.name.clone(), didx);
                }
                BinderKind::Regular { deps } => {
                    let mut mask = 0u64;
                    for dep in deps {
                        let bit = *bv_bit_by_name.get(dep).ok_or_else(|| {
                            format!(
                                "{}:{}: dependency '{}' of '{}' is not a preceding bound variable",
                                p.span.line, p.span.col, dep, p.name
                            )
                        })?;
                        mask |= 1u64 << bit;
                    }
                    let idx = binders.len() as u32;
                    binders.push(Binder { name: p.name.clone(), sort: p.sort, bound: false, deps: mask });
                    var_map.insert(p.name.clone(), idx);
                    local_vars.push(LocalVarInfo { sort: p.sort, bound: false, deps: mask, name: p.name.clone() });
                }
            }
        }
        Ok((binders, dummies, var_map, dum_map, local_vars, next_bv))
    }

    pub(crate) fn elab_expr(
        &self,
        e: &ast::Expr,
        var_map: &BTreeMap<String, u32>,
        dum_map: &BTreeMap<String, u32>,
        vars: &[LocalVarInfo],
        allow_holes: bool,
    ) -> Result<Option<(KExpr, Sort, bool)>, String> {
        match e {
            ast::Expr::Hole(sp) => {
                if allow_holes {
                    Ok(None)
                } else {
                    Err(format!("{}:{}: wildcard '_' is not allowed here", sp.line, sp.col))
                }
            }
            ast::Expr::Var(nm, sp) => {
                if let Some(&vi) = var_map.get(nm) {
                    let info = &vars[vi as usize];
                    Ok(Some((KExpr::Var(vi), info.sort, info.bound)))
                } else if let Some(&di) = dum_map.get(nm) {
                    Ok(Some((KExpr::Dummy(di, Sort::Set), Sort::Set, true)))
                } else if let Some(&tid) = self.term_by_name.get(nm) {
                    let td = &self.terms[tid as usize];
                    if !td.args.is_empty() {
                        return Err(format!("{}:{}: '{}' expects {} argument(s)", sp.line, sp.col, nm, td.args.len()));
                    }
                    Ok(Some((KExpr::App(tid, vec![]), td.ret_sort, false)))
                } else {
                    Err(format!("{}:{}: unbound identifier '{}'", sp.line, sp.col, nm))
                }
            }
            ast::Expr::App { head, args, span } => {
                let &tid = self.term_by_name.get(head).ok_or_else(|| {
                    format!("{}:{}: unknown term/def '{}'", span.line, span.col, head)
                })?;
                let td = &self.terms[tid as usize];
                if args.len() != td.args.len() {
                    return Err(format!(
                        "{}:{}: '{}' expects {} argument(s), got {}",
                        span.line, span.col, head, td.args.len(), args.len()
                    ));
                }
                let mut kargs = Vec::with_capacity(args.len());
                for (i, a) in args.iter().enumerate() {
                    let Some((ka, ks, kb)) = self.elab_expr(a, var_map, dum_map, vars, false)? else {
                        return Err(format!("{}:{}: '_' cannot appear nested inside '{}'", span.line, span.col, head));
                    };
                    let expected = &td.args[i];
                    if ks != expected.sort {
                        return Err(format!(
                            "{}:{}: argument {} of '{}' expects sort {:?}, got {:?}",
                            span.line, span.col, i + 1, head, expected.sort, ks
                        ));
                    }
                    if expected.bound && !kb {
                        return Err(format!(
                            "{}:{}: argument {} of '{}' must be a bound variable",
                            span.line, span.col, i + 1, head
                        ));
                    }
                    kargs.push(ka);
                }
                Ok(Some((KExpr::App(tid, kargs), td.ret_sort, false)))
            }
        }
    }

    pub fn add_def(
        &mut self,
        name: String,
        params: &[ast::Param],
        ret_sort: Sort,
        body: &ast::Expr,
        span: Span,
    ) -> Result<(), String> {
        if Self::is_reserved_mm0_keyword(&name) {
            return Err(format!("{}:{}: def name '{}' is a reserved MM0 keyword", span.line, span.col, name));
        }
        if ret_sort == Sort::Set {
            return Err(format!(
                "{}:{}: def '{}' cannot return pure sort 'set' (use a conservative predicate returning 'wff')",
                span.line, span.col, name
            ));
        }
        if self.term_by_name.contains_key(&name) || self.thm_by_name.contains_key(&name) {
            return Err(format!("{}:{}: duplicate declaration '{}'", span.line, span.col, name));
        }
        let (binders, dummies, var_map, dum_map, vars, _next_bv) = self.check_binders(params, true)?;
        let (kbody, bsort, _) = self
            .elab_expr(body, &var_map, &dum_map, &vars, false)?
            .expect("no holes");
        if bsort != ret_sort {
            return Err(format!(
                "{}:{}: body of def '{}' has sort {:?}, expected {:?}",
                span.line, span.col, name, bsort, ret_sort
            ));
        }
        // Ensure every dummy variable is used and none escapes free from `def` body
        if !dummies.is_empty() {
            let mut used = vec![false; dummies.len()];
            let free_dums = self.check_def_dummies(&kbody, &mut used);
            for (i, dnm) in dummies.iter().enumerate() {
                if !used[i] {
                    return Err(format!(
                        "{}:{}: unused dummy variable '.{}' in def '{}'",
                        span.line, span.col, dnm, name
                    ));
                }
                if (free_dums & (1u64 << i)) != 0 {
                    return Err(format!(
                        "{}:{}: dummy variable '.{}' escapes free in body of def '{}'",
                        span.line, span.col, dnm, name
                    ));
                }
            }
        }
        // Compute exact return free-variable dependencies (`Def`-mode `FV(body)`) and strictly
        // require `ret_deps == 0` (also enforced in Oracle 2 `tools/audit_mmb_axioms.py` on the
        // MMB term table) to preserve `FV(e) ⊆ V_c(e)` against upstream `mm0-c @ d2ba6e7d`
        // `verifier.c` L446-462.
        let ret_deps = self.expr_def_fv(&kbody, &vars);
        if ret_deps != 0 {
            let mut escaping = Vec::new();
            let mut bv_idx = 0u32;
            for b in &binders {
                if b.bound {
                    if (ret_deps & (1u64 << bv_idx)) != 0 {
                        escaping.push(b.name.as_str());
                    }
                    bv_idx += 1;
                }
            }
            return Err(format!(
                "{}:{}: def '{}' has escaping free bound parameter(s) [{}] (non-zero ret_deps is forbidden; bind them with a quantifier in the body or declare them as regular '(x: set)' parameters)",
                span.line, span.col, name, escaping.join(", ")
            ));
        }
        let id = self.terms.len() as u32;
        self.terms.push(TermDecl {
            id,
            name: name.clone(),
            args: binders,
            ret_sort,
            ret_deps,
            def_body: Some((dummies, kbody)),
            is_base: false,
        });
        self.term_by_name.insert(name, id);
        self.post_base_order.push(DeclRef::Term(id));
        Ok(())
    }

    /// Allocate a fresh proof-local bound `set` variable (disjoint from all existing vars).
    pub(crate) fn alloc_fresh_bv(
        vars: &mut Vec<LocalVarInfo>,
        next_bv: &mut u32,
        name: String,
    ) -> Result<u32, String> {
        if (*next_bv as usize) >= MAX_BOUND_VARS {
            return Err("exceeded MMB limit of 55 bound variables".into());
        }
        let bit = *next_bv;
        *next_bv += 1;
        let vid = vars.len() as u32;
        vars.push(LocalVarInfo {
            sort: Sort::Set,
            bound: true,
            deps: 1u64 << bit,
            name,
        });
        Ok(vid)
    }

    /// Unfold a single `def` application once using fresh dummy variables disjoint from `forbidden_mask`
    /// (optionally preferring `hint_names` / `hint_exprs` for the dummy slots).
    pub(crate) fn unfold_def_once(
        &self,
        tid: u32,
        args: &[KExpr],
        forbidden_mask: u64,
        hint_dummies: &[Option<u32>],
        vars: &mut Vec<LocalVarInfo>,
        next_bv: &mut u32,
    ) -> Result<(KExpr, Vec<u32>), String> {
        let Some((dum_names, body)) = &self.terms[tid as usize].def_body else {
            return Err(format!("'{}' is a primitive term, not a def", self.terms[tid as usize].name));
        };
        let mut forb = forbidden_mask
            | args.iter().fold(0u64, |acc, a| acc | self.expr_thm_deps(a, vars));
        let mut chosen_exprs = Vec::with_capacity(dum_names.len());
        let mut chosen_vids = Vec::with_capacity(dum_names.len());
        for (i, dnm) in dum_names.iter().enumerate() {
            let preferred = hint_dummies.get(i).and_then(|x| *x);
            let vid = if let Some(v) = preferred {
                let info = &vars[v as usize];
                if info.sort == Sort::Set && info.bound && (info.deps & forb) == 0 {
                    forb |= info.deps;
                    v
                } else {
                    let nv = Self::alloc_fresh_bv(vars, next_bv, format!("_{}_{}", dnm, vars.len()))?;
                    forb |= vars[nv as usize].deps;
                    nv
                }
            } else {
                let nv = Self::alloc_fresh_bv(vars, next_bv, format!("_{}_{}", dnm, vars.len()))?;
                forb |= vars[nv as usize].deps;
                nv
            };
            chosen_vids.push(vid);
            chosen_exprs.push(KExpr::Var(vid));
        }
        Ok((Self::subst_kexpr(body, args, &chosen_exprs), chosen_vids))
    }

    /// Conservative `def_unique name <params>: wff := <body> by <witness_proof>;`
    /// Emits `def name` and `theorem <name>_eu` proving `exists! <last_regular_param>, name(params...)`,
    /// registering its exact verified axiom footprint in `registry.unique_defs`.
    pub fn add_def_unique(
        &mut self,
        name: String,
        params: &[ast::Param],
        body: &ast::Expr,
        witness_proof: &ast::ProofTerm,
        declared_budget: BudgetMask,
        span: Span,
    ) -> Result<(), String> {
        self.add_def_unique_recorded(name, params, body, witness_proof, declared_budget, span, None)
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn add_def_unique_recorded(
        &mut self,
        name: String,
        params: &[ast::Param],
        body: &ast::Expr,
        witness_proof: &ast::ProofTerm,
        declared_budget: BudgetMask,
        span: Span,
        recorder: Option<&mut GoalRecorder>,
    ) -> Result<(), String> {
        // Find the last regular `set` parameter (the uniquely characterized output)
        let last_reg_pos = params
            .iter()
            .rposition(|p| matches!(p.kind, BinderKind::Regular { .. }) && p.sort == Sort::Set)
            .ok_or_else(|| {
                format!(
                    "{}:{}: 'def_unique {}' requires at least one regular '(x: set)' parameter",
                    span.line, span.col, name
                )
            })?;
        for (i, p) in params.iter().enumerate() {
            if matches!(p.kind, BinderKind::Bound) {
                return Err(format!(
                    "{}:{}: 'def_unique {}' does not support bound parameter '{}' (use regular '(x: set)' or dummy '{{.d: set}}')",
                    span.line, span.col, name, p.name
                ));
            }
            if i == last_reg_pos {
                if let BinderKind::Regular { ref deps } = p.kind {
                    if !deps.is_empty() {
                        return Err(format!(
                            "{}:{}: output parameter '{}' of 'def_unique {}' cannot have bound dependencies",
                            span.line, span.col, p.name, name
                        ));
                    }
                }
            }
        }
        let eu_name = format!("{}_eu", name);
        if self.thm_by_name.contains_key(&eu_name) || self.term_by_name.contains_key(&eu_name) {
            return Err(format!("{}:{}: duplicate declaration '{}'", span.line, span.col, eu_name));
        }
        self.add_def(name.clone(), params, Sort::Wff, body, span)?;
        let def_id = self.term_by_name[&name];

        // Build `<name>_eu` parameters: all non-dummy params except `last_reg_pos` (all regular),
        // followed by bound `{out: set}` (renamed if needed — here `out_name` itself since it's distinct!)
        let out_name = params[last_reg_pos].name.clone();
        let mut eu_params: Vec<ast::Param> = Vec::new();
        let mut call_args: Vec<ast::Expr> = Vec::new();
        for (i, p) in params.iter().enumerate() {
            if matches!(p.kind, BinderKind::Dummy) {
                continue;
            }
            call_args.push(ast::Expr::Var(p.name.clone(), p.span));
            if i != last_reg_pos {
                eu_params.push(p.clone());
            }
        }
        eu_params.push(ast::Param {
            name: out_name.clone(),
            sort: Sort::Set,
            kind: BinderKind::Bound,
            span,
        });
        let eu_concl = ast::Expr::App {
            head: "weu".to_string(),
            args: vec![
                ast::Expr::Var(out_name, span),
                ast::Expr::App { head: name.clone(), args: call_args, span },
            ],
            span,
        };
        self.add_theorem_recorded(
            eu_name.clone(),
            &eu_params,
            &[],
            &eu_concl,
            witness_proof,
            declared_budget,
            false,
            span,
            recorder,
        )?;
        let eu_thm_id = self.thm_by_name[&eu_name];
        let axioms = self.thms[eu_thm_id as usize].actual_axioms;
        self.registry.register_unique_def(UniqueDefInfo {
            def_id,
            def_name: name,
            eu_thm_id,
            eu_thm_name: eu_name,
            axioms,
        });
        Ok(())
    }

    pub fn add_soft_type(&mut self, name: String, alias_of: Option<String>, span: Span) -> Result<(), String> {
        let target_name = alias_of.as_deref().unwrap_or(&name);
        let &tid = self.term_by_name.get(target_name).ok_or_else(|| {
            format!("{}:{}: soft_type references unknown def '{}'", span.line, span.col, target_name)
        })?;
        let td = &self.terms[tid as usize];
        if td.ret_sort != Sort::Wff || td.args.is_empty() || td.args.last().map_or(true, |b| b.bound || b.sort != Sort::Set) {
            return Err(format!(
                "{}:{}: soft_type '{}' must refer to a predicate ending in a regular '(x: set)' parameter and returning 'wff'",
                span.line, span.col, target_name
            ));
        }
        self.registry.register_soft_type(name, tid)
    }

    pub fn add_cluster(
        &mut self,
        kind: ClusterKind,
        label: Option<String>,
        sub_pred: Option<&str>,
        sup_pred: Option<&str>,
        thm_name: &str,
        active_budget: BudgetMask,
        span: Span,
    ) -> Result<(), String> {
        let mut reg = std::mem::take(&mut self.registry);
        let res = reg.register_cluster(self, kind, label, sub_pred, sup_pred, thm_name, active_budget, span);
        self.registry = reg;
        res
    }

    pub fn add_simp(&mut self, thm_name: &str, active_budget: BudgetMask, span: Span) -> Result<(), String> {
        let mut reg = std::mem::take(&mut self.registry);
        let res = reg.register_simp(self, thm_name, active_budget, span);
        self.registry = reg;
        res
    }

    pub fn set_induction_rule(&mut self, thm_name: &str, active_budget: BudgetMask, span: Span) -> Result<(), String> {
        let &tid = self.thm_by_name.get(thm_name).ok_or_else(|| {
            format!("{}:{}: induction_rule references unknown theorem '{}'", span.line, span.col, thm_name)
        })?;
        let thm = &self.thms[tid as usize];
        if !thm.actual_axioms.is_subset_of(active_budget) {
            let ex = thm.actual_axioms.diff(active_budget).axiom_names();
            return Err(format!(
                "{}:{}: cannot register induction_rule '{}' inside budget {} (uses disallowed axioms {:?})",
                span.line, span.col, thm_name, active_budget, ex
            ));
        }
        self.registry.default_ind_thm = Some(tid);
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    pub fn add_theorem(
        &mut self,
        name: String,
        params: &[ast::Param],
        hyps: &[ast::HypDecl],
        concl: &ast::Expr,
        proof: &ast::ProofTerm,
        declared_budget: BudgetMask,
        is_simp: bool,
        span: Span,
    ) -> Result<(), String> {
        self.add_theorem_recorded(name, params, hyps, concl, proof, declared_budget, is_simp, span, None)
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn add_theorem_recorded(
        &mut self,
        name: String,
        params: &[ast::Param],
        hyps: &[ast::HypDecl],
        concl: &ast::Expr,
        proof: &ast::ProofTerm,
        declared_budget: BudgetMask,
        is_simp: bool,
        span: Span,
        mut recorder: Option<&mut GoalRecorder>,
    ) -> Result<(), String> {
        if Self::is_reserved_mm0_keyword(&name) {
            return Err(format!("{}:{}: theorem name '{}' is a reserved MM0 keyword", span.line, span.col, name));
        }
        if self.thm_by_name.contains_key(&name) || self.term_by_name.contains_key(&name) {
            return Err(format!("{}:{}: duplicate declaration '{}'", span.line, span.col, name));
        }

        // Expand any registered soft-type binders `(n: Nat)` / `(f: Map(a, b))` in `hyps` into
        // regular `(n: set)` params + implicit hypotheses `(_st_n: Nat(n))`.
        let mut expanded_params: Vec<ast::Param> = params.to_vec();
        let mut expanded_hyps: Vec<ast::HypDecl> = Vec::with_capacity(hyps.len());
        let mut first_real_hyp_span: Option<Span> = None;
        let explicit_param_names: BTreeSet<String> = params.iter().map(|p| p.name.clone()).collect();
        for h in hyps {
            let soft_target: Option<(u32, Vec<ast::Expr>, Span)> = match &h.formula {
                ast::Expr::Var(nm, sp) if !explicit_param_names.contains(nm) => {
                    self.registry.soft_types.get(nm).copied().map(|tid| (tid, Vec::new(), *sp))
                }
                ast::Expr::App { head, args, span: sp } if !explicit_param_names.contains(head) => {
                    self.registry.soft_types.get(head).copied().and_then(|tid| {
                        // Only treat as soft-type binder if missing the trailing subject arg (`args.len() + 1 == td.args.len()`)
                        if args.len() + 1 == self.terms[tid as usize].args.len() {
                            Some((tid, args.clone(), *sp))
                        } else {
                            None
                        }
                    })
                }
                _ => None,
            };
            if let Some((tid, mut pred_args, psp)) = soft_target {
                let td_name = self.terms[tid as usize].name.clone();
                if pred_args.len() + 1 != self.terms[tid as usize].args.len() {
                    return Err(format!(
                        "{}:{}: soft type '{}' expects {} type parameter(s)",
                        psp.line, psp.col, td_name, self.terms[tid as usize].args.len().saturating_sub(1)
                    ));
                }
                expanded_params.push(ast::Param {
                    name: h.name.clone(),
                    sort: Sort::Set,
                    kind: BinderKind::Regular { deps: Vec::new() },
                    span: h.span,
                });
                pred_args.push(ast::Expr::Var(h.name.clone(), h.span));
                expanded_hyps.push(ast::HypDecl {
                    name: format!("_st_{}", h.name),
                    formula: ast::Expr::App { head: td_name, args: pred_args, span: psp },
                    span: h.span,
                });
            } else {
                if first_real_hyp_span.is_none() {
                    first_real_hyp_span = Some(h.span);
                }
                expanded_hyps.push(h.clone());
            }
        }
        if let Some(fh) = first_real_hyp_span {
            for p in params {
                if (p.span.line, p.span.col) > (fh.line, fh.col) {
                    return Err(format!(
                        "{}:{}: parameter binder '{}' must precede non-soft-type hypotheses",
                        p.span.line, p.span.col, p.name
                    ));
                }
            }
        }
        let params = &expanded_params;
        let hyps = &expanded_hyps;
        let (binders, _dummies, var_map, dum_map, mut vars, mut next_bv) = self.check_binders(params, false)?;
        let orig_var_count = vars.len() as u32;

        let mut khyps = Vec::with_capacity(hyps.len());
        let mut proof_env: BTreeMap<String, (ProofBinding, KExpr)> = BTreeMap::new();
        for (i, h) in hyps.iter().enumerate() {
            if proof_env.contains_key(&h.name) {
                return Err(format!("{}:{}: duplicate hypothesis '{}'", h.span.line, h.span.col, h.name));
            }
            let (kf, fs, _) = self
                .elab_expr(&h.formula, &var_map, &dum_map, &vars, false)?
                .expect("no holes");
            if fs != Sort::Wff {
                return Err(format!("{}:{}: hypothesis '{}' must have sort 'wff'", h.span.line, h.span.col, h.name));
            }
            proof_env.insert(h.name.clone(), (ProofBinding::Hyp(i as u32), kf.clone()));
            khyps.push((h.name.clone(), kf));
        }

        let (kconcl, cs, _) = self
            .elab_expr(concl, &var_map, &dum_map, &vars, false)?
            .expect("no holes");
        if cs != Sort::Wff {
            return Err(format!("{}:{}: conclusion of '{}' must have sort 'wff'", span.line, span.col, name));
        }

        let mut next_let_slot = 0u32;
        let mut used_calls: BTreeSet<u32> = BTreeSet::new();
        let mut all_checked_axioms = BudgetMask::EMPTY;
        let mut local_var_map = var_map.clone();

        if let Some(ref mut rec) = recorder {
            rec.set_theorem(&name);
        }
        let (mut kproof, proved) = self.elab_proof(
            proof,
            Some(&kconcl),
            &mut local_var_map,
            &mut vars,
            &mut next_bv,
            &proof_env,
            &mut next_let_slot,
            &mut used_calls,
            &mut all_checked_axioms,
            declared_budget,
            recorder.as_deref_mut(),
        )?;

        if proved != kconcl {
            // Try automatic definitional conversion if equal up to unfolding!
            match self.solve_conv(&kconcl, &proved, &mut vars, &mut next_bv, 0) {
                Ok(conv) => {
                    kproof = KProof::Conv {
                        target: kconcl.clone(),
                        subproof: Box::new(kproof),
                        conv,
                    };
                }
                Err(_) => {
                    return Err(format!(
                        "{}:{}: proof of '{}' does not match declared conclusion\n  expected: {}\n  got     : {}",
                        span.line,
                        span.col,
                        name,
                        self.fmt_kexpr(&kconcl, &vars),
                        self.fmt_kexpr(&proved, &vars),
                    ));
                }
            }
        }

        // Compute exact transitive axiom closure from used theorem/axiom calls
        let mut actual_axioms = BudgetMask::EMPTY;
        for &cid in &used_calls {
            actual_axioms = actual_axioms.union(self.thms[cid as usize].actual_axioms);
        }
        // Static anti-smuggling check: also check `all_checked_axioms` (covers dead `let` bindings!)
        let combined = actual_axioms.union(all_checked_axioms);
        let exceeded = combined.diff(declared_budget);
        if !exceeded.is_empty() {
            let culprits: Vec<String> = used_calls
                .iter()
                .filter(|&&cid| !self.thms[cid as usize].actual_axioms.is_subset_of(declared_budget))
                .map(|&cid| {
                    let t = &self.thms[cid as usize];
                    let ex = t.actual_axioms.diff(declared_budget).axiom_names();
                    format!("{} (+[{}])", t.name, ex.join(", "))
                })
                .collect();
            return Err(format!(
                "{}:{}: budget violation in theorem '{}': declared {}, exceeded axioms {:?}{}",
                span.line,
                span.col,
                name,
                declared_budget,
                exceeded.axiom_names(),
                if culprits.is_empty() {
                    String::new()
                } else {
                    format!(" via [{}]", culprits.join(", "))
                }
            ));
        }

        let fresh_count = (vars.len() as u32) - orig_var_count;
        let id = self.thms.len() as u32;
        self.thms.push(ThmDecl {
            id,
            name: name.clone(),
            args: binders,
            hyps: khyps,
            concl: kconcl,
            is_axiom: false,
            is_base: false,
            fresh_count,
            proof: Some(kproof),
            declared_budget,
            actual_axioms,
            direct_calls: used_calls.into_iter().collect(),
        });
        self.thm_by_name.insert(name.clone(), id);
        self.post_base_order.push(DeclRef::Thm(id));
        if is_simp {
            self.add_simp(&name, declared_budget, span)?;
        }
        Ok(())
    }

    /// Enforce `assert_budget thm_name <= allowed` statically AND tighten the theorem's
    /// declared budget mask so Oracle 2 (`audit_mmb_axioms.py`) independently verifies it too!
    pub fn check_assert_budget(
        &mut self,
        thm_name: &str,
        allowed: BudgetMask,
        span: Span,
    ) -> Result<(), String> {
        let &tid = self.thm_by_name.get(thm_name).ok_or_else(|| {
            format!("{}:{}: assert_budget references unknown theorem '{}'", span.line, span.col, thm_name)
        })?;
        let th = &mut self.thms[tid as usize];
        let exceeded = th.actual_axioms.diff(allowed);
        if !exceeded.is_empty() {
            return Err(format!(
                "{}:{}: assert_budget FAILED for '{}': uses {:?}, exceeds asserted budget {}",
                span.line,
                span.col,
                thm_name,
                exceeded.axiom_names(),
                allowed
            ));
        }
        if !th.is_base && !th.is_axiom {
            th.declared_budget = BudgetMask(th.declared_budget.0 & allowed.0);
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn elab_proof(
        &self,
        p: &ast::ProofTerm,
        expected: Option<&KExpr>,
        var_map: &mut BTreeMap<String, u32>,
        vars: &mut Vec<LocalVarInfo>,
        next_bv: &mut u32,
        proof_env: &BTreeMap<String, (ProofBinding, KExpr)>,
        next_let_slot: &mut u32,
        used_calls: &mut BTreeSet<u32>,
        all_checked_axioms: &mut BudgetMask,
        declared_budget: BudgetMask,
        mut recorder: Option<&mut GoalRecorder>,
    ) -> Result<(KProof, KExpr), String> {
        let empty_dum = BTreeMap::new();
        match p {
            ast::ProofTerm::HypRef(nm, sp) => {
                if let Some((binding, formula)) = proof_env.get(nm) {
                    let kp = match *binding {
                        ProofBinding::Hyp(i) => KProof::Hyp(i),
                        ProofBinding::Let(s) => KProof::LetRef(s),
                    };
                    Ok((kp, formula.clone()))
                } else if let Some(&tid) = self.thm_by_name.get(nm) {
                    // Allow bare zero-arg or fully-inferred theorem reference (e.g. `biid` or `ax_1`)
                    self.elab_apply(
                        tid,
                        nm,
                        &[],
                        &[],
                        *sp,
                        expected,
                        var_map,
                        vars,
                        next_bv,
                        proof_env,
                        next_let_slot,
                        used_calls,
                        all_checked_axioms,
                        declared_budget,
                        recorder.as_deref_mut(),
                    )
                } else {
                    Err(format!("{}:{}: unknown hypothesis or theorem '{}'", sp.line, sp.col, nm))
                }
            }
            ast::ProofTerm::Apply { name, expr_args, proof_args, span } => {
                let &tid = self.thm_by_name.get(name).ok_or_else(|| {
                    format!("{}:{}: unknown axiom/theorem '{}'", span.line, span.col, name)
                })?;
                self.elab_apply(
                    tid,
                    name,
                    expr_args,
                    proof_args,
                    *span,
                    expected,
                    var_map,
                    vars,
                    next_bv,
                    proof_env,
                    next_let_slot,
                    used_calls,
                    all_checked_axioms,
                    declared_budget,
                    recorder.as_deref_mut(),
                )
            }
            ast::ProofTerm::Conv { target, subproof, span } => {
                let (kt, ts, _) = self
                    .elab_expr(target, var_map, &empty_dum, vars, false)?
                    .expect("no holes");
                if ts != Sort::Wff {
                    return Err(format!("{}:{}: conv target must have sort 'wff'", span.line, span.col));
                }
                let (kp, proved) = self.elab_proof(
                    subproof,
                    None,
                    var_map,
                    vars,
                    next_bv,
                    proof_env,
                    next_let_slot,
                    used_calls,
                    all_checked_axioms,
                    declared_budget,
                    recorder.as_deref_mut(),
                )?;
                let conv = self
                    .solve_conv(&kt, &proved, vars, next_bv, 0)
                    .map_err(|e| format!("{}:{}: {}", span.line, span.col, e))?;
                Ok((KProof::Conv { target: kt.clone(), subproof: Box::new(kp), conv }, kt))
            }
            ast::ProofTerm::Let { name, ty, value, body, span } => {
                let exp_val = match ty {
                    Some(te) => {
                        let (ke, ks, _) = self
                            .elab_expr(te, var_map, &empty_dum, vars, false)?
                            .expect("no holes");
                        if ks != Sort::Wff {
                            return Err(format!("{}:{}: let annotation for '{}' must have sort 'wff'", span.line, span.col, name));
                        }
                        Some(ke)
                    }
                    None => None,
                };
                let (mut kval, mut vty) = self.elab_proof(
                    value,
                    exp_val.as_ref(),
                    var_map,
                    vars,
                    next_bv,
                    proof_env,
                    next_let_slot,
                    used_calls,
                    all_checked_axioms,
                    declared_budget,
                    recorder.as_deref_mut(),
                )?;
                if let Some(et) = exp_val {
                    if vty != et {
                        let conv = self.solve_conv(&et, &vty, vars, next_bv, 0).map_err(|_| {
                            format!(
                                "{}:{}: let '{}' proof does not match type annotation\n  expected: {}\n  got     : {}",
                                span.line,
                                span.col,
                                name,
                                self.fmt_kexpr(&et, vars),
                                self.fmt_kexpr(&vty, vars),
                            )
                        })?;
                        kval = KProof::Conv { target: et.clone(), subproof: Box::new(kval), conv };
                        vty = et;
                    }
                }
                let slot = *next_let_slot;
                *next_let_slot += 1;
                let mut inner_env = proof_env.clone();
                inner_env.insert(name.clone(), (ProofBinding::Let(slot), vty));
                let (kbody, bty) = self.elab_proof(
                    body,
                    expected,
                    var_map,
                    vars,
                    next_bv,
                    &inner_env,
                    next_let_slot,
                    used_calls,
                    all_checked_axioms,
                    declared_budget,
                    recorder.as_deref_mut(),
                )?;
                Ok((KProof::Let { slot, value: Box::new(kval), body: Box::new(kbody) }, bty))
            }
            ast::ProofTerm::Fresh { name, body, span } => {
                if var_map.contains_key(name) {
                    return Err(format!("{}:{}: fresh variable '{}' shadows existing variable", span.line, span.col, name));
                }
                if (*next_bv as usize) >= MAX_BOUND_VARS {
                    return Err(format!("{}:{}: exceeded MMB limit of 55 bound variables", span.line, span.col));
                }
                let bit = *next_bv;
                *next_bv += 1;
                let vid = vars.len() as u32;
                vars.push(LocalVarInfo {
                    sort: Sort::Set,
                    bound: true,
                    deps: 1u64 << bit,
                    name: name.clone(),
                });
                let mut inner_vmap = var_map.clone();
                inner_vmap.insert(name.clone(), vid);
                self.elab_proof(
                    body,
                    expected,
                    &mut inner_vmap,
                    vars,
                    next_bv,
                    proof_env,
                    next_let_slot,
                    used_calls,
                    all_checked_axioms,
                    declared_budget,
                    recorder.as_deref_mut(),
                )
            }
            ast::ProofTerm::By { tactics, span } => {
                let target = expected.ok_or_else(|| {
                    format!("{}:{}: 'by {{ ... }}' requires a known expected goal formula (add a type annotation or theorem conclusion)", span.line, span.col)
                })?;
                let kp = crate::tactic::run_tactic_block(
                    self,
                    tactics,
                    target,
                    *span,
                    var_map,
                    vars,
                    next_bv,
                    proof_env,
                    next_let_slot,
                    used_calls,
                    all_checked_axioms,
                    declared_budget,
                    recorder.as_deref_mut(),
                )?;
                Ok((kp, target.clone()))
            }
            ast::ProofTerm::Calc { steps, span } => {
                let (kp, ty) = crate::tactic::run_calc_standalone(
                    self,
                    steps,
                    *span,
                    var_map,
                    vars,
                    next_bv,
                    proof_env,
                    next_let_slot,
                    used_calls,
                    all_checked_axioms,
                    declared_budget,
                    recorder.as_deref_mut(),
                )?;
                Ok((kp, ty))
            }
            ast::ProofTerm::ByCluster(span) => {
                let target = expected.ok_or_else(|| {
                    format!("{}:{}: 'by_cluster' requires a known expected goal formula", span.line, span.col)
                })?;
                let kp = crate::tactic::solve_by_cluster_standalone(
                    self,
                    target,
                    *span,
                    vars,
                    next_bv,
                    proof_env,
                    used_calls,
                    all_checked_axioms,
                    declared_budget,
                )?;
                Ok((kp, target.clone()))
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn elab_apply(
        &self,
        tid: u32,
        name: &str,
        expr_args: &[ast::Expr],
        proof_args: &[ast::ProofTerm],
        span: Span,
        expected: Option<&KExpr>,
        var_map: &mut BTreeMap<String, u32>,
        vars: &mut Vec<LocalVarInfo>,
        next_bv: &mut u32,
        proof_env: &BTreeMap<String, (ProofBinding, KExpr)>,
        next_let_slot: &mut u32,
        used_calls: &mut BTreeSet<u32>,
        all_checked_axioms: &mut BudgetMask,
        declared_budget: BudgetMask,
        mut recorder: Option<&mut GoalRecorder>,
    ) -> Result<(KProof, KExpr), String> {
        let thm = self.thms[tid as usize].clone();
        if proof_args.len() != thm.hyps.len() {
            return Err(format!(
                "{}:{}: '{}' expects {} proof hypothesis argument(s), got {}",
                span.line, span.col, name, thm.hyps.len(), proof_args.len()
            ));
        }
        // Fail fast on budget violation if applying an over-budget axiom/theorem directly
        *all_checked_axioms = all_checked_axioms.union(thm.actual_axioms);
        if !thm.actual_axioms.is_subset_of(declared_budget) {
            let ex = thm.actual_axioms.diff(declared_budget).axiom_names();
            return Err(format!(
                "{}:{}: '{}' exceeds active budget {} (uses disallowed axioms {:?})",
                span.line, span.col, name, declared_budget, ex
            ));
        }

        let empty_dum = BTreeMap::new();
        let mut slots: Vec<Option<KExpr>> = vec![None; thm.args.len()];

        // Allow either 0 expr_args (full inference via `thm(; hyps)`) or exact `thm.args.len()` (with `_` holes)
        if !expr_args.is_empty() {
            if expr_args.len() != thm.args.len() {
                return Err(format!(
                    "{}:{}: '{}' expects {} expression argument(s) (or omit all with `;`), got {}",
                    span.line, span.col, name, thm.args.len(), expr_args.len()
                ));
            }
            for (i, ea) in expr_args.iter().enumerate() {
                if let Some((ke, _ks, _kb)) = self.elab_expr(ea, var_map, &empty_dum, vars, true)? {
                    slots[i] = Some(ke);
                }
            }
        }

        // First match expected conclusion (if given) to populate holes
        if let Some(exp) = expected {
            let mut trial = slots.clone();
            if Self::match_pattern(&thm.concl, exp, &mut trial) {
                slots = trial;
            }
        }

        // Elaborate each proof argument and match against hypothesis pattern
        let mut kproofs = Vec::with_capacity(proof_args.len());
        let mut htypes = Vec::with_capacity(proof_args.len());
        for (i, pa) in proof_args.iter().enumerate() {
            // If all vars in hypothesis pattern are already known, pass expected type!
            let hyp_pat = &thm.hyps[i].1;
            let hyp_exp = if Self::all_vars_bound(hyp_pat, &slots) {
                let concrete: Vec<KExpr> = slots.iter().map(|s| s.clone().unwrap_or(KExpr::Var(0))).collect();
                Some(Self::subst_kexpr(hyp_pat, &concrete, &[]))
            } else {
                None
            };
            let (kp, hty) = self.elab_proof(
                pa,
                hyp_exp.as_ref(),
                var_map,
                vars,
                next_bv,
                proof_env,
                next_let_slot,
                used_calls,
                all_checked_axioms,
                declared_budget,
                recorder.as_deref_mut(),
            )?;
            let mut trial = slots.clone();
            if Self::match_pattern(hyp_pat, &hty, &mut trial) {
                slots = trial;
            }
            kproofs.push(kp);
            htypes.push(hty);
        }

        // Ensure all expression argument slots are resolved
        let mut final_args = Vec::with_capacity(thm.args.len());
        for (i, slot) in slots.into_iter().enumerate() {
            let e = slot.ok_or_else(|| {
                format!(
                    "{}:{}: could not infer expression argument '{}' (#{}) of '{}'",
                    span.line, span.col, thm.args[i].name, i + 1, name
                )
            })?;
            final_args.push(e);
        }

        // Strictly verify sort, bound-variable, and MMB disjoint-variable (`FV`) constraints (`mmb.md` L294-303)!
        self.check_thm_args_valid(tid, &final_args, vars, span)?;

        // Verify each hypothesis proof matches substituted hypothesis (allowing automatic `conv`!)
        let mut checked_proofs = Vec::with_capacity(kproofs.len());
        for (i, (kp, hty)) in kproofs.into_iter().zip(htypes.into_iter()).enumerate() {
            let expected_h = Self::subst_kexpr(&thm.hyps[i].1, &final_args, &[]);
            if hty == expected_h {
                checked_proofs.push(kp);
            } else {
                let conv = self.solve_conv(&expected_h, &hty, vars, next_bv, 0).map_err(|_| {
                    format!(
                        "{}:{}: hypothesis #{} ('{}') of '{}' does not match\n  expected: {}\n  got     : {}",
                        span.line,
                        span.col,
                        i + 1,
                        thm.hyps[i].0,
                        name,
                        self.fmt_kexpr(&expected_h, vars),
                        self.fmt_kexpr(&hty, vars),
                    )
                })?;
                checked_proofs.push(KProof::Conv {
                    target: expected_h,
                    subproof: Box::new(kp),
                    conv,
                });
            }
        }

        let concl = Self::subst_kexpr(&thm.concl, &final_args, &[]);
        used_calls.insert(tid);
        Ok((
            KProof::Apply {
                thm_id: tid,
                expr_args: final_args,
                proof_args: checked_proofs,
                concl: concl.clone(),
            },
            concl,
        ))
    }

    pub(crate) fn check_thm_args_valid(
        &self,
        tid: u32,
        final_args: &[KExpr],
        vars: &[LocalVarInfo],
        span: Span,
    ) -> Result<(), String> {
        let thm = &self.thms[tid as usize];
        let name = &thm.name;
        if final_args.len() != thm.args.len() {
            return Err(format!(
                "{}:{}: '{}' expects {} expression argument(s), got {}",
                span.line, span.col, name, thm.args.len(), final_args.len()
            ));
        }
        let mut uheap_fvs: Vec<u64> = Vec::with_capacity(final_args.len());
        let mut bound_deps: Vec<u64> = Vec::new();
        for (i, (ei, binder)) in final_args.iter().zip(thm.args.iter()).enumerate() {
            let es = self.expr_sort(ei, vars);
            if es != binder.sort {
                return Err(format!(
                    "{}:{}: argument '{}' (#{}) of '{}' expects sort {:?}, got {:?}",
                    span.line, span.col, binder.name, i + 1, name, binder.sort, es
                ));
            }
            let fv = self.expr_thm_deps(ei, vars);
            if binder.bound {
                if !self.is_bound_expr(ei, vars) {
                    return Err(format!(
                        "{}:{}: argument '{}' (#{}) of '{}' must be a bound variable",
                        span.line, span.col, binder.name, i + 1, name
                    ));
                }
                for (j, &prev_fv) in uheap_fvs.iter().enumerate() {
                    if (prev_fv & fv) != 0 {
                        return Err(format!(
                            "{}:{}: disjoint variable violation in '{}': bound var '{}' overlaps argument #{}",
                            span.line, span.col, name, binder.name, j + 1
                        ));
                    }
                }
                bound_deps.push(fv);
            } else {
                for (j, &bv_fv) in bound_deps.iter().enumerate() {
                    if (binder.deps & (1u64 << j)) == 0 && (bv_fv & fv) != 0 {
                        return Err(format!(
                            "{}:{}: disjoint variable violation in '{}': argument '{}' cannot depend on bound var #{}",
                            span.line, span.col, name, binder.name, j + 1
                        ));
                    }
                }
            }
            uheap_fvs.push(fv);
        }
        Ok(())
    }

    /// Format a `KExpr` using declaration binder & dummy names (for LSP hover / signatures).
    pub fn fmt_kexpr_binders(&self, e: &KExpr, binders: &[Binder], dummies: &[String]) -> String {
        match e {
            KExpr::Var(i) => binders
                .get(*i as usize)
                .map(|b| b.name.clone())
                .unwrap_or_else(|| format!("v{}", i)),
            KExpr::Dummy(i, _) => dummies
                .get(*i as usize)
                .cloned()
                .unwrap_or_else(|| format!(".d{}", i)),
            KExpr::App(tid, args) => {
                let nm = &self.terms[*tid as usize].name;
                let f = |a: &KExpr| self.fmt_kexpr_binders(a, binders, dummies);
                match nm.as_str() {
                    "wi" => format!("({} -> {})", f(&args[0]), f(&args[1])),
                    "wn" => format!("~{}", f(&args[0])),
                    "wb" => format!("({} <-> {})", f(&args[0]), f(&args[1])),
                    "wa" => format!("({} /\\ {})", f(&args[0]), f(&args[1])),
                    "wo" => format!("({} \\/ {})", f(&args[0]), f(&args[1])),
                    "wal" => format!("(forall {}, {})", f(&args[0]), f(&args[1])),
                    "wex" => format!("(exists {}, {})", f(&args[0]), f(&args[1])),
                    "weu" => format!("(exists! {}, {})", f(&args[0]), f(&args[1])),
                    "weq" => format!("({} = {})", f(&args[0]), f(&args[1])),
                    "wel" => format!("({} in {})", f(&args[0]), f(&args[1])),
                    other if args.is_empty() => other.to_string(),
                    other => format!("{}({})", other, args.iter().map(f).collect::<Vec<_>>().join(", ")),
                }
            }
        }
    }

    pub(crate) fn fmt_kexpr(&self, e: &KExpr, vars: &[LocalVarInfo]) -> String {
        match e {
            KExpr::Var(i) => vars.get(*i as usize).map(|v| v.name.clone()).unwrap_or_else(|| format!("v{}", i)),
            KExpr::Dummy(i, _) => format!(".d{}", i),
            KExpr::App(tid, args) => {
                let nm = &self.terms[*tid as usize].name;
                let f = |a: &KExpr| self.fmt_kexpr(a, vars);
                match nm.as_str() {
                    "wi" => format!("({} -> {})", f(&args[0]), f(&args[1])),
                    "wn" => format!("~{}", f(&args[0])),
                    "wb" => format!("({} <-> {})", f(&args[0]), f(&args[1])),
                    "wa" => format!("({} /\\ {})", f(&args[0]), f(&args[1])),
                    "wo" => format!("({} \\/ {})", f(&args[0]), f(&args[1])),
                    "wal" => format!("(forall {}, {})", f(&args[0]), f(&args[1])),
                    "wex" => format!("(exists {}, {})", f(&args[0]), f(&args[1])),
                    "weu" => format!("(exists! {}, {})", f(&args[0]), f(&args[1])),
                    "weq" => format!("({} = {})", f(&args[0]), f(&args[1])),
                    "wel" => format!("({} in {})", f(&args[0]), f(&args[1])),
                    other if args.is_empty() => other.to_string(),
                    other => format!("{}({})", other, args.iter().map(f).collect::<Vec<_>>().join(", ")),
                }
            }
        }
    }

    pub(crate) fn all_vars_bound(e: &KExpr, slots: &[Option<KExpr>]) -> bool {
        match e {
            KExpr::Var(i) => slots[*i as usize].is_some(),
            KExpr::Dummy(_, _) => true,
            KExpr::App(_, args) => args.iter().all(|a| Self::all_vars_bound(a, slots)),
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum ProofBinding {
    Hyp(u32),
    Let(u32),
}
