//! Deterministic hash-consed MM0B v1 binary `.mmb` encoder (matching `vendor/mm0/mm0-c/verifier.c`).

use std::collections::BTreeMap;
use crate::env::{DeclRef, Env, KConv, KExpr, KProof, SORT_SET, SORT_WFF, TermDecl, ThmDecl};

const SORT_PURE: u8 = 1;
const SORT_STRICT: u8 = 2;
const SORT_PROVABLE: u8 = 4;

const CMD_END: u8 = 0x00;
const CMD_STMT_AXIOM: u8 = 0x02;
const CMD_STMT_SORT: u8 = 0x04;
const CMD_STMT_TERM_DEF: u8 = 0x05;
const CMD_STMT_THM: u8 = 0x06;

const CMD_PROOF_TERM: u8 = 0x10;
const CMD_PROOF_TERM_SAVE: u8 = 0x11;
const CMD_PROOF_REF: u8 = 0x12;
const CMD_PROOF_DUMMY: u8 = 0x13;
const CMD_PROOF_THM: u8 = 0x14;
const CMD_PROOF_HYP: u8 = 0x16;
const CMD_PROOF_CONV: u8 = 0x17;
const CMD_PROOF_REFL: u8 = 0x18;
const CMD_PROOF_SYMM: u8 = 0x19;
const CMD_PROOF_CONG: u8 = 0x1A;
const CMD_PROOF_UNFOLD: u8 = 0x1B;
const CMD_PROOF_SAVE: u8 = 0x1F;

const CMD_UNIFY_TERM: u8 = 0x30;
const CMD_UNIFY_REF: u8 = 0x32;
const CMD_UNIFY_DUMMY: u8 = 0x33;
const CMD_UNIFY_HYP: u8 = 0x36;

fn enc_cmd(out: &mut Vec<u8>, cmd: u8, data: u32) {
    if data == 0 {
        out.push(cmd);
    } else if data < 0x100 {
        out.push(cmd | 0x40);
        out.push(data as u8);
    } else if data < 0x10000 {
        out.push(cmd | 0x80);
        out.extend_from_slice(&(data as u16).to_le_bytes());
    } else {
        out.push(cmd | 0xC0);
        out.extend_from_slice(&data.to_le_bytes());
    }
}

fn enc_stmt(out: &mut Vec<u8>, cmd: u8, body: &[u8]) {
    for hdr_len in [1usize, 2, 3, 5] {
        let total = (hdr_len + body.len()) as u32;
        let mut hdr = Vec::with_capacity(5);
        enc_cmd(&mut hdr, cmd, total);
        if hdr.len() == hdr_len {
            out.extend_from_slice(&hdr);
            out.extend_from_slice(body);
            return;
        }
    }
    unreachable!("statement length encoding always converges")
}

fn emit_unify_expr(e: &KExpr, dum_map: &mut BTreeMap<u32, u32>, next_heap: &mut u32, out: &mut Vec<u8>) {
    match e {
        KExpr::Var(i) => enc_cmd(out, CMD_UNIFY_REF, *i),
        KExpr::Dummy(di, s) => {
            if let Some(&hid) = dum_map.get(di) {
                enc_cmd(out, CMD_UNIFY_REF, hid);
            } else {
                let hid = *next_heap;
                *next_heap += 1;
                dum_map.insert(*di, hid);
                let sid = match s {
                    crate::ast::Sort::Wff => SORT_WFF as u32,
                    crate::ast::Sort::Set => SORT_SET as u32,
                };
                enc_cmd(out, CMD_UNIFY_DUMMY, sid);
            }
        }
        KExpr::App(tid, args) => {
            enc_cmd(out, CMD_UNIFY_TERM, *tid);
            for a in args {
                emit_unify_expr(a, dum_map, next_heap, out);
            }
        }
    }
}

/// Hash-consing proof stream state for a single declaration (`Def`, `Axiom`, or `Thm`).
/// Guarantees O(1) pointer equality across all equal subterms (`TermSave` + `Ref`) and
/// zero leaked stack slots for `let` bindings and `fresh` dummy variables!
struct ProofEmitter {
    num_args: u32,
    next_heap: u32,
    /// `KExpr::Dummy(di)` (in `def`) -> heap slot
    def_dummies: BTreeMap<u32, u32>,
    /// Proof-local `fresh` var `vid >= num_args` -> heap slot (allocated lazily via `CMD_PROOF_DUMMY`)
    fresh_vars: BTreeMap<u32, u32>,
    /// Structural key of `KExpr::App` -> heap slot (allocated via `CMD_PROOF_TERM_SAVE`)
    expr_memo: BTreeMap<KExprKey, u32>,
    /// Theorem hypothesis `0..num_hyps` -> heap slot (created by `CMD_PROOF_HYP`)
    hyp_heap: Vec<u32>,
    /// `let` binding slot -> lazily stored proof heap slot (created on first use via `CMD_PROOF_SAVE`)
    let_heap: BTreeMap<u32, u32>,
    /// `let` binding slot -> `KProof` AST waiting for lazy emission
    let_values: BTreeMap<u32, KProof>,
    out: Vec<u8>,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum KExprKey {
    Var(u32),
    Dummy(u32),
    App(u32, Vec<KExprKey>),
}

impl KExprKey {
    fn of(e: &KExpr) -> Self {
        match e {
            KExpr::Var(i) => KExprKey::Var(*i),
            KExpr::Dummy(i, _) => KExprKey::Dummy(*i),
            KExpr::App(tid, args) => KExprKey::App(*tid, args.iter().map(Self::of).collect()),
        }
    }
}

impl ProofEmitter {
    fn new(num_args: u32) -> Self {
        Self {
            num_args,
            next_heap: num_args,
            def_dummies: BTreeMap::new(),
            fresh_vars: BTreeMap::new(),
            expr_memo: BTreeMap::new(),
            hyp_heap: Vec::new(),
            let_heap: BTreeMap::new(),
            let_values: BTreeMap::new(),
            out: Vec::new(),
        }
    }

    fn emit_expr(&mut self, e: &KExpr, hash_cons: bool) {
        match e {
            KExpr::Var(i) => {
                if *i < self.num_args {
                    enc_cmd(&mut self.out, CMD_PROOF_REF, *i);
                } else if let Some(&hid) = self.fresh_vars.get(i) {
                    enc_cmd(&mut self.out, CMD_PROOF_REF, hid);
                } else {
                    let hid = self.next_heap;
                    self.next_heap += 1;
                    self.fresh_vars.insert(*i, hid);
                    enc_cmd(&mut self.out, CMD_PROOF_DUMMY, SORT_SET as u32);
                }
            }
            KExpr::Dummy(di, s) => {
                if let Some(&hid) = self.def_dummies.get(di) {
                    enc_cmd(&mut self.out, CMD_PROOF_REF, hid);
                } else {
                    let hid = self.next_heap;
                    self.next_heap += 1;
                    self.def_dummies.insert(*di, hid);
                    let sid = match s {
                        crate::ast::Sort::Wff => SORT_WFF as u32,
                        crate::ast::Sort::Set => SORT_SET as u32,
                    };
                    enc_cmd(&mut self.out, CMD_PROOF_DUMMY, sid);
                }
            }
            KExpr::App(tid, args) => {
                if hash_cons {
                    let key = KExprKey::of(e);
                    if let Some(&hid) = self.expr_memo.get(&key) {
                        enc_cmd(&mut self.out, CMD_PROOF_REF, hid);
                        return;
                    }
                    for a in args {
                        self.emit_expr(a, true);
                    }
                    let hid = self.next_heap;
                    self.next_heap += 1;
                    self.expr_memo.insert(key, hid);
                    enc_cmd(&mut self.out, CMD_PROOF_TERM_SAVE, *tid);
                } else {
                    for a in args {
                        self.emit_expr(a, false);
                    }
                    enc_cmd(&mut self.out, CMD_PROOF_TERM, *tid);
                }
            }
        }
    }

    fn emit_conv(&mut self, c: &KConv) {
        match c {
            KConv::Refl => enc_cmd(&mut self.out, CMD_PROOF_REFL, 0),
            KConv::Symm(sub) => {
                enc_cmd(&mut self.out, CMD_PROOF_SYMM, 0);
                self.emit_conv(sub);
            }
            KConv::Cong(subs) => {
                enc_cmd(&mut self.out, CMD_PROOF_CONG, 0);
                for sub in subs {
                    self.emit_conv(sub);
                }
            }
            KConv::Unfold { unfolded, rest } => {
                self.emit_expr(unfolded, true);
                enc_cmd(&mut self.out, CMD_PROOF_UNFOLD, 0);
                self.emit_conv(rest);
            }
        }
    }

    fn emit_proof(&mut self, p: &KProof) {
        match p {
            KProof::Hyp(i) => {
                let hid = self.hyp_heap[*i as usize];
                enc_cmd(&mut self.out, CMD_PROOF_REF, hid);
            }
            KProof::Apply { thm_id, expr_args, proof_args, concl } => {
                for pa in proof_args {
                    self.emit_proof(pa);
                }
                for ea in expr_args {
                    self.emit_expr(ea, true);
                }
                self.emit_expr(concl, true);
                enc_cmd(&mut self.out, CMD_PROOF_THM, *thm_id);
            }
            KProof::Conv { target, subproof, conv } => {
                // `Conv: S, e1, |- e2 --> S, |- e1, e1 =?= e2`
                self.emit_expr(target, true);
                self.emit_proof(subproof);
                enc_cmd(&mut self.out, CMD_PROOF_CONV, 0);
                self.emit_conv(conv);
            }
            KProof::Let { slot, value, body } => {
                self.let_values.insert(*slot, (**value).clone());
                self.emit_proof(body);
            }
            KProof::LetRef(slot) => {
                if let Some(&hid) = self.let_heap.get(slot) {
                    enc_cmd(&mut self.out, CMD_PROOF_REF, hid);
                } else {
                    let val = self
                        .let_values
                        .get(slot)
                        .expect("let slot must exist")
                        .clone();
                    self.emit_proof(&val);
                    let hid = self.next_heap;
                    self.next_heap += 1;
                    self.let_heap.insert(*slot, hid);
                    enc_cmd(&mut self.out, CMD_PROOF_SAVE, 0);
                }
            }
        }
    }
}

/// Emit exact deterministic MM0B v1 `.mmb` bytes matching `emit_mm0(env)`.
pub fn emit_mmb(env: &Env) -> Vec<u8> {
    let sorts: [u8; 2] = [SORT_STRICT | SORT_PROVABLE, SORT_PURE];

    // Build exact declaration stream order matching `spec/zet_zfc.mm0` + `env.post_base_order`!
    // Base `spec/zet_zfc.mm0` declaration order:
    //   sort wff; term wi; term wn; ax_1..ax_mp (4); def wb, wa, wo (3);
    //   sort set; term wal; def wex; ax_gen..ax_5 (3); term weq, wel; def weu; ax_6..ax_12 (7);
    //   def wsub, wemp, wsing, wpair, wopair, wsucc, wpow_rel, winductive, wgroth (9);
    //   ax_ext..ax_tg (13).
    let mut proof_stmts = Vec::new();
    let emit_term_stmt = |td: &TermDecl, stmts: &mut Vec<u8>| {
        if let Some((_dums, body)) = &td.def_body {
            let mut pe = ProofEmitter::new(td.args.len() as u32);
            pe.emit_expr(body, false);
            enc_cmd(&mut pe.out, CMD_END, 0);
            enc_stmt(stmts, CMD_STMT_TERM_DEF, &pe.out);
        } else {
            enc_stmt(stmts, CMD_STMT_TERM_DEF, &[]);
        }
    };
    let emit_thm_stmt = |th: &ThmDecl, stmts: &mut Vec<u8>| {
        let mut pe = ProofEmitter::new(th.args.len() as u32);
        for (_hn, hf) in &th.hyps {
            pe.emit_expr(hf, true);
            let hid = pe.next_heap;
            pe.next_heap += 1;
            pe.hyp_heap.push(hid);
            enc_cmd(&mut pe.out, CMD_PROOF_HYP, 0);
        }
        if th.is_axiom {
            pe.emit_expr(&th.concl, true);
            enc_cmd(&mut pe.out, CMD_END, 0);
            enc_stmt(stmts, CMD_STMT_AXIOM, &pe.out);
        } else {
            let kp = th.proof.as_ref().expect("theorem must have proof");
            pe.emit_proof(kp);
            enc_cmd(&mut pe.out, CMD_END, 0);
            enc_stmt(stmts, CMD_STMT_THM, &pe.out);
        }
    };

    // Frozen base stream (exact lockstep order with `spec/zet_zfc.mm0`):
    enc_stmt(&mut proof_stmts, CMD_STMT_SORT, &[]); // wff
    emit_term_stmt(&env.terms[0], &mut proof_stmts); // wi
    emit_term_stmt(&env.terms[1], &mut proof_stmts); // wn
    for i in 0..4 { emit_thm_stmt(&env.thms[i], &mut proof_stmts); } // ax_1..ax_mp
    for i in 2..5 { emit_term_stmt(&env.terms[i], &mut proof_stmts); } // wb, wa, wo
    enc_stmt(&mut proof_stmts, CMD_STMT_SORT, &[]); // set
    emit_term_stmt(&env.terms[5], &mut proof_stmts); // wal
    emit_term_stmt(&env.terms[6], &mut proof_stmts); // wex
    for i in 4..7 { emit_thm_stmt(&env.thms[i], &mut proof_stmts); } // ax_gen, ax_4, ax_5
    emit_term_stmt(&env.terms[7], &mut proof_stmts); // weq
    emit_term_stmt(&env.terms[8], &mut proof_stmts); // wel
    emit_term_stmt(&env.terms[9], &mut proof_stmts); // weu
    for i in 7..14 { emit_thm_stmt(&env.thms[i], &mut proof_stmts); } // ax_6..ax_12
    for i in 10..19 { emit_term_stmt(&env.terms[i], &mut proof_stmts); } // wsub..wgroth
    for i in 14..27 { emit_thm_stmt(&env.thms[i], &mut proof_stmts); } // ax_ext..ax_tg

    // Post-base user defs & theorems in exact declaration order!
    for &dref in &env.post_base_order {
        match dref {
            DeclRef::Term(tid) => emit_term_stmt(&env.terms[tid as usize], &mut proof_stmts),
            DeclRef::Thm(thid) => emit_thm_stmt(&env.thms[thid as usize], &mut proof_stmts),
        }
    }
    enc_cmd(&mut proof_stmts, CMD_END, 0);

    // Assemble MM0B v1 binary layout
    let mut out: Vec<u8> = Vec::new();
    out.resize(40, 0);
    out.extend_from_slice(&sorts);
    while out.len() % 8 != 0 { out.push(0); }

    let p_terms = out.len() as u32;
    out.resize(out.len() + env.terms.len() * 8, 0);
    while out.len() % 8 != 0 { out.push(0); }

    let p_thms = out.len() as u32;
    out.resize(out.len() + env.thms.len() * 8, 0);
    while out.len() % 8 != 0 { out.push(0); }

    // Write term data entries (8-byte aligned)
    for (idx, td) in env.terms.iter().enumerate() {
        while out.len() % 8 != 0 { out.push(0); }
        let pdata = out.len() as u32;
        for b in &td.args {
            out.extend_from_slice(&b.to_mmb_u64().to_le_bytes());
        }
        let rsort_id = match td.ret_sort {
            crate::ast::Sort::Wff => SORT_WFF,
            crate::ast::Sort::Set => SORT_SET,
        };
        let ret_u64 = ((rsort_id as u64 & 0x7F) << 56) | (td.ret_deps & ((1u64 << 55) - 1));
        out.extend_from_slice(&ret_u64.to_le_bytes());
        let is_def = td.def_body.is_some();
        if let Some((_dums, body)) = &td.def_body {
            let mut nh = td.args.len() as u32;
            let mut dmap = BTreeMap::new();
            emit_unify_expr(body, &mut dmap, &mut nh, &mut out);
            enc_cmd(&mut out, CMD_END, 0);
        }
        let off = p_terms as usize + idx * 8;
        let sort_byte = (rsort_id & 0x7F) | if is_def { 0x80 } else { 0 };
        out[off..off + 2].copy_from_slice(&(td.args.len() as u16).to_le_bytes());
        out[off + 2] = sort_byte;
        out[off + 3] = 0;
        out[off + 4..off + 8].copy_from_slice(&pdata.to_le_bytes());
    }

    // Write theorem data entries (8-byte aligned)
    for (idx, th) in env.thms.iter().enumerate() {
        while out.len() % 8 != 0 { out.push(0); }
        let pdata = out.len() as u32;
        for b in &th.args {
            out.extend_from_slice(&b.to_mmb_u64().to_le_bytes());
        }
        let mut nh = th.args.len() as u32;
        let mut dmap = BTreeMap::new();
        emit_unify_expr(&th.concl, &mut dmap, &mut nh, &mut out);
        for (_hn, hf) in th.hyps.iter().rev() {
            enc_cmd(&mut out, CMD_UNIFY_HYP, 0);
            emit_unify_expr(hf, &mut dmap, &mut nh, &mut out);
        }
        enc_cmd(&mut out, CMD_END, 0);
        let off = p_thms as usize + idx * 8;
        out[off..off + 2].copy_from_slice(&(th.args.len() as u16).to_le_bytes());
        out[off + 2..off + 4].copy_from_slice(&0u16.to_le_bytes());
        out[off + 4..off + 8].copy_from_slice(&pdata.to_le_bytes());
    }

    while out.len() % 8 != 0 { out.push(0); }
    let p_proof = out.len() as u32;
    out.extend_from_slice(&proof_stmts);
    // Required >= 4 trailing padding bytes after final CMD_END
    out.extend_from_slice(&[0u8; 8]);

    // Write 40-byte header
    out[0..4].copy_from_slice(b"MM0B");
    out[4] = 1; // version
    out[5] = sorts.len() as u8;
    out[6..8].copy_from_slice(&0u16.to_le_bytes());
    out[8..12].copy_from_slice(&(env.terms.len() as u32).to_le_bytes());
    out[12..16].copy_from_slice(&(env.thms.len() as u32).to_le_bytes());
    out[16..20].copy_from_slice(&p_terms.to_le_bytes());
    out[20..24].copy_from_slice(&p_thms.to_le_bytes());
    out[24..28].copy_from_slice(&p_proof.to_le_bytes());
    out[28..32].copy_from_slice(&0u32.to_le_bytes());
    out[32..40].copy_from_slice(&0u64.to_le_bytes());

    out
}
