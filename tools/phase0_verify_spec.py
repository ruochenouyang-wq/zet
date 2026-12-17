#!/usr/bin/env python3
"""
Phase 0 Empirical Spec & Dual-Oracle Verification Script for Zet.

Compiles `spec/zet_zfc.mm0` (27 axioms = 14 FOL + 13 Set) + 2 real theorems (`p0_id_wff` in FOL
and `p0_emp_exists` in BST) directly to an MM0B v1 `.mmb` binary file, then runs a 10-check
positive + red-team regression suite covering:
  1. Determinism (bit-for-bit identical SHA-256).
  2. Oracle 1 (`tools/mm0-c`) accepts full 27-axiom spec/zet_zfc.mm0 + 2 proofs (exit 0).
  3. Oracle 2 (`tools/audit_mmb_axioms.py`) verifies frozen prefix, exact binary axiom closures & budgets.
  4. Negative: injected `Sorry` (0x20) rejected by BOTH `mm0-c` and `audit_mmb_axioms.py`.
  5. Negative: over-budget `ax_emp` inside `FOL` rejected by Oracle 2.
  6. Negative (`G0-H1`/`HIGH-2`): forged `axiom ax_1 (ph: wff): $ ph $;` & tampered `def wgroth` rejected.
  7. Negative (`G0-H2a`/`HIGH-1`): `def sneak (theorem thm_smuggle: wff)` + `$--$` parser-desync blocked!
  8. Negative (`G0-H2c`/`MEDIUM-2`): partial manifest, typo axiom name, and malformed JSON rejected cleanly.
  9. Negative (`G0-H2b`/`HIGH-3`): malformed MMB frames (hidden sort bytes, unknown opcode, NUL byte) rejected.
 10. Monotonicity (`G0-H3`/`MEDIUM-1`): strict chain `FOL ⊂ BST ⊂ Z ⊂ Z_Reg ⊂ ZF ⊂ ZFC ⊂ Inacc1 ⊂ Inacc2 ⊂ TG`.
"""

import hashlib
import json
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SPEC_MM0 = ROOT / "spec" / "zet_zfc.mm0"
MM0_C = ROOT / "tools" / "mm0-c"
AUDITOR = ROOT / "tools" / "audit_mmb_axioms.py"

SORT_PURE = 1
SORT_STRICT = 2
SORT_PROVABLE = 4

CMD_END = 0x00
CMD_STMT_AXIOM = 0x02
CMD_STMT_SORT = 0x04
CMD_STMT_TERM_DEF = 0x05
CMD_STMT_THM = 0x06

CMD_PROOF_TERM = 0x10
CMD_PROOF_TERM_SAVE = 0x11
CMD_PROOF_REF = 0x12
CMD_PROOF_DUMMY = 0x13
CMD_PROOF_THM = 0x14
CMD_PROOF_HYP = 0x16
CMD_PROOF_SORRY = 0x20

CMD_UNIFY_TERM = 0x30
CMD_UNIFY_REF = 0x32
CMD_UNIFY_DUMMY = 0x33
CMD_UNIFY_HYP = 0x36


def enc_cmd(cmd: int, data: int = 0) -> bytes:
    if data == 0:
        return bytes([cmd])
    elif data < 0x100:
        return struct.pack("<BB", cmd | 0x40, data)
    elif data < 0x10000:
        return struct.pack("<BH", cmd | 0x80, data)
    else:
        return struct.pack("<BI", cmd | 0xC0, data)


def enc_stmt(cmd: int, body: bytes) -> bytes:
    """Encode statement `(cmd, total_len) + body` with self-consistent variable-length header."""
    for hdr_len in (1, 2, 3, 5):
        total = hdr_len + len(body)
        hdr = enc_cmd(cmd, total)
        if len(hdr) == hdr_len:
            return hdr + body
    raise RuntimeError("Failed to encode statement length")


def arg_u64(sort_id: int, bound: bool = False, deps: int = 0) -> int:
    v = (sort_id & 0x7F) << 56
    if bound:
        v |= 1 << 63
    v |= deps & ((1 << 55) - 1)
    return v


# S-expression helpers for building both Unify (prefix) and Proof (postfix) streams
class Var:
    def __init__(self, idx: int):
        self.idx = idx


class Dum:
    def __init__(self, name: str, sort_id: int):
        self.name = name
        self.sort_id = sort_id


class App:
    def __init__(self, tid: int, args: list):
        self.tid = tid
        self.args = args


def emit_unify_expr(e, dum_map: dict, next_heap: list[int], out: bytearray):
    if isinstance(e, Var):
        out += enc_cmd(CMD_UNIFY_REF, e.idx)
    elif isinstance(e, Dum):
        if e.name not in dum_map:
            dum_map[e.name] = next_heap[0]
            next_heap[0] += 1
            out += enc_cmd(CMD_UNIFY_DUMMY, e.sort_id)
        else:
            out += enc_cmd(CMD_UNIFY_REF, dum_map[e.name])
    elif isinstance(e, App):
        out += enc_cmd(CMD_UNIFY_TERM, e.tid)
        for a in e.args:
            emit_unify_expr(a, dum_map, next_heap, out)
    else:
        raise TypeError(e)


def emit_proof_expr(e, dum_map: dict, next_heap: list[int], out: bytearray, memo: dict | None = None):
    if isinstance(e, Var):
        out += enc_cmd(CMD_PROOF_REF, e.idx)
    elif isinstance(e, Dum):
        if e.name not in dum_map:
            dum_map[e.name] = next_heap[0]
            next_heap[0] += 1
            out += enc_cmd(CMD_PROOF_DUMMY, e.sort_id)
        else:
            out += enc_cmd(CMD_PROOF_REF, dum_map[e.name])
    elif isinstance(e, App):
        key = expr_key(e) if memo is not None else None
        if memo is not None and key in memo:
            out += enc_cmd(CMD_PROOF_REF, memo[key])
            return
        for a in e.args:
            emit_proof_expr(a, dum_map, next_heap, out, memo)
        if memo is not None:
            memo[key] = next_heap[0]
            next_heap[0] += 1
            out += enc_cmd(CMD_PROOF_TERM_SAVE, e.tid)
        else:
            out += enc_cmd(CMD_PROOF_TERM, e.tid)
    else:
        raise TypeError(e)


def expr_key(e):
    if isinstance(e, Var):
        return ("V", e.idx)
    elif isinstance(e, Dum):
        return ("D", e.name, e.sort_id)
    elif isinstance(e, App):
        return ("A", e.tid, tuple(expr_key(a) for a in e.args))
    raise TypeError(e)


def build_zet_phase0_mmb(inject_sorry: bool = False) -> bytes:
    """Build exact MM0B v1 binary matching spec/zet_zfc.mm0 + 2 Phase 0 test theorems."""
    sorts = []
    terms = []  # (num_args, ret_sort, is_def, args_u64, ret_u64, unify_bytes)
    thms = []   # (num_args, args_u64, unify_bytes)
    proof_stmts = bytearray()

    def add_sort(flags: int) -> int:
        sid = len(sorts)
        sorts.append(flags)
        proof_stmts.extend(enc_stmt(CMD_STMT_SORT, b""))
        return sid

    def add_term(args_spec: list[int], ret_sort: int) -> int:
        tid = len(terms)
        terms.append((len(args_spec), ret_sort, False, args_spec, arg_u64(ret_sort), b""))
        proof_stmts.extend(enc_stmt(CMD_STMT_TERM_DEF, b""))
        return tid

    def add_def(args_spec: list[int], ret_sort: int, body_expr, ret_deps: int = 0) -> int:
        tid = len(terms)
        ubuf = bytearray()
        emit_unify_expr(body_expr, {}, [len(args_spec)], ubuf)
        ubuf += enc_cmd(CMD_END)
        terms.append((len(args_spec), ret_sort, True, args_spec, arg_u64(ret_sort, False, ret_deps), bytes(ubuf)))
        pbuf = bytearray()
        emit_proof_expr(body_expr, {}, [len(args_spec)], pbuf)
        pbuf += enc_cmd(CMD_END)
        proof_stmts.extend(enc_stmt(CMD_STMT_TERM_DEF, bytes(pbuf)))
        return tid

    def add_axiom(args_spec: list[int], hyps: list, concl) -> int:
        thid = len(thms)
        # Unify stream: concl, UHyp, h_n, ..., UHyp, h_1, END
        ubuf = bytearray()
        nh = [len(args_spec)]
        emit_unify_expr(concl, {}, nh, ubuf)
        for h in reversed(hyps):
            ubuf += enc_cmd(CMD_UNIFY_HYP)
            emit_unify_expr(h, {}, nh, ubuf)
        ubuf += enc_cmd(CMD_END)
        thms.append((len(args_spec), args_spec, bytes(ubuf)))
        # Proof stream for axiom: emit each hyp + Hyp, then emit concl, then END
        pbuf = bytearray()
        pnh = [len(args_spec)]
        for h in hyps:
            emit_proof_expr(h, {}, pnh, pbuf)
            pbuf += enc_cmd(CMD_PROOF_HYP)
        emit_proof_expr(concl, {}, pnh, pbuf)
        pbuf += enc_cmd(CMD_END)
        proof_stmts.extend(enc_stmt(CMD_STMT_AXIOM, bytes(pbuf)))
        return thid

    def add_thm(args_spec: list[int], hyps: list, concl, proof_body: bytes) -> int:
        thid = len(thms)
        ubuf = bytearray()
        nh = [len(args_spec)]
        emit_unify_expr(concl, {}, nh, ubuf)
        for h in reversed(hyps):
            ubuf += enc_cmd(CMD_UNIFY_HYP)
            emit_unify_expr(h, {}, nh, ubuf)
        ubuf += enc_cmd(CMD_END)
        thms.append((len(args_spec), args_spec, bytes(ubuf)))
        proof_stmts.extend(enc_stmt(CMD_STMT_THM, proof_body + enc_cmd(CMD_END)))
        return thid

    # --- Sorts ---
    S_WFF = add_sort(SORT_STRICT | SORT_PROVABLE)

    # --- Propositional Logic ---
    T_WI = add_term([arg_u64(S_WFF), arg_u64(S_WFF)], S_WFF)
    T_WN = add_term([arg_u64(S_WFF)], S_WFF)

    wi = lambda a, b: App(T_WI, [a, b])
    wn = lambda a: App(T_WN, [a])

    AX_1 = add_axiom([arg_u64(S_WFF), arg_u64(S_WFF)], [], wi(Var(0), wi(Var(1), Var(0))))
    AX_2 = add_axiom(
        [arg_u64(S_WFF), arg_u64(S_WFF), arg_u64(S_WFF)], [],
        wi(wi(Var(0), wi(Var(1), Var(2))), wi(wi(Var(0), Var(1)), wi(Var(0), Var(2)))),
    )
    AX_3 = add_axiom(
        [arg_u64(S_WFF), arg_u64(S_WFF)], [],
        wi(wi(wn(Var(0)), wn(Var(1))), wi(Var(1), Var(0))),
    )
    AX_MP = add_axiom(
        [arg_u64(S_WFF), arg_u64(S_WFF)], [Var(0), wi(Var(0), Var(1))], Var(1)
    )

    T_WB = add_def(
        [arg_u64(S_WFF), arg_u64(S_WFF)], S_WFF,
        wn(wi(wi(Var(0), Var(1)), wn(wi(Var(1), Var(0))))),
    )
    T_WA = add_def([arg_u64(S_WFF), arg_u64(S_WFF)], S_WFF, wn(wi(Var(0), wn(Var(1)))))
    T_WO = add_def([arg_u64(S_WFF), arg_u64(S_WFF)], S_WFF, wi(wn(Var(0)), Var(1)))

    wb = lambda a, b: App(T_WB, [a, b])
    wa = lambda a, b: App(T_WA, [a, b])
    wo = lambda a, b: App(T_WO, [a, b])

    # --- First-Order Logic ---
    S_SET = add_sort(SORT_PURE)
    T_WAL = add_term([arg_u64(S_SET, True, 1 << 0), arg_u64(S_WFF, False, 1 << 0)], S_WFF)
    wal = lambda x, ph: App(T_WAL, [x, ph])

    T_WEX = add_def(
        [arg_u64(S_SET, True, 1 << 0), arg_u64(S_WFF, False, 1 << 0)], S_WFF,
        wn(wal(Var(0), wn(Var(1)))),
    )
    wex = lambda x, ph: App(T_WEX, [x, ph])

    AX_GEN = add_axiom(
        [arg_u64(S_SET, True, 1 << 0), arg_u64(S_WFF, False, 1 << 0)],
        [Var(1)], wal(Var(0), Var(1)),
    )
    AX_4 = add_axiom(
        [arg_u64(S_SET, True, 1 << 0), arg_u64(S_WFF, False, 1 << 0), arg_u64(S_WFF, False, 1 << 0)], [],
        wi(wal(Var(0), wi(Var(1), Var(2))), wi(wal(Var(0), Var(1)), wal(Var(0), Var(2)))),
    )
    AX_5 = add_axiom(
        [arg_u64(S_SET, True, 1 << 0), arg_u64(S_WFF, False, 0)], [],
        wi(Var(1), wal(Var(0), Var(1))),
    )

    T_WEQ = add_term([arg_u64(S_SET), arg_u64(S_SET)], S_WFF)
    T_WEL = add_term([arg_u64(S_SET), arg_u64(S_SET)], S_WFF)
    weq = lambda a, b: App(T_WEQ, [a, b])
    wel = lambda a, b: App(T_WEL, [a, b])

    # def weu {x .y: set} (ph: wff x): wff = $ E. y A. x (ph <-> x =s y) $;
    T_WEU = add_def(
        [arg_u64(S_SET, True, 1 << 0), arg_u64(S_WFF, False, 1 << 0)], S_WFF,
        wex(Dum("y", S_SET), wal(Var(0), wb(Var(1), weq(Var(0), Dum("y", S_SET))))),
    )
    weu = lambda x, ph: App(T_WEU, [x, ph])

    add_axiom([arg_u64(S_SET, True, 1 << 0), arg_u64(S_SET)], [], wex(Var(0), weq(Var(0), Var(1))))  # ax_6
    add_axiom([arg_u64(S_SET), arg_u64(S_SET), arg_u64(S_SET)], [], wi(weq(Var(0), Var(1)), wi(weq(Var(0), Var(2)), weq(Var(1), Var(2)))))  # ax_7
    add_axiom([arg_u64(S_SET), arg_u64(S_SET), arg_u64(S_SET)], [], wi(weq(Var(0), Var(1)), wi(wel(Var(0), Var(2)), wel(Var(1), Var(2)))))  # ax_8
    add_axiom([arg_u64(S_SET), arg_u64(S_SET), arg_u64(S_SET)], [], wi(weq(Var(0), Var(1)), wi(wel(Var(2), Var(0)), wel(Var(2), Var(1)))))  # ax_9
    add_axiom([arg_u64(S_SET, True, 1 << 0), arg_u64(S_WFF, False, 1 << 0)], [], wi(wn(wal(Var(0), Var(1))), wal(Var(0), wn(wal(Var(0), Var(1))))))  # ax_10
    add_axiom([arg_u64(S_SET, True, 1 << 0), arg_u64(S_SET, True, 1 << 1), arg_u64(S_WFF, False, 0b11)], [], wi(wal(Var(0), wal(Var(1), Var(2))), wal(Var(1), wal(Var(0), Var(2)))))  # ax_11
    add_axiom([arg_u64(S_SET, True, 1 << 0), arg_u64(S_SET), arg_u64(S_WFF, False, 1 << 0)], [], wi(weq(Var(0), Var(1)), wi(Var(2), wal(Var(0), wi(weq(Var(0), Var(1)), Var(2))))))  # ax_12

    # --- Conservative Helper Predicates ---
    dz = Dum("z", S_SET)
    T_WSUB = add_def([arg_u64(S_SET), arg_u64(S_SET)], S_WFF, wal(dz, wi(wel(dz, Var(0)), wel(dz, Var(1)))))
    wsub = lambda a, b: App(T_WSUB, [a, b])

    T_WEMP = add_def([arg_u64(S_SET)], S_WFF, wal(dz, wn(wel(dz, Var(0)))))
    wemp = lambda e: App(T_WEMP, [e])

    T_WSING = add_def([arg_u64(S_SET), arg_u64(S_SET)], S_WFF, wal(dz, wb(wel(dz, Var(1)), weq(dz, Var(0)))))
    wsing = lambda a, s: App(T_WSING, [a, s])

    T_WPAIR = add_def(
        [arg_u64(S_SET), arg_u64(S_SET), arg_u64(S_SET)], S_WFF,
        wal(dz, wb(wel(dz, Var(2)), wo(weq(dz, Var(0)), weq(dz, Var(1))))),
    )
    wpair = lambda a, b, p: App(T_WPAIR, [a, b, p])

    ds, dt = Dum("s", S_SET), Dum("t", S_SET)
    T_WOPAIR = add_def(
        [arg_u64(S_SET), arg_u64(S_SET), arg_u64(S_SET)], S_WFF,
        wex(ds, wex(dt, wa(wa(wsing(Var(0), ds), wpair(Var(0), Var(1), dt)), wpair(ds, dt, Var(2))))),
    )
    wopair = lambda a, b, p: App(T_WOPAIR, [a, b, p])

    T_WSUCC = add_def(
        [arg_u64(S_SET), arg_u64(S_SET)], S_WFF,
        wal(dz, wb(wel(dz, Var(1)), wo(wel(dz, Var(0)), weq(dz, Var(0))))),
    )
    wsucc = lambda a, b: App(T_WSUCC, [a, b])

    dy = Dum("y", S_SET)
    T_WPOW_REL = add_def(
        [arg_u64(S_SET), arg_u64(S_SET)], S_WFF,
        wal(dy, wb(wel(dy, Var(1)), wsub(dy, Var(0)))),
    )
    wpow_rel = lambda a, p: App(T_WPOW_REL, [a, p])

    T_WINDUCTIVE = add_def(
        [arg_u64(S_SET)], S_WFF,
        wa(
            wex(dy, wa(wel(dy, Var(0)), wemp(dy))),
            wal(dy, wi(wel(dy, Var(0)), wex(dz, wa(wel(dz, Var(0)), wsucc(dy, dz))))),
        ),
    )
    winductive = lambda x: App(T_WINDUCTIVE, [x])

    dx, di, df, dv, dp, dw = (
        Dum("x", S_SET), Dum("i", S_SET), Dum("f", S_SET),
        Dum("v", S_SET), Dum("p", S_SET), Dum("w", S_SET),
    )
    c1 = wal(dx, wi(wel(dx, Var(0)), wal(dy, wi(wel(dy, dx), wel(dy, Var(0))))))
    c2 = wal(dx, wi(wel(dx, Var(0)), wal(dy, wi(wel(dy, Var(0)), wex(dp, wa(wel(dp, Var(0)), wpair(dx, dy, dp)))))))
    c3 = wal(dx, wi(wel(dx, Var(0)), wex(dp, wa(wel(dp, Var(0)), wpow_rel(dx, dp)))))
    c4_hyp = wal(dx, wi(wel(dx, di), weu(dy, wa(wel(dy, Var(0)), wex(dp, wa(wel(dp, df), wopair(dx, dy, dp)))))))
    c4_concl = wex(dv, wa(wel(dv, Var(0)), wal(dz, wb(
        wel(dz, dv),
        wex(dx, wa(wel(dx, di), wex(dy, wa(wa(wel(dy, Var(0)), wel(dz, dy)), wex(dp, wa(wel(dp, df), wopair(dx, dy, dp))))))),
    ))))
    c4 = wal(di, wi(wel(di, Var(0)), wal(df, wi(c4_hyp, c4_concl))))
    c5 = wex(dw, wa(wel(dw, Var(0)), winductive(dw)))
    T_WGROTH = add_def([arg_u64(S_SET)], S_WFF, wa(wa(wa(wa(c1, c2), c3), c4), c5))
    wgroth = lambda u: App(T_WGROTH, [u])

    # --- Independent ZFC + Inaccessible/TG Axioms ---
    # ax_ext
    add_axiom([arg_u64(S_SET, True, 1 << 0), arg_u64(S_SET), arg_u64(S_SET)], [],
              wi(wal(Var(0), wb(wel(Var(0), Var(1)), wel(Var(0), Var(2)))), weq(Var(1), Var(2))))
    # ax_emp
    AX_EMP = add_axiom([arg_u64(S_SET, True, 1 << 0), arg_u64(S_SET, True, 1 << 1)], [],
                       wex(Var(0), wal(Var(1), wn(wel(Var(1), Var(0))))))
    # ax_pair
    add_axiom([arg_u64(S_SET, True, 1 << 0), arg_u64(S_SET, True, 1 << 1), arg_u64(S_SET), arg_u64(S_SET)], [],
              wex(Var(0), wal(Var(1), wb(wel(Var(1), Var(0)), wo(weq(Var(1), Var(2)), weq(Var(1), Var(3)))))))
    # ax_un
    add_axiom([arg_u64(S_SET, True, 1 << 0), arg_u64(S_SET, True, 1 << 1), arg_u64(S_SET, True, 1 << 2), arg_u64(S_SET)], [],
              wex(Var(0), wal(Var(1), wb(wel(Var(1), Var(0)), wex(Var(2), wa(wel(Var(1), Var(2)), wel(Var(2), Var(3))))))))
    # ax_pow
    add_axiom([arg_u64(S_SET, True, 1 << 0), arg_u64(S_SET, True, 1 << 1), arg_u64(S_SET, True, 1 << 2), arg_u64(S_SET)], [],
              wex(Var(0), wal(Var(1), wb(wel(Var(1), Var(0)), wal(Var(2), wi(wel(Var(2), Var(1)), wel(Var(2), Var(3))))))))
    # ax_sep
    add_axiom([arg_u64(S_SET, True, 1 << 0), arg_u64(S_SET, True, 1 << 1), arg_u64(S_SET), arg_u64(S_WFF, False, 1 << 1)], [],
              wex(Var(0), wal(Var(1), wb(wel(Var(1), Var(0)), wa(wel(Var(1), Var(2)), Var(3))))))
    # ax_inf
    add_axiom([arg_u64(S_SET, True, 1 << 0)], [], wex(Var(0), winductive(Var(0))))
    # ax_reg
    add_axiom([arg_u64(S_SET, True, 1 << 0), arg_u64(S_SET, True, 1 << 1), arg_u64(S_SET)], [],
              wi(wex(Var(0), wel(Var(0), Var(2))), wex(Var(0), wa(wel(Var(0), Var(2)), wal(Var(1), wi(wel(Var(1), Var(0)), wn(wel(Var(1), Var(2)))))))))
    # ax_rep
    add_axiom(
        [arg_u64(S_SET, True, 1 << 0), arg_u64(S_SET, True, 1 << 1), arg_u64(S_SET, True, 1 << 2),
         arg_u64(S_SET), arg_u64(S_WFF, False, (1 << 1) | (1 << 2))], [],
        wi(
            wal(Var(1), wi(wel(Var(1), Var(3)), wex(Var(0), wal(Var(2), wi(Var(4), weq(Var(2), Var(0))))))),
            wex(Var(0), wal(Var(2), wb(wel(Var(2), Var(0)), wex(Var(1), wa(wel(Var(1), Var(3)), Var(4)))))),
        ),
    )
    # ax_ac
    add_axiom(
        [arg_u64(S_SET, True, 1 << 0), arg_u64(S_SET, True, 1 << 1), arg_u64(S_SET, True, 1 << 2),
         arg_u64(S_SET, True, 1 << 3), arg_u64(S_SET)], [],
        wex(Var(0), wal(Var(1), wi(wel(Var(1), Var(4)), wi(
            wex(Var(2), wel(Var(2), Var(1))),
            weu(Var(2), wa(wel(Var(2), Var(1)), wex(Var(3), wa(wel(Var(3), Var(0)), wopair(Var(1), Var(2), Var(3)))))),
        )))),
    )
    # ax_inacc1, ax_inacc2, ax_tg
    add_axiom([arg_u64(S_SET, True, 1 << 0)], [], wex(Var(0), wgroth(Var(0))))
    add_axiom([arg_u64(S_SET, True, 1 << 0), arg_u64(S_SET, True, 1 << 1)], [],
              wex(Var(0), wex(Var(1), wa(wa(wgroth(Var(0)), wgroth(Var(1))), wel(Var(0), Var(1))))))
    add_axiom([arg_u64(S_SET, True, 1 << 0), arg_u64(S_SET)], [], wex(Var(0), wa(wel(Var(1), Var(0)), wgroth(Var(0)))))

    # --- Theorem 1: p0_id_wff (ph: wff): $ ph -> ph $  (Pure FOL: ax_1, ax_2, ax_mp) ---
    # Classic 5-step Hilbert proof:
    #   h1 = ax_1 ph (ph -> ph)          : ph -> (ph -> ph) -> ph
    #   h2 = ax_2 ph (ph -> ph) ph       : (ph -> (ph -> ph) -> ph) -> (ph -> ph -> ph) -> (ph -> ph)
    #   h3 = ax_mp h1 h2                 : (ph -> ph -> ph) -> (ph -> ph)
    #   h4 = ax_1 ph ph                  : ph -> ph -> ph
    #   res = ax_mp h4 h3                : ph -> ph
    p_id = bytearray()
    if inject_sorry:
        emit_proof_expr(wi(Var(0), Var(0)), {}, [1], p_id)
        p_id += enc_cmd(CMD_PROOF_SORRY)
    else:
        nh_id = [1]
        memo_id: dict = {}
        e_ph = Var(0)
        e_id = wi(e_ph, e_ph)
        e_h4 = wi(e_ph, e_id)
        e_h1 = wi(e_ph, wi(e_id, e_ph))
        e_h3 = wi(e_h4, e_id)
        e_h2 = wi(e_h1, e_h3)

        # Step A: h4 = ax_1(ph, ph) : ph -> (ph -> ph)
        emit_proof_expr(e_ph, {}, nh_id, p_id, memo_id)
        emit_proof_expr(e_ph, {}, nh_id, p_id, memo_id)
        emit_proof_expr(e_h4, {}, nh_id, p_id, memo_id)
        p_id += enc_cmd(CMD_PROOF_THM, AX_1)

        # Step B1: h1 = ax_1(ph, ph -> ph)
        emit_proof_expr(e_ph, {}, nh_id, p_id, memo_id)
        emit_proof_expr(e_id, {}, nh_id, p_id, memo_id)
        emit_proof_expr(e_h1, {}, nh_id, p_id, memo_id)
        p_id += enc_cmd(CMD_PROOF_THM, AX_1)

        # Step B2: h2 = ax_2(ph, ph -> ph, ph)
        emit_proof_expr(e_ph, {}, nh_id, p_id, memo_id)
        emit_proof_expr(e_id, {}, nh_id, p_id, memo_id)
        emit_proof_expr(e_ph, {}, nh_id, p_id, memo_id)
        emit_proof_expr(e_h2, {}, nh_id, p_id, memo_id)
        p_id += enc_cmd(CMD_PROOF_THM, AX_2)

        # Step B3: h3 = ax_mp(h1, h2)
        emit_proof_expr(e_h1, {}, nh_id, p_id, memo_id)
        emit_proof_expr(e_h3, {}, nh_id, p_id, memo_id)
        emit_proof_expr(e_h3, {}, nh_id, p_id, memo_id)
        p_id += enc_cmd(CMD_PROOF_THM, AX_MP)

        # Step C: res = ax_mp(h4, h3) : ph -> ph
        emit_proof_expr(e_h4, {}, nh_id, p_id, memo_id)
        emit_proof_expr(e_id, {}, nh_id, p_id, memo_id)
        emit_proof_expr(e_id, {}, nh_id, p_id, memo_id)
        p_id += enc_cmd(CMD_PROOF_THM, AX_MP)

    add_thm([arg_u64(S_WFF)], [], wi(Var(0), Var(0)), bytes(p_id))

    # --- Theorem 2: p0_emp_exists {x y: set}: $ E. x A. y ~(y es. x) $ (BST: ONLY ax_emp!) ---
    p_emp = bytearray()
    p_emp += enc_cmd(CMD_PROOF_REF, 0)  # x
    p_emp += enc_cmd(CMD_PROOF_REF, 1)  # y
    emit_proof_expr(wex(Var(0), wal(Var(1), wn(wel(Var(1), Var(0))))), {}, [2], p_emp)
    p_emp += enc_cmd(CMD_PROOF_THM, AX_EMP)
    add_thm(
        [arg_u64(S_SET, True, 1 << 0), arg_u64(S_SET, True, 1 << 1)], [],
        wex(Var(0), wal(Var(1), wn(wel(Var(1), Var(0))))),
        bytes(p_emp),
    )

    proof_stmts.extend(enc_cmd(CMD_END))

    # --- Assemble MM0B v1 binary layout ---
    out = bytearray()
    # Reserve 40-byte header + sorts table
    out.extend(b"\x00" * 40)
    out.extend(bytes(sorts))
    while len(out) % 8 != 0:
        out.append(0)

    p_terms = len(out)
    out.extend(b"\x00" * (len(terms) * 8))
    while len(out) % 8 != 0:
        out.append(0)

    p_thms = len(out)
    out.extend(b"\x00" * (len(thms) * 8))
    while len(out) % 8 != 0:
        out.append(0)

    # Term data entries (args + ret + optional unify stream), 8-byte aligned
    for idx, (nargs, rsort, is_def, args_spec, ret_u64, ubytes) in enumerate(terms):
        while len(out) % 8 != 0:
            out.append(0)
        pdata = len(out)
        for a in args_spec:
            out.extend(struct.pack("<Q", a))
        out.extend(struct.pack("<Q", ret_u64))
        if is_def:
            out.extend(ubytes)
        sort_byte = (rsort & 0x7F) | (0x80 if is_def else 0)
        struct.pack_into("<HBBI", out, p_terms + idx * 8, nargs, sort_byte, 0, pdata)

    # Theorem data entries (args + unify stream), 8-byte aligned
    for idx, (nargs, args_spec, ubytes) in enumerate(thms):
        while len(out) % 8 != 0:
            out.append(0)
        pdata = len(out)
        for a in args_spec:
            out.extend(struct.pack("<Q", a))
        out.extend(ubytes)
        struct.pack_into("<HHI", out, p_thms + idx * 8, nargs, 0, pdata)

    while len(out) % 8 != 0:
        out.append(0)
    p_proof = len(out)
    out.extend(proof_stmts)
    # MMB spec requires >= 4 trailing padding bytes after final CMD_END when p_index == 0
    out.extend(b"\x00" * 8)

    # Write final 40-byte header
    struct.pack_into(
        "<4sBBHIIIIIIQ", out, 0,
        b"MM0B", 1, len(sorts), 0, len(terms), len(thms),
        p_terms, p_thms, p_proof, 0, 0,
    )
    return bytes(out)


def main() -> int:
    sys.path.insert(0, str(ROOT / "tools"))
    import audit_mmb_axioms as aud

    with tempfile.TemporaryDirectory(prefix="zet_phase0_") as td:
        td_path = Path(td)
        full_mm0 = td_path / "zet_phase0.mm0"
        extra_thms = (
            "\n-- Phase 0 verification theorems\n"
            "theorem p0_id_wff (ph: wff): $ ph -> ph $;\n"
            "theorem p0_emp_exists {x y: set}: $ E. x A. y ~(y es. x) $;\n"
        )
        full_mm0.write_text(SPEC_MM0.read_text(encoding="utf-8") + extra_thms, encoding="utf-8")

        # 1. Build clean MMB twice & verify determinism
        mmb_bytes_1 = build_zet_phase0_mmb(inject_sorry=False)
        mmb_bytes_2 = build_zet_phase0_mmb(inject_sorry=False)
        h1 = hashlib.sha256(mmb_bytes_1).hexdigest()
        h2 = hashlib.sha256(mmb_bytes_2).hexdigest()
        assert h1 == h2, "Non-deterministic MMB output!"
        print(f"[1/11 PASS] Deterministic MMB emitted ({len(mmb_bytes_1)} bytes, sha256={h1[:16]}...)")

        mmb_path = td_path / "zet_phase0.mmb"
        mmb_path.write_bytes(mmb_bytes_1)

        # 2. Oracle 1: Official upstream `mm0-c` verification
        r1 = subprocess.run([str(MM0_C), str(mmb_path)], stdin=full_mm0.open("rb"), capture_output=True, text=True)
        if r1.returncode != 0:
            print(f"[2/10 FAIL] mm0-c rejected zet_phase0.mmb (rc={r1.returncode}):\n{r1.stderr}\n{r1.stdout}", file=sys.stderr)
            return 1
        print("[2/11 PASS] Oracle 1 (`tools/mm0-c`) verified full 27-axiom spec/zet_zfc.mm0 + 2 proofs (exit 0)!")

        # 3. Oracle 2: Independent binary axiom-footprint auditor + exact budget manifest
        manifest_ok = td_path / "budget_ok.json"
        manifest_ok.write_text(json.dumps({"p0_id_wff": "FOL", "p0_emp_exists": "BST"}), encoding="utf-8")
        r2 = subprocess.run(
            [sys.executable, str(AUDITOR), str(full_mm0), str(mmb_path), "--manifest", str(manifest_ok)],
            capture_output=True, text=True,
        )
        if r2.returncode != 0:
            print(f"[3/10 FAIL] audit_mmb_axioms.py failed:\n{r2.stderr}\n{r2.stdout}", file=sys.stderr)
            return 1
        print(f"[3/11 PASS] Oracle 2 (`tools/audit_mmb_axioms.py`) passed:\n{r2.stdout.strip()}")

        # 4. Negative Test 1: Injected Sorry (0x20) MUST be rejected by BOTH Oracles!
        sorry_mmb = td_path / "zet_phase0_sorry.mmb"
        sorry_mmb.write_bytes(build_zet_phase0_mmb(inject_sorry=True))
        rs1 = subprocess.run([str(MM0_C), str(sorry_mmb)], stdin=full_mm0.open("rb"), capture_output=True, text=True)
        rs2 = subprocess.run(
            [sys.executable, str(AUDITOR), str(full_mm0), str(sorry_mmb)],
            capture_output=True, text=True,
        )
        assert rs1.returncode != 0, "mm0-c failed to reject Sorry!"
        assert rs2.returncode != 0 and "Sorry" in rs2.stderr, "audit_mmb_axioms.py failed to reject Sorry!"
        print(f"[4/11 PASS] Injected Sorry (0x20) rejected by BOTH mm0-c (rc={rs1.returncode}) and auditor (rc={rs2.returncode})")

        # 5. Negative Test 2: Budget smuggling (`ax_emp` inside `FOL`) MUST be rejected by Oracle 2!
        manifest_bad = td_path / "budget_bad.json"
        manifest_bad.write_text(json.dumps({"p0_id_wff": "FOL", "p0_emp_exists": "FOL"}), encoding="utf-8")
        rb = subprocess.run(
            [sys.executable, str(AUDITOR), str(full_mm0), str(mmb_path), "--manifest", str(manifest_bad)],
            capture_output=True, text=True,
        )
        assert rb.returncode != 0 and "ax_emp" in rb.stderr, "audit_mmb_axioms.py failed to catch budget violation!"
        print(f"[5/11 PASS] Over-budget `ax_emp` inside `FOL` caught by Oracle 2")

        # 6. Negative Test 3 (`G0-H1`/`HIGH-2`): Forged `ax_1` & tampered frozen `def wgroth` rejected!
        forged_mm0 = td_path / "forged.mm0"
        forged_mm0.write_text(
            "strict provable sort wff;\naxiom ax_1 (ph: wff): $ ph $;\ntheorem prove_false (ph: wff): $ ph $;\n",
            encoding="utf-8",
        )
        rf1 = subprocess.run(
            [sys.executable, str(AUDITOR), str(forged_mm0), str(mmb_path)],
            capture_output=True, text=True,
        )
        assert rf1.returncode != 0 and "Frozen base prefix" in rf1.stderr, f"Forged ax_1 not caught: {rf1.stderr}"
        tampered_mm0 = td_path / "tampered_def.mm0"
        tampered_mm0.write_text(
            full_mm0.read_text(encoding="utf-8").replace("def wgroth", "def wgroth_tampered", 1),
            encoding="utf-8",
        )
        rf2 = subprocess.run(
            [sys.executable, str(AUDITOR), str(tampered_mm0), str(mmb_path)],
            capture_output=True, text=True,
        )
        assert rf2.returncode != 0 and "Frozen base prefix" in rf2.stderr, f"Tampered def not caught: {rf2.stderr}"
        print("[6/11 PASS] Forged `ax_1` & tampered frozen `def wgroth` blocked by frozen-prefix SHA-256 lock")

        # 7. Negative Test 4 (`G0-H2a`/`HIGH-1`): Parser-desync (`def sneak (theorem thm_smuggle: wff)` + `$--$`)!
        desync_snippet = (
            "def sneak (theorem thm_smuggle: wff): wff = $ thm_smuggle $;\n"
            "theorem thm_clean (ph ps: wff): $ ph -> ps -> ph $;\n"
            "infixl sneak: $--$ prec 50;\n"
            "theorem thm_smuggle (ph: wff): $ ph -> ph $;\n"
        )
        parsed = aud.parse_mm0_statements(desync_snippet)
        parsed_thms = [(s["kind"], s["name"]) for s in parsed if s["kind"] in ("axiom", "theorem")]
        assert parsed_thms == [("theorem", "thm_clean"), ("theorem", "thm_smuggle")], (
            f"Parser desync detected! Got {parsed_thms}"
        )
        print(f"[7/11 PASS] Parser-desync exploit (`theorem` param + `$--$` token) parsed accurately: {parsed_thms}")

        # 8. Negative Test 5 (`G0-H2c`/`MEDIUM-2`): Partial manifest, typo axiom, and malformed JSON!
        manifest_partial = td_path / "budget_partial.json"
        manifest_partial.write_text(json.dumps({"p0_id_wff": "FOL"}), encoding="utf-8")
        rp = subprocess.run(
            [sys.executable, str(AUDITOR), str(full_mm0), str(mmb_path), "--manifest", str(manifest_partial)],
            capture_output=True, text=True,
        )
        assert rp.returncode != 0 and "p0_emp_exists" in rp.stderr, f"Partial manifest not caught: {rp.stderr}"

        manifest_typo = td_path / "budget_typo.json"
        manifest_typo.write_text(json.dumps({"p0_id_wff": ["ax_totally_fake"], "p0_emp_exists": "BST"}), encoding="utf-8")
        rt = subprocess.run(
            [sys.executable, str(AUDITOR), str(full_mm0), str(mmb_path), "--manifest", str(manifest_typo)],
            capture_output=True, text=True,
        )
        assert rt.returncode != 0 and "Traceback" not in rt.stderr and "ax_totally_fake" in rt.stderr

        manifest_badjson = td_path / "budget_badjson.json"
        manifest_badjson.write_text("{not valid json", encoding="utf-8")
        rj = subprocess.run(
            [sys.executable, str(AUDITOR), str(full_mm0), str(mmb_path), "--manifest", str(manifest_badjson)],
            capture_output=True, text=True,
        )
        assert rj.returncode != 0 and "Traceback" not in rj.stderr and "[AUDIT ERROR]" in rj.stderr
        print("[8/11 PASS] Partial manifest, typo axiom name & bad JSON rejected cleanly with 0 raw tracebacks")

        # 9. Negative Test 6 (`G0-H2b`/`HIGH-3`): NUL byte in MM0, hidden bytes in STMT_SORT, unknown opcode 0x25!
        nul_mm0 = td_path / "nul.mm0"
        nul_mm0.write_bytes(full_mm0.read_bytes() + b"\x00\ntheorem ghost (ph: wff): $ ph $;\n")
        rn = subprocess.run(
            [sys.executable, str(AUDITOR), str(nul_mm0), str(mmb_path)],
            capture_output=True, text=True,
        )
        assert rn.returncode != 0 and "NUL" in rn.stderr

        # Corrupt first STMT_SORT length from 1 to 3 with hidden Sorry bytes
        bad_sort = bytearray(mmb_bytes_1)
        p_proof = struct.unpack_from("<I", bad_sort, 24)[0]
        # Replace first statement (0x44, 0x02) with (0x44, 0x04, 0x20, 0x20)
        bad_sort[p_proof:p_proof+2] = bytes([0x44, 0x04, 0x20, 0x20])
        bad_sort_path = td_path / "bad_sort.mmb"
        bad_sort_path.write_bytes(bytes(bad_sort))
        rbs = subprocess.run(
            [sys.executable, str(AUDITOR), str(full_mm0), str(bad_sort_path)],
            capture_output=True, text=True,
        )
        assert rbs.returncode != 0 and "hidden trailing bytes" in rbs.stderr

        # Inject unknown proof opcode 0x25 into last theorem proof
        bad_op = bytearray(mmb_bytes_1)
        # Find last CMD_STMT_THM proof byte right before final CMD_END
        end_pos = len(bad_op) - 10  # right before final END + 8 zero padding
        bad_op[end_pos - 2] = 0x25
        bad_op_path = td_path / "bad_op.mmb"
        bad_op_path.write_bytes(bytes(bad_op))
        rbo = subprocess.run(
            [sys.executable, str(AUDITOR), str(full_mm0), str(bad_op_path)],
            capture_output=True, text=True,
        )
        assert rbo.returncode != 0 and "Traceback" not in rbo.stderr
        print("[9/11 PASS] NUL-byte desync, hidden STMT_SORT bytes & illegal proof opcode 0x25 all blocked")

        # 10. Strict Budget Lattice Monotonicity (`G0-H3`/`MEDIUM-1`)
        chain = ["FOL", "BST", "Z", "Z_Reg", "ZF", "ZFC", "Inacc1", "Inacc2", "TG"]
        for a, b in zip(chain, chain[1:]):
            sa, sb = aud.NAMED_BUDGETS[a], aud.NAMED_BUDGETS[b]
            assert sa < sb, f"Monotonicity broken: {a} ({len(sa)}) not strict subset of {b} ({len(sb)})"
        assert len(aud.ZET_ALLOWED_AXIOMS) == 27 and len(aud.NAMED_BUDGETS["TG"]) == 27
        print(f"[10/11 PASS] Strict monotonic lattice verified: {' ⊂ '.join(chain)} (27 axioms total)")

        # 11. Gate 1 Round 1 Hardening (`HIGH-1` ret_deps == 0 + `HIGH-2` FOL-without dict manifest)
        bad_rd = bytearray(mmb_bytes_1)
        p_terms = struct.unpack_from("<I", bad_rd, 16)[0]
        # Term #5 is `wal`; flip bit 0 of its return word (`ret_deps = 1`)
        t_nargs, _, _, t_pdata = struct.unpack_from("<HBBI", bad_rd, p_terms + 5 * 8)
        ret_off = t_pdata + t_nargs * 8
        ret_word = struct.unpack_from("<Q", bad_rd, ret_off)[0] | 1
        struct.pack_into("<Q", bad_rd, ret_off, ret_word)
        bad_rd_path = td_path / "bad_ret_deps.mmb"
        bad_rd_path.write_bytes(bytes(bad_rd))
        rrd = subprocess.run(
            [sys.executable, str(AUDITOR), str(full_mm0), str(bad_rd_path)],
            capture_output=True, text=True,
        )
        assert rrd.returncode != 0 and "ret_deps" in rrd.stderr and "Traceback" not in rrd.stderr

        # Also check dict manifest excluding ax_3 passes p0_id_wff, while excluding ax_1 rejects it
        m_no_ax3 = td_path / "m_no_ax3.json"
        m_no_ax3.write_text(
            '{"p0_id_wff": {"base": "FOL", "add": [], "without": ["ax_3"]}, "p0_emp_exists": "BST"}\n',
            encoding="utf-8",
        )
        r3 = subprocess.run(
            [sys.executable, str(AUDITOR), str(full_mm0), str(mmb_path), "--manifest", str(m_no_ax3)],
            capture_output=True, text=True,
        )
        assert r3.returncode == 0, r3.stderr

        m_no_ax1 = td_path / "m_no_ax1.json"
        m_no_ax1.write_text(
            '{"p0_id_wff": {"base": "FOL", "add": [], "without": ["ax_1"]}, "p0_emp_exists": "BST"}\n',
            encoding="utf-8",
        )
        r1 = subprocess.run(
            [sys.executable, str(AUDITOR), str(full_mm0), str(mmb_path), "--manifest", str(m_no_ax1)],
            capture_output=True, text=True,
        )
        assert r1.returncode != 0 and "ax_1" in (r1.stdout + r1.stderr)
        print("[11/11 PASS] Non-zero ret_deps blocked in MMB term table & FOL-without dict manifest enforced")

    print("\n=== ALL 11 GATE 0/1 HARDENING EMPIRICAL & RED-TEAM CHECKS PASSED ===")
    return 0


if __name__ == "__main__":
    sys.exit(main())
