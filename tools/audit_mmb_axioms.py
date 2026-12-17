#!/usr/bin/env python3
"""
Independent Zero-Trust Binary MMB Axiom-Footprint Auditor (Oracle 2 for Zet).

Hardened Gate 0 Round 2 TCB implementation aligned directly with:
  - `vendor/mm0/mm0-c/parser.c` (single-pass MM0 lexical/statement parser)
  - `vendor/mm0/mm0-c/verifier.c` & `types.c` (strict MMB frame & opcode checks)
  - Frozen SHA-256 base specification `spec/zet_zfc.mm0` (27 axioms: 14 FOL + 13 Set)

Security invariants enforced on every run:
  1. Exact frozen base prefix: `M.mm0` MUST start byte-for-byte with frozen
     `spec/zet_zfc.mm0` (whose SHA-256 matches `spec/zet_zfc.sha256`).
  2. Zero TCB extension post-base: after `spec/zet_zfc.mm0`, BOTH `M.mm0` and
     `M.mmb` MUST contain ZERO new `sort`, primitive `term`, `axiom`, `input`,
     or `output` declarations (only conservative `def` and proven `theorem`).
  3. Zero `Sorry` (0x20) opcodes anywhere in `M.mmb`, strict per-statement
     opcode whitelists, exact frame bounds (`next_pos == inner_pos` on streamless
     statements, `saw_end and p == next_pos` on streamed statements), and exact
     exhaustion of `num_sorts`, `num_terms`, `num_thms`, and EOF read-ahead padding.
  4. Exact transitive axiom closure for every theorem via `Thm` (0x14) / `ThmSave` (0x15).
  5. Strict `--manifest` enforcement: 100% public theorem coverage by default,
     strict axiom-name whitelist validation, monotonic budget lattice
     `FOL ⊂ BST ⊂ Z ⊂ Z_Reg ⊂ ZF ⊂ ZFC ⊂ Inacc1 ⊂ Inacc2 ⊂ TG`, and zero raw tracebacks.
"""

import argparse
import hashlib
import json
import struct
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DEFAULT_SPEC_PATH = ROOT / "spec" / "zet_zfc.mm0"
DEFAULT_SHA256_PATH = ROOT / "spec" / "zet_zfc.sha256"

# Statement opcodes in MMB proof stream (vendor/mm0/mm0-c/types.c)
STMT_END = 0x00
STMT_AXIOM = 0x02
STMT_SORT = 0x04
STMT_TERM_OR_DEF = 0x05
STMT_THM = 0x06
STMT_LOCAL_DEF = 0x0D
STMT_LOCAL_THM = 0x0E

# Proof command opcodes (vendor/mm0/mm0-c/types.c)
PROOF_END = 0x00
PROOF_TERM = 0x10
PROOF_TERM_SAVE = 0x11
PROOF_REF = 0x12
PROOF_DUMMY = 0x13
PROOF_THM = 0x14
PROOF_THM_SAVE = 0x15
PROOF_HYP = 0x16
PROOF_CONV = 0x17
PROOF_REFL = 0x18
PROOF_SYMM = 0x19
PROOF_CONG = 0x1A
PROOF_UNFOLD = 0x1B
PROOF_CONV_CUT = 0x1C
PROOF_CONV_SAVE = 0x1E
PROOF_SAVE = 0x1F
PROOF_SORRY = 0x20

VALID_DEF_OPCODES = {
    PROOF_TERM, PROOF_TERM_SAVE, PROOF_REF, PROOF_DUMMY, PROOF_SAVE, PROOF_SORRY,
}
VALID_AXIOM_OPCODES = {
    PROOF_TERM, PROOF_TERM_SAVE, PROOF_REF, PROOF_DUMMY, PROOF_HYP, PROOF_SAVE, PROOF_SORRY,
}
VALID_THM_OPCODES = {
    PROOF_TERM, PROOF_TERM_SAVE, PROOF_REF, PROOF_DUMMY,
    PROOF_THM, PROOF_THM_SAVE, PROOF_HYP,
    PROOF_CONV, PROOF_REFL, PROOF_SYMM, PROOF_CONG, PROOF_UNFOLD,
    PROOF_CONV_CUT, PROOF_CONV_SAVE, PROOF_SAVE, PROOF_SORRY,
}

# Frozen 27-axiom whitelist from spec/zet_zfc.mm0 (14 FOL + 13 Set)
FOL_AXIOMS = {
    "ax_1", "ax_2", "ax_3", "ax_mp",
    "ax_gen", "ax_4", "ax_5",
    "ax_6", "ax_7", "ax_8", "ax_9", "ax_10", "ax_11", "ax_12",
}
SET_AXIOMS = {
    "ax_ext", "ax_emp", "ax_pair", "ax_un", "ax_pow", "ax_sep",
    "ax_inf", "ax_reg", "ax_rep", "ax_ac",
    "ax_inacc1", "ax_inacc2", "ax_tg",
}
ZET_ALLOWED_AXIOMS = FOL_AXIOMS | SET_AXIOMS
assert len(FOL_AXIOMS) == 14 and len(SET_AXIOMS) == 13 and len(ZET_ALLOWED_AXIOMS) == 27

# Strictly monotonic budget lattice: FOL ⊂ BST ⊂ Z ⊂ Z_Reg ⊂ ZF ⊂ ZFC ⊂ Inacc1 ⊂ Inacc2 ⊂ TG
_BST = FOL_AXIOMS | {"ax_ext", "ax_emp", "ax_pair", "ax_un", "ax_pow", "ax_sep"}
_Z = _BST | {"ax_inf"}
_Z_REG = _Z | {"ax_reg"}
_ZF = _Z_REG | {"ax_rep"}
_ZFC = _ZF | {"ax_ac"}
_INACC1 = _ZFC | {"ax_inacc1"}
_INACC2 = _INACC1 | {"ax_inacc2"}
_TG = _INACC2 | {"ax_tg"}

NAMED_BUDGETS = {
    "FOL": FOL_AXIOMS,
    "BST": _BST,
    "Z": _Z,
    "Z_Reg": _Z_REG,
    "ZF": _ZF,
    "ZFC": _ZFC,
    "Inacc1": _INACC1,
    "Inacc2": _INACC2,
    "TG": _TG,
}

MM0_MODIFIERS = {"pure", "strict", "provable", "free"}
MM0_STATEMENT_KEYWORDS = {
    "sort", "term", "def", "axiom", "theorem",
    "delimiter", "prefix", "infixl", "infixr", "notation", "coercion",
    "input", "output",
}
POST_BASE_FORBIDDEN_KEYWORDS = {"sort", "term", "axiom", "input", "output"}


def _is_ident_start(ch: str) -> bool:
    o = ord(ch)
    return (65 <= o <= 90) or (97 <= o <= 122) or o == 95


def _is_ident_rest(ch: str) -> bool:
    o = ord(ch)
    return _is_ident_start(ch) or (48 <= o <= 57)


def parse_mm0_statements(text: str) -> list[dict]:
    """
    Single-pass deterministic MM0 top-level statement parser matching `mm0-c/parser.c`:
      - `-- ... \\n` is a comment ONLY outside `$ ... $` and `"..."`.
      - Inside `$ ... $`, all characters up to the matching `$` are math tokens
        (so `$--$` and `$;$` NEVER trigger comments or statement splits).
      - Top-level statements terminate strictly on `;`.
      - Only statement-leading modifiers + keyword (+ optional declared identifier)
        are inspected; parameter names like `def f (theorem g: wff)` can NEVER be
        misclassified as theorem declarations.
    """
    n = len(text)
    i = 0
    stmts: list[dict] = []

    def skip_ws_and_comments(pos: int) -> int:
        while pos < n:
            c = text[pos]
            if c in (" ", "\n", "\r", "\t"):
                pos += 1
            elif c == "-" and pos + 1 < n and text[pos + 1] == "-":
                pos += 2
                while pos < n and text[pos] != "\n":
                    pos += 1
            else:
                break
        return pos

    def read_ident(pos: int) -> tuple[str | None, int]:
        if pos >= n or not _is_ident_start(text[pos]):
            return None, pos
        start = pos
        pos += 1
        while pos < n and _is_ident_rest(text[pos]):
            pos += 1
        return text[start:pos], pos

    while True:
        i = skip_ws_and_comments(i)
        if i >= n:
            break
        stmt_start = i

        # Parse leading modifiers + statement keyword
        modifiers: list[str] = []
        tok, i = read_ident(i)
        if tok is None:
            raise ValueError(f"Expected MM0 statement keyword at offset {stmt_start}, got {text[stmt_start:stmt_start+12]!r}")
        while tok in MM0_MODIFIERS:
            modifiers.append(tok)
            i = skip_ws_and_comments(i)
            tok, i = read_ident(i)
            if tok is None:
                raise ValueError(f"Expected MM0 keyword after modifiers {modifiers} at offset {stmt_start}")

        if tok not in MM0_STATEMENT_KEYWORDS:
            raise ValueError(f"Unknown MM0 statement keyword '{tok}' at offset {stmt_start}")
        kw = tok
        if modifiers and kw != "sort":
            raise ValueError(f"Sort modifiers {modifiers} are only valid on 'sort', not '{kw}' at offset {stmt_start}")

        decl_name: str | None = None
        if kw in ("sort", "term", "def", "axiom", "theorem"):
            i = skip_ws_and_comments(i)
            decl_name, i = read_ident(i)
            if decl_name is None or decl_name == "_":
                raise ValueError(f"Expected valid declaration identifier after '{kw}' at offset {stmt_start}")

        # Advance cleanly to top-level `;`, respecting `$ ... $`, `"..."`, and `--` comments
        found_semi = False
        while i < n:
            c = text[i]
            if c == ";":
                i += 1
                found_semi = True
                break
            elif c == "$":
                i += 1
                while i < n and text[i] != "$":
                    i += 1
                if i >= n:
                    raise ValueError(f"Unclosed math string '$' in '{kw}' statement starting at offset {stmt_start}")
                i += 1  # consume closing `$`
            elif c == '"':
                i += 1
                while i < n and text[i] != '"':
                    if text[i] == "\\" and i + 1 < n:
                        i += 2
                    else:
                        i += 1
                if i >= n:
                    raise ValueError(f"Unclosed string literal '\"' in '{kw}' statement starting at offset {stmt_start}")
                i += 1  # consume closing `"`
            elif c == "-" and i + 1 < n and text[i + 1] == "-":
                i += 2
                while i < n and text[i] != "\n":
                    i += 1
            else:
                i += 1

        if not found_semi:
            raise ValueError(f"Unterminated MM0 statement '{kw}' (missing ';') starting at offset {stmt_start}")

        stmts.append({
            "kind": kw,
            "modifiers": modifiers,
            "name": decl_name,
            "offset": stmt_start,
        })

    return stmts


def load_frozen_spec(spec_path: Path, sha256_path: Path | None) -> tuple[bytes, list[dict]]:
    if not spec_path.is_file():
        raise ValueError(f"Frozen base specification not found: {spec_path}")
    spec_bytes = spec_path.read_bytes()
    actual_sha = hashlib.sha256(spec_bytes).hexdigest()
    if sha256_path is not None:
        if not sha256_path.is_file():
            raise ValueError(f"Frozen base SHA-256 lockfile not found: {sha256_path}")
        first_line = sha256_path.read_text(encoding="utf-8").strip().splitlines()[0].strip()
        expected_sha = first_line.split()[0]
        if actual_sha != expected_sha:
            raise ValueError(
                f"Frozen spec SHA-256 mismatch for {spec_path}: "
                f"expected {expected_sha}, got {actual_sha}"
            )
    spec_text = spec_bytes.decode("utf-8")
    base_stmts = parse_mm0_statements(spec_text)
    return spec_bytes, base_stmts


def read_cmd(buf: bytes, pos: int) -> tuple[int, int, int]:
    if pos >= len(buf):
        raise ValueError(f"Unexpected EOF reading MMB command at offset 0x{pos:x}")
    b = buf[pos]
    cmd = b & 0x3F
    sz_code = b >> 6
    if sz_code == 0:
        return cmd, 0, pos + 1
    elif sz_code == 1:
        if pos + 2 > len(buf):
            raise ValueError(f"Truncated 1-byte data at 0x{pos:x}")
        return cmd, buf[pos + 1], pos + 2
    elif sz_code == 2:
        if pos + 3 > len(buf):
            raise ValueError(f"Truncated 2-byte data at 0x{pos:x}")
        return cmd, struct.unpack_from("<H", buf, pos + 1)[0], pos + 3
    else:
        if pos + 5 > len(buf):
            raise ValueError(f"Truncated 4-byte data at 0x{pos:x}")
        return cmd, struct.unpack_from("<I", buf, pos + 1)[0], pos + 5


def audit_mmb(
    mm0_path: Path,
    mmb_path: Path,
    spec_path: Path = DEFAULT_SPEC_PATH,
    sha256_path: Path | None = DEFAULT_SHA256_PATH,
) -> dict:
    # 1. Verify frozen base spec & exact byte-for-byte prefix in `mm0_path` (G0-H1 / HIGH-2)
    spec_bytes, base_stmts = load_frozen_spec(spec_path, sha256_path)
    mm0_bytes = mm0_path.read_bytes()
    if b"\x00" in mm0_bytes:
        raise ValueError(f"MM0 file '{mm0_path}' contains forbidden NUL byte (0x00)")
    if not mm0_bytes.startswith(spec_bytes):
        raise ValueError(
            f"Frozen base prefix violation: '{mm0_path}' does not begin byte-for-byte "
            f"with frozen '{spec_path}' (prevents axiom/def spoofing)."
        )

    suffix_text = mm0_bytes[len(spec_bytes):].decode("utf-8")
    suffix_stmts = parse_mm0_statements(suffix_text)

    # Enforce zero TCB extension in post-base MM0 suffix
    for st in suffix_stmts:
        if st["kind"] in POST_BASE_FORBIDDEN_KEYWORDS:
            raise ValueError(
                f"Forbidden post-base MM0 declaration '{st['kind']}' "
                f"(name={st['name']!r}) after frozen '{spec_path.name}'"
            )
        if "local" in st["modifiers"]:
            raise ValueError(f"Unexpected 'local' modifier in MM0 specification on '{st['name']}'")

    all_stmts = base_stmts + suffix_stmts
    base_sorts = sum(1 for s in base_stmts if s["kind"] == "sort")
    base_terms = sum(1 for s in base_stmts if s["kind"] in ("term", "def"))
    base_axioms = [s["name"] for s in base_stmts if s["kind"] == "axiom"]
    if set(base_axioms) != ZET_ALLOWED_AXIOMS or len(base_axioms) != len(ZET_ALLOWED_AXIOMS):
        raise ValueError("Frozen base spec axiom set does not match ZET_ALLOWED_AXIOMS (27 axioms)")

    # Check unique declaration names across MM0 (sorts, terms/defs, axioms/theorems)
    seen_sorts: set[str] = set()
    seen_terms: set[str] = set()
    seen_thms: set[str] = set()
    mm0_term_decls: list[tuple[str, str]] = []
    mm0_decls: list[tuple[str, str]] = []
    for s in all_stmts:
        k, nm = s["kind"], s["name"]
        if k == "sort":
            if nm in seen_sorts:
                raise ValueError(f"Duplicate sort declaration '{nm}' in MM0")
            seen_sorts.add(nm)
        elif k in ("term", "def"):
            if nm in seen_terms:
                raise ValueError(f"Duplicate term/def declaration '{nm}' in MM0")
            seen_terms.add(nm)
            mm0_term_decls.append((k, nm))
        elif k in ("axiom", "theorem"):
            if nm in seen_thms:
                raise ValueError(f"Duplicate axiom/theorem declaration '{nm}' in MM0")
            seen_thms.add(nm)
            mm0_decls.append((k, nm))

    # 2. Parse & strictly validate MMB header and table bounds (G0-H2b / HIGH-3)
    buf = mmb_path.read_bytes()
    if len(buf) < 40:
        raise ValueError(f"MMB file too short ({len(buf)} bytes)")

    magic, version, num_sorts, _res1, num_terms, num_thms, p_terms, p_thms, p_proof, _res2, p_index = (
        struct.unpack_from("<4sBBHIIIIIIQ", buf, 0)
    )
    if magic != b"MM0B":
        raise ValueError(f"Bad MMB magic: {magic!r}")
    if version != 1:
        raise ValueError(f"Unsupported MMB version: {version}")
    if 40 + num_sorts > len(buf):
        raise ValueError(f"Sort table out of bounds (num_sorts={num_sorts})")
    if p_terms < 40 or p_terms + num_terms * 8 > len(buf):
        raise ValueError(f"Term table out of bounds (p_terms=0x{p_terms:x}, num_terms={num_terms})")
    if p_thms < 40 or p_thms + num_thms * 8 > len(buf):
        raise ValueError(f"Theorem table out of bounds (p_thms=0x{p_thms:x}, num_thms={num_thms})")
    if p_proof < 40 or p_proof + 5 > len(buf):
        raise ValueError(f"Proof stream out of bounds or missing read-ahead padding (p_proof=0x{p_proof:x})")

    term_is_def: list[bool] = []
    for t in range(num_terms):
        off = p_terms + t * 8
        nargs, ret_sort_byte, _res, pdata = struct.unpack_from("<HBBI", buf, off)
        if nargs >= 65535:
            raise ValueError(f"Term {t} has invalid nargs={nargs} (risks u16 wraparound in mm0-c load_args)")
        if pdata < 40 or (pdata % 8) != 0 or pdata + (nargs + 1) * 8 > len(buf):
            raise ValueError(
                f"Term {t} args/ret table out of bounds or misaligned (pdata=0x{pdata:x}, nargs={nargs})"
            )
        ret_word = struct.unpack_from("<Q", buf, pdata + nargs * 8)[0]
        if (ret_word >> 56) != (ret_sort_byte & 0x7F):
            raise ValueError(
                f"Term {t} return word sort/bound bits (0x{ret_word >> 56:02x}) "
                f"mismatch term table sort (0x{ret_sort_byte & 0x7F:02x})"
            )
        ret_deps = ret_word & ((1 << 56) - 1)
        if ret_deps != 0:
            raise ValueError(
                f"Forbidden non-zero ret_deps (0x{ret_deps:x}) on MMB term/def #{t} "
                f"(blocked to close upstream mm0-c @ d2ba6e7d verifier.c L446-462 V(e) soundness bug)"
            )
        term_is_def.append((ret_sort_byte & 0x80) != 0)

    for th in range(num_thms):
        off = p_thms + th * 8
        nargs, _res, pdata = struct.unpack_from("<HHI", buf, off)
        if nargs >= 65535:
            raise ValueError(f"Theorem {th} has invalid nargs={nargs}")
        if pdata < 40 or (pdata % 8) != 0 or pdata + nargs * 8 > len(buf):
            raise ValueError(
                f"Theorem {th} args table out of bounds or misaligned (pdata=0x{pdata:x}, nargs={nargs})"
            )

    # 3. Walk MMB proof stream with strict verifier.c-faithful frame & opcode checks
    pos = p_proof
    sort_idx = 0
    term_idx = 0
    pub_term_cursor = 0
    thm_idx = 0
    pub_thm_cursor = 0

    thm_records: list[dict] = []
    sorry_locations: list[dict] = []

    while True:
        stmt_start = pos
        if pos >= len(buf):
            raise ValueError(f"Unexpected EOF in MMB proof stream at 0x{pos:x}")
        if buf[pos] == STMT_END:
            if stmt_start + 5 > len(buf):
                raise ValueError(f"Final STMT_END at 0x{stmt_start:x} lacks required 4-byte trailing padding")
            break
        stmt_cmd, stmt_len, inner_pos = read_cmd(buf, pos)
        if stmt_cmd == STMT_END:
            raise ValueError(f"Malformed non-zero STMT_END byte 0x{buf[stmt_start]:02x} at 0x{stmt_start:x}")
        if stmt_len == 0:
            raise ValueError(f"Zero-length statement at 0x{stmt_start:x}")
        next_pos = stmt_start + stmt_len
        if next_pos < inner_pos:
            raise ValueError(
                f"Malformed statement length ({stmt_len}) smaller than header size "
                f"({inner_pos - stmt_start}) at 0x{stmt_start:x}"
            )
        if next_pos > len(buf):
            raise ValueError(f"Statement at 0x{stmt_start:x} overruns EOF")

        if stmt_cmd == STMT_SORT:
            if next_pos != inner_pos:
                raise ValueError(f"STMT_SORT at 0x{stmt_start:x} has hidden trailing bytes ({next_pos - inner_pos} bytes)")
            if sort_idx >= base_sorts:
                raise ValueError(f"Forbidden post-base STMT_SORT (sort_idx={sort_idx} >= base_sorts={base_sorts})")
            if sort_idx >= num_sorts:
                raise ValueError(f"Sort index {sort_idx} exceeds num_sorts={num_sorts}")
            sort_idx += 1

        elif stmt_cmd in (STMT_TERM_OR_DEF, STMT_LOCAL_DEF):
            if term_idx >= num_terms:
                raise ValueError(f"Term index {term_idx} exceeds num_terms={num_terms}")
            is_local = stmt_cmd == STMT_LOCAL_DEF
            is_def = term_is_def[term_idx]
            if is_local and not is_def:
                raise ValueError(f"STMT_LOCAL_DEF at 0x{stmt_start:x} references non-def term {term_idx}")
            if not is_def:
                if next_pos != inner_pos:
                    raise ValueError(f"Primitive STMT_TERM {term_idx} at 0x{stmt_start:x} has hidden trailing bytes")
                if pub_term_cursor >= base_terms:
                    raise ValueError(f"Forbidden post-base primitive STMT_TERM (term_idx={term_idx})")
            else:
                p = inner_pos
                saw_end = False
                while p < next_pos:
                    cmd_off = p
                    if buf[cmd_off] == PROOF_END:
                        p += 1
                        saw_end = True
                        break
                    c, _d, p = read_cmd(buf, p)
                    if c == PROOF_END:
                        raise ValueError(f"Malformed non-zero PROOF_END byte 0x{buf[cmd_off]:02x} in def {term_idx} at 0x{cmd_off:x}")
                    if c not in VALID_DEF_OPCODES:
                        raise ValueError(f"Illegal opcode 0x{c:02x} in def {term_idx} at 0x{cmd_off:x}")
                    if c == PROOF_SORRY:
                        sorry_locations.append({"kind": "def", "index": term_idx, "offset": cmd_off})
                if not saw_end or p != next_pos:
                    raise ValueError(
                        f"Malformed def proof stream termination in term {term_idx} "
                        f"(saw_end={saw_end}, 0x{p:x} != 0x{next_pos:x})"
                    )
            if not is_local:
                if pub_term_cursor >= len(mm0_term_decls):
                    raise ValueError(f"MMB has more public term/def declarations than {mm0_path}")
                mm0_tk, mm0_tn = mm0_term_decls[pub_term_cursor]
                exp_tk = "def" if is_def else "term"
                if mm0_tk != exp_tk:
                    raise ValueError(
                        f"MM0/MMB mismatch at public term #{pub_term_cursor}: "
                        f"MM0 has `{mm0_tk} {mm0_tn}`, MMB has `{exp_tk}`"
                    )
                pub_term_cursor += 1
            term_idx += 1

        elif stmt_cmd in (STMT_AXIOM, STMT_THM, STMT_LOCAL_THM):
            if thm_idx >= num_thms:
                raise ValueError(f"Theorem index {thm_idx} exceeds num_thms={num_thms}")
            is_axiom = stmt_cmd == STMT_AXIOM
            is_local = stmt_cmd == STMT_LOCAL_THM
            if is_local:
                decl_name = f"<local_thm_{thm_idx}>"
            else:
                if pub_thm_cursor >= len(mm0_decls):
                    raise ValueError(f"MMB has more public axioms/theorems than {mm0_path}")
                mm0_kind, decl_name = mm0_decls[pub_thm_cursor]
                expected_kind = "axiom" if is_axiom else "theorem"
                if mm0_kind != expected_kind:
                    raise ValueError(
                        f"MM0/MMB mismatch at public thm #{pub_thm_cursor}: "
                        f"MM0 has `{mm0_kind} {decl_name}`, MMB has `{expected_kind}`"
                    )
                if is_axiom and pub_thm_cursor >= len(base_axioms):
                    raise ValueError(f"Forbidden post-base STMT_AXIOM '{decl_name}' at public thm #{pub_thm_cursor}")
                pub_thm_cursor += 1

            allowed_ops = VALID_AXIOM_OPCODES if is_axiom else VALID_THM_OPCODES
            direct_calls: set[int] = set()
            p = inner_pos
            saw_end = False
            while p < next_pos:
                cmd_off = p
                if buf[cmd_off] == PROOF_END:
                    p += 1
                    saw_end = True
                    break
                c, d, p = read_cmd(buf, p)
                if c == PROOF_END:
                    raise ValueError(f"Malformed non-zero PROOF_END byte 0x{buf[cmd_off]:02x} in '{decl_name}' at 0x{cmd_off:x}")
                if c not in allowed_ops:
                    raise ValueError(
                        f"Illegal proof opcode 0x{c:02x} in {'axiom' if is_axiom else 'theorem'} "
                        f"'{decl_name}' at 0x{cmd_off:x}"
                    )
                if c == PROOF_SORRY:
                    sorry_locations.append({"kind": "thm", "name": decl_name, "index": thm_idx, "offset": cmd_off})
                elif c in (PROOF_THM, PROOF_THM_SAVE):
                    if d >= thm_idx:
                        raise ValueError(f"Forward theorem reference {d} >= {thm_idx} in '{decl_name}'")
                    direct_calls.add(d)
            if not saw_end or p != next_pos:
                raise ValueError(
                    f"Malformed proof stream termination in '{decl_name}' "
                    f"(saw_end={saw_end}, 0x{p:x} != 0x{next_pos:x})"
                )

            thm_records.append({
                "id": thm_idx,
                "name": decl_name,
                "kind": "axiom" if is_axiom else ("local_theorem" if is_local else "theorem"),
                "direct_calls": sorted(direct_calls),
            })
            thm_idx += 1

        else:
            raise ValueError(f"Unknown MMB statement opcode 0x{stmt_cmd:02x} at 0x{stmt_start:x}")

        pos = next_pos

    # Exhaustiveness checks matching verifier.c L800-802
    if sort_idx != num_sorts or sort_idx != len(seen_sorts):
        raise ValueError(
            f"Sort count mismatch: proof stream={sort_idx}, header={num_sorts}, mm0={len(seen_sorts)}"
        )
    if term_idx != num_terms or pub_term_cursor != len(mm0_term_decls):
        raise ValueError(
            f"Term count mismatch: proof stream={term_idx}, header={num_terms}, "
            f"pub_mmb={pub_term_cursor}, mm0={len(mm0_term_decls)}"
        )
    if thm_idx != num_thms or pub_thm_cursor != len(mm0_decls):
        raise ValueError(
            f"Theorem count mismatch: proof stream={thm_idx}, header={num_thms}, "
            f"pub_mmb={pub_thm_cursor}, mm0={len(mm0_decls)}"
        )

    # 4. Compute exact transitive axiom closure in topological order
    closures: list[set[str]] = []
    non_whitelist_axioms: list[str] = []
    for rec in thm_records:
        if rec["kind"] == "axiom":
            ax_set = {rec["name"]}
            if rec["name"] not in ZET_ALLOWED_AXIOMS:
                non_whitelist_axioms.append(rec["name"])
        else:
            ax_set = set()
            for cid in rec["direct_calls"]:
                ax_set |= closures[cid]
        closures.append(ax_set)
        rec["axioms"] = sorted(ax_set)
        rec["set_axioms"] = sorted(ax_set - FOL_AXIOMS)

    return {
        "mm0": str(mm0_path),
        "mmb": str(mmb_path),
        "frozen_spec": str(spec_path),
        "num_sorts": num_sorts,
        "num_terms": num_terms,
        "num_thms": num_thms,
        "sorry_count": len(sorry_locations),
        "sorry_locations": sorry_locations,
        "non_whitelist_axioms": non_whitelist_axioms,
        "theorems": thm_records,
    }


def _validate_axiom_names(names: list, ctx: str) -> set[str]:
    out: set[str] = set()
    for x in names:
        if not isinstance(x, str) or x not in ZET_ALLOWED_AXIOMS:
            raise ValueError(f"Unknown or non-whitelist axiom name {x!r} in {ctx}")
        out.add(x)
    return out


def resolve_budget_spec(spec) -> set[str]:
    """Resolve a budget entry from manifest with strict axiom-name validation."""
    if isinstance(spec, str):
        if spec not in NAMED_BUDGETS:
            raise ValueError(f"Unknown budget profile '{spec}' (valid: {sorted(NAMED_BUDGETS)})")
        return set(NAMED_BUDGETS[spec])
    if isinstance(spec, list):
        return _validate_axiom_names(spec, "budget list") | FOL_AXIOMS
    if isinstance(spec, dict):
        allowed_keys = {"base", "add", "without"}
        extra = set(spec.keys()) - allowed_keys
        if extra:
            raise ValueError(f"Unknown keys {sorted(extra)} in budget spec {spec!r}")
        base = resolve_budget_spec(spec.get("base", "ZFC"))
        add_raw = spec.get("add", [])
        without_raw = spec.get("without", [])
        if not isinstance(add_raw, list) or not isinstance(without_raw, list):
            raise ValueError(f"'add' and 'without' must be lists in budget spec {spec!r}")
        add = _validate_axiom_names(add_raw, "budget 'add'")
        without = _validate_axiom_names(without_raw, "budget 'without'")
        return (base | add) - without
    raise ValueError(f"Invalid budget specification: {spec!r}")


def main() -> int:
    ap = argparse.ArgumentParser(description="Independent Zero-Trust MMB Binary Axiom-Footprint Auditor")
    ap.add_argument("mm0", type=Path, help="Path to .mm0 specification file")
    ap.add_argument("mmb", type=Path, help="Path to .mmb binary proof file")
    ap.add_argument("--spec", type=Path, default=DEFAULT_SPEC_PATH, help="Frozen base spec .mm0 path")
    ap.add_argument("--sha256", type=Path, default=DEFAULT_SHA256_PATH, help="Frozen spec SHA-256 lockfile")
    ap.add_argument("--manifest", type=Path, default=None, help="JSON mapping theorem_name -> budget")
    ap.add_argument("--allow-partial-manifest", action="store_true",
                    help="Allow manifest to omit some public theorems (default: 100%% coverage required)")
    ap.add_argument("--json", action="store_true", help="Emit full JSON report")
    args = ap.parse_args()

    try:
        report = audit_mmb(args.mm0, args.mmb, spec_path=args.spec, sha256_path=args.sha256)
        failures: list[str] = []
        if report["sorry_count"] > 0:
            failures.append(f"Found {report['sorry_count']} Sorry (0x20) opcode(s): {report['sorry_locations']}")
        if report["non_whitelist_axioms"]:
            failures.append(f"Found non-whitelist axiom(s) outside zet_zfc.mm0: {report['non_whitelist_axioms']}")

        if args.manifest is not None:
            manifest = json.loads(args.manifest.read_text(encoding="utf-8"))
            if not isinstance(manifest, dict):
                raise ValueError("Budget manifest must be a JSON object mapping theorem names to budgets")
            by_name = {r["name"]: r for r in report["theorems"] if r["kind"] == "theorem"}
            if not args.allow_partial_manifest:
                uncovered = sorted(set(by_name.keys()) - set(manifest.keys()))
                if uncovered:
                    failures.append(
                        f"Manifest missing {len(uncovered)} public theorem(s): {uncovered} "
                        f"(100% coverage required; pass --allow-partial-manifest to opt out)"
                    )
            for thm_name, bspec in manifest.items():
                if thm_name not in by_name:
                    failures.append(f"Manifest theorem '{thm_name}' not found in verified MMB theorems")
                    continue
                allowed = resolve_budget_spec(bspec)
                actual = set(by_name[thm_name]["axioms"])
                exceeded = sorted(actual - allowed)
                if exceeded:
                    failures.append(
                        f"Budget violation in '{thm_name}': allowed={bspec!r}, exceeded axioms={exceeded}"
                    )
    except Exception as e:
        print(f"[AUDIT ERROR] {e}", file=sys.stderr)
        return 1

    report["passed"] = len(failures) == 0
    report["failures"] = failures

    if args.json:
        print(json.dumps(report, indent=2))
    else:
        thm_only = [r for r in report["theorems"] if r["kind"] == "theorem"]
        print(
            f"MMB Binary Audit: {len(thm_only)} public theorem(s), "
            f"{report['sorry_count']} sorry(s), {len(report['non_whitelist_axioms'])} non-whitelist axiom(s)"
        )
        for r in thm_only:
            tier_ax = ", ".join(r["set_axioms"]) if r["set_axioms"] else "(pure FOL)"
            print(f"  - {r['name']}: set_axioms=[{tier_ax}] (total_axioms={len(r['axioms'])})")
        if failures:
            for f in failures:
                print(f"  [FAIL] {f}", file=sys.stderr)
        else:
            print("  [PASS] All binary axiom & budget invariants verified.")

    return 0 if report["passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
