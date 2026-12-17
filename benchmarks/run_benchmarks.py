#!/usr/bin/env python3
"""Reproducible same-machine benchmark harness for Zet vs Lean 4 (and verified
Metamath/set.mm0 specification-only comparison).

Zero external dependencies (Python stdlib only). Never fabricates timings for
tools not installed locally.
"""

import argparse
import hashlib
import json
import os
import platform
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ZET_BIN = ROOT / "target" / "release" / "zet"
MM0_C = ROOT / "tools" / "mm0-c"
AUDITOR = ROOT / "tools" / "audit_mmb_axioms.py"
SPEC_MM0 = ROOT / "spec" / "zet_zfc.mm0"
SPEC_SHA = ROOT / "spec" / "zet_zfc.sha256"

ZET_TARGETS = [
    ("01_fol", "stdlib/01_fol.zet"),
    ("02_cantor", "stdlib/02_cantor.zet"),
    ("05_tagged_structures_and_budget_demo", "stdlib/05_tagged_structures_and_budget_demo.zet"),
    ("06_auto_demo", "stdlib/06_auto_demo.zet"),
    ("stdset", "stdlib/stdset.zet"),
]

LEAN_TARGETS = [
    ("bench_cantor", "benchmarks/lean4/bench_cantor.lean"),
    ("bench_numbers", "benchmarks/lean4/bench_numbers.lean"),
    ("bench_sets_peano", "benchmarks/lean4/bench_sets_peano.lean"),
]


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run_capture(cmd, stdin_path=None):
    t0 = time.perf_counter()
    if stdin_path is not None:
        with open(stdin_path, "rb") as fh:
            r = subprocess.run(cmd, stdin=fh, capture_output=True, text=True)
    else:
        r = subprocess.run(cmd, capture_output=True, text=True)
    dt_ms = (time.perf_counter() - t0) * 1000.0
    if r.returncode != 0:
        raise RuntimeError(f"Command failed (rc={r.returncode}): {cmd}\nSTDOUT:\n{r.stdout}\nSTDERR:\n{r.stderr}")
    return dt_ms, r.stdout, r.stderr


def summarize(samples_ms):
    return {
        "n": len(samples_ms),
        "min_ms": round(min(samples_ms), 2),
        "median_ms": round(statistics.median(samples_ms), 2),
        "mean_ms": round(statistics.mean(samples_ms), 2),
        "max_ms": round(max(samples_ms), 2),
    }


def resolve_lean_bin():
    lean_bin = shutil.which("lean")
    if not lean_bin:
        return None
    prefix = first_line([lean_bin, "--print-prefix"])
    if prefix:
        direct = Path(prefix) / "bin" / "lean"
        if direct.is_file():
            return str(direct)
    return lean_bin


def first_line(cmd):
    try:
        r = subprocess.run(cmd, capture_output=True, text=True)
        txt = (r.stdout or r.stderr).strip().splitlines()
        return txt[0] if txt else ""
    except OSError:
        return ""


def collect_env_info():
    cpu = platform.processor()
    mem_bytes = None
    if sys.platform == "darwin":
        cpu = first_line(["sysctl", "-n", "machdep.cpu.brand_string"]) or cpu
        mb = first_line(["sysctl", "-n", "hw.memsize"])
        if mb.isdigit():
            mem_bytes = int(mb)
    mm0_c_loc = sum(
        len(p.read_text(encoding="utf-8", errors="replace").splitlines())
        for p in sorted((ROOT / "vendor" / "mm0" / "mm0-c").glob("*.c"))
    )
    set_mm0 = ROOT / "vendor" / "mm0" / "examples" / "set.mm0"
    set_mm0_info = None
    if set_mm0.is_file():
        lines = set_mm0.read_text(encoding="utf-8").splitlines()
        axioms = [
            m.group(1)
            for ln in lines
            if (m := re.match(r"^\s*axiom\s+([A-Za-z0-9_]+)", ln))
        ]
        set_mm0_info = {
            "path": "vendor/mm0/examples/set.mm0",
            "bytes": set_mm0.stat().st_size,
            "lines": len(lines),
            "axiom_count": len(axioms),
            "axioms": axioms,
        }

    lean_bin = resolve_lean_bin()
    lean_ver = first_line([lean_bin, "--version"]) if lean_bin else None
    lean_shared_bytes = None
    if lean_bin:
        prefix = first_line([lean_bin, "--print-prefix"])
        if prefix:
            for cand in [
                Path(prefix) / "lib" / "lean" / "libleanshared.dylib",
                Path(prefix) / "lib" / "lean" / "libleanshared.so",
            ]:
                if cand.is_file():
                    lean_shared_bytes = cand.stat().st_size
                    break

    return {
        "os": platform.platform(),
        "machine": platform.machine(),
        "cpu": cpu,
        "memory_bytes": mem_bytes,
        "python": platform.python_version(),
        "cargo": first_line(["cargo", "--version"]),
        "clang": first_line(["clang", "--version"]),
        "zet_version": first_line([str(ZET_BIN), "--help"]),
        "tcb": {
            "spec_mm0_bytes": SPEC_MM0.stat().st_size,
            "spec_mm0_lines": len(SPEC_MM0.read_text(encoding="utf-8").splitlines()),
            "spec_mm0_sha256": sha256_file(SPEC_MM0),
            "mm0_c_binary_bytes": MM0_C.stat().st_size,
            "mm0_c_source_c_lines": mm0_c_loc,
            "audit_py_bytes": AUDITOR.stat().st_size,
            "audit_py_lines": len(AUDITOR.read_text(encoding="utf-8").splitlines()),
            "audit_py_sha256": sha256_file(AUDITOR),
            "audit_runtime_note": "Oracle 2 executes under the host Python 3 interpreter.",
        },
        "lean4": {
            "installed": lean_bin is not None,
            "version": lean_ver,
            "libleanshared_bytes": lean_shared_bytes,
            "size_note": (
                "libleanshared bundles the full Lean 4 compiler, elaborator, tactic framework, "
                "LSP, and runtime alongside the kernel; it is NOT comparable 1:1 with kernel-only LOC."
            ),
        },
        "metamath": {
            "installed": shutil.which("metamath") is not None,
            "note": (
                "metamath CLI and set.mm are not installed locally; no Metamath timings are reported. "
                "Specification comparison uses the pinned vendor/mm0/examples/set.mm0 file only."
            ),
            "vendor_set_mm0": set_mm0_info,
        },
    }


def bench_zet(runs: int, warmup: int):
    results = []
    with tempfile.TemporaryDirectory(prefix="zet_bench_") as td_s:
        td = Path(td_s)
        for name, rel in ZET_TARGETS:
            src = ROOT / rel
            out_dir = td / f"out_{name}"
            warm_cache = td / f"warm_cache_{name}"

            # Cold `zet verify --cache-dir` (fresh empty cache each iteration)
            cold_samples = []
            defs = thms = 0
            for i in range(warmup + runs):
                cc = td / f"cold_cache_{name}_{i}"
                dt, stdout, _ = run_capture(
                    [str(ZET_BIN), "verify", str(src), "--out-dir", str(out_dir), "--cache-dir", str(cc)]
                )
                assert "(cache: MISS)" in stdout, f"expected MISS on cold run of {name}"
                if i == 0:
                    m = re.search(r"\((\d+)\s+defs,\s+(\d+)\s+theorems\)", stdout)
                    if m:
                        defs, thms = int(m.group(1)), int(m.group(2))
                if i >= warmup:
                    cold_samples.append(dt)
                shutil.rmtree(cc, ignore_errors=True)

            # Populate warm cache once, then measure warm `zet verify --cache-dir`
            _, s_seed, _ = run_capture(
                [str(ZET_BIN), "verify", str(src), "--out-dir", str(out_dir), "--cache-dir", str(warm_cache)]
            )
            assert "(cache: MISS)" in s_seed
            warm_samples = []
            for i in range(warmup + runs):
                dt, stdout, _ = run_capture(
                    [str(ZET_BIN), "verify", str(src), "--cache-dir", str(warm_cache)]
                )
                assert "(cache: HIT, Dual-Oracle re-verified)" in stdout, f"expected HIT on warm run of {name}"
                if i >= warmup:
                    warm_samples.append(dt)

            mm0_p = out_dir / f"{name}.mm0"
            mmb_p = out_dir / f"{name}.mmb"
            man_p = out_dir / f"{name}.budget.json"

            # Isolated Oracle 1 (`mm0-c`)
            o1_samples = []
            for i in range(warmup + runs):
                dt, _, _ = run_capture([str(MM0_C), str(mmb_p)], stdin_path=mm0_p)
                if i >= warmup:
                    o1_samples.append(dt)

            # Isolated Oracle 2 (`audit_mmb_axioms.py`)
            o2_samples = []
            for i in range(warmup + runs):
                dt, _, _ = run_capture([
                    sys.executable,
                    str(AUDITOR),
                    str(mm0_p),
                    str(mmb_p),
                    "--spec", str(SPEC_MM0),
                    "--sha256", str(SPEC_SHA),
                    "--manifest", str(man_p),
                ])
                if i >= warmup:
                    o2_samples.append(dt)

            results.append({
                "name": name,
                "path": rel,
                "defs": defs,
                "theorems": thms,
                "artifacts": {
                    "mm0_bytes": mm0_p.stat().st_size,
                    "mmb_bytes": mmb_p.stat().st_size,
                    "manifest_bytes": man_p.stat().st_size,
                    "mm0_sha256": sha256_file(mm0_p),
                    "mmb_sha256": sha256_file(mmb_p),
                    "manifest_sha256": sha256_file(man_p),
                },
                "cold_verify": summarize(cold_samples),
                "warm_verify": summarize(warm_samples),
                "oracle1_mm0c": summarize(o1_samples),
                "oracle2_audit": summarize(o2_samples),
            })
    return results


def bench_lean(runs: int, warmup: int):
    lean_bin = resolve_lean_bin()
    if not lean_bin:
        return []
    results = []
    for name, rel in LEAN_TARGETS:
        src = ROOT / rel
        samples = []
        axioms_out = ""
        for i in range(warmup + runs):
            dt, stdout, _ = run_capture([lean_bin, str(src)])
            if i == 0:
                axioms_out = stdout.strip()
            if i >= warmup:
                samples.append(dt)
        results.append({
            "name": name,
            "path": rel,
            "lines": len(src.read_text(encoding="utf-8").splitlines()),
            "cold_lean_check": summarize(samples),
            "print_axioms_stdout": axioms_out.splitlines(),
        })
    return results


def render_markdown(data) -> str:
    env = data["environment"]
    tcb = env["tcb"]
    lines = [
        "# Zet Cross-System Benchmark Report",
        "",
        "Generated reproducibly via `python3 benchmarks/run_benchmarks.py` (no fabricated numbers).",
        "",
        "## 1. Host Environment & Methodology",
        "",
        f"- **OS / Arch**: `{env['os']}` (`{env['machine']}`)",
        f"- **CPU**: `{env['cpu']}`",
        f"- **RAM**: `{env['memory_bytes'] // (1024**3)} GiB`" if env["memory_bytes"] else "- **RAM**: unknown",
        f"- **Zet**: `{env['zet_version']}` (`--release`, `{env['cargo']}`)",
        f"- **C compiler**: `{env['clang']}`",
        f"- **Python (Oracle 2 runtime)**: `{env['python']}`",
        f"- **Lean 4**: `{env['lean4']['version']}`" if env["lean4"]["installed"] else "- **Lean 4**: not installed",
        f"- **Metamath**: not installed locally (no timings reported; spec-only comparison against pinned `vendor/mm0/examples/set.mm0`)" if not env["metamath"]["installed"] else "- **Metamath**: installed",
        f"- **Protocol**: `{data['config']['warmup']}` warmup run(s) + `{data['config']['runs']}` measured run(s) per target using `time.perf_counter()`.",
        "",
        "### Methodological Caveats",
        "1. **Zet vs Lean 4 are not identical proof-obligation sizes or logics**: Zet targets classical first-order set theory (27 axioms, compiled to standalone `.mmb` bytecode verified by two external subprocesses), whereas Lean 4 checks dependent type theory (CIC) in-process against precompiled `.olean` core libraries.",
        "2. **Zet `warm verify` still runs BOTH oracles**: `zet verify --cache-dir` skips Rust parsing/elaboration on cache hit, verifies sidecar SHA-256s, and **still** executes both `tools/mm0-c` and `tools/audit_mmb_axioms.py`.",
        "3. **Binary size is not kernel-only LOC**: `libleanshared.dylib` bundles Lean 4's full compiler, elaborator, tactic framework, LSP, and runtime, whereas `tools/mm0-c` is strictly a standalone `.mm0`/`.mmb` verifier (and Oracle 2 runs on the host Python 3 interpreter).",
        "",
        "## 2. Trusted Computing Base (TCB) Measurements",
        "",
        "| Component | Size | Notes |",
        "|---|---:|---|",
        f"| `spec/zet_zfc.mm0` | {tcb['spec_mm0_lines']} lines ({tcb['spec_mm0_bytes']:,} B) | Frozen 27-axiom basis (`{tcb['spec_mm0_sha256'][:12]}...`) |",
        f"| `tools/mm0-c` (Oracle 1) | {tcb['mm0_c_source_c_lines']:,} C lines ({tcb['mm0_c_binary_bytes']:,} B bin) | Read-only upstream `digama0/mm0 @ d2ba6e7d` |",
        f"| `tools/audit_mmb_axioms.py` (Oracle 2) | {tcb['audit_py_lines']} Py lines ({tcb['audit_py_bytes']:,} B) | Standalone auditor (`{tcb['audit_py_sha256'][:12]}...`), runs on Python 3 |",
    ]
    if env["lean4"]["libleanshared_bytes"]:
        mb = env["lean4"]["libleanshared_bytes"] / (1024 * 1024)
        lines.append(f"| Lean 4 `libleanshared` (full toolchain lib) | {mb:.1f} MiB ({env['lean4']['libleanshared_bytes']:,} B) | Full compiler + elaborator + kernel + LSP (not kernel-only) |")
    lines += [
        "",
        "## 3. Zet `v0.4.0` Verification Timings (median ms)",
        "",
        "| Module | Defs | Thms | `.mmb` (B) | Cold `zet verify` | Warm `zet verify` | Oracle 1 (`mm0-c`) | Oracle 2 (`audit`) |",
        "|---|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for r in data["zet"]:
        lines.append(
            f"| `{r['name']}` | {r['defs']} | {r['theorems']} | {r['artifacts']['mmb_bytes']:,} | "
            f"{r['cold_verify']['median_ms']:.2f} ms | {r['warm_verify']['median_ms']:.2f} ms | "
            f"{r['oracle1_mm0c']['median_ms']:.2f} ms | {r['oracle2_audit']['median_ms']:.2f} ms |"
        )
    lines += [
        "",
        "### Artifact SHA-256 Digests",
        "",
        "| Module | `.budget.json` | `.mm0` | `.mmb` |",
        "|---|---|---|---|",
    ]
    for r in data["zet"]:
        a = r["artifacts"]
        lines.append(f"| `{r['name']}` | `{a['manifest_sha256']}` | `{a['mm0_sha256']}` | `{a['mmb_sha256']}` |")

    if data["lean4"]:
        lines += [
            "",
            "## 4. Lean 4 Same-Machine Reference Tasks (median ms, cold `lean <file>`)",
            "",
            "| File | Lines | Median (ms) | Min / Max (ms) |",
            "|---|---:|---:|---:|",
        ]
        for r in data["lean4"]:
            s = r["cold_lean_check"]
            lines.append(f"| `{r['name']}.lean` | {r['lines']} | {s['median_ms']:.2f} ms | {s['min_ms']:.2f} / {s['max_ms']:.2f} ms |")
        lines += ["", "### Observed `#print axioms` Output", "", "```text"]
        for r in data["lean4"]:
            lines.append(f"--- {r['name']}.lean ---")
            lines.extend(r["print_axioms_stdout"])
        lines += ["```"]

    sm = env["metamath"]["vendor_set_mm0"]
    lines += [
        "",
        "## 5. Axiom-Basis Comparison (Zet `spec/zet_zfc.mm0` vs Pinned `vendor/mm0/examples/set.mm0`)",
        "",
        "> **Note**: `metamath` CLI and `set.mm` are not installed on this host, so **no Metamath timing numbers** are claimed. The comparison below inspects only the pinned read-only `vendor/mm0/examples/set.mm0` file in this repository.",
        "",
        "| Property | `spec/zet_zfc.mm0` (Zet) | `vendor/mm0/examples/set.mm0` |",
        "|---|---|---|",
        f"| Size | {tcb['spec_mm0_lines']} lines ({tcb['spec_mm0_bytes']:,} B) | {sm['lines']} lines ({sm['bytes']:,} B) |" if sm else "| Size | 133 lines | n/a |",
        f"| Primitive axioms | 27 (14 FOL + 13 Set/LC) | {sm['axiom_count']} |" if sm else "| Primitive axioms | 27 | n/a |",
        "| Primitive `ax_emp`, `ax_pair`, `ax_sep` | Yes (separates `BST` and `Z` from `ZF`) | No (derived from `ax_rep` / `ax_pow` / `ax_un`) |",
        "| `ax_ac` encoding | Kuratowski ordered-pair choice function (`wopair`) | Unordered witness `E. w (w es. x /\\ y es. w /\\ z es. w)` |",
        "| Large-cardinal ladder (`Inacc1`, `Inacc2`, `TG`) | Opt-in (`ax_inacc1`, `ax_inacc2`, `ax_tg`) | Not declared |",
        "| Extra `sort class` (`ax_8b`, `ax_clab`) | No (pure 1-sorted `set` + `wff`) | Yes |",
        "",
    ]
    return "\n".join(lines)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--runs", type=int, default=5)
    ap.add_argument("--warmup", type=int, default=1)
    ap.add_argument("--skip-lean", action="store_true")
    ap.add_argument("--out-json", type=Path, default=None)
    ap.add_argument("--out-md", type=Path, default=None)
    args = ap.parse_args()

    if not ZET_BIN.is_file():
        sys.exit(f"Release binary not found at {ZET_BIN}; run `cargo build --release` first.")

    data = {
        "config": {"runs": args.runs, "warmup": args.warmup, "skip_lean": args.skip_lean},
        "environment": collect_env_info(),
        "zet": bench_zet(args.runs, args.warmup),
        "lean4": [] if args.skip_lean else bench_lean(args.runs, args.warmup),
    }

    if args.out_json:
        args.out_json.parent.mkdir(parents=True, exist_ok=True)
        args.out_json.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    if args.out_md:
        args.out_md.parent.mkdir(parents=True, exist_ok=True)
        args.out_md.write_text(render_markdown(data), encoding="utf-8")

    for r in data["zet"]:
        print(
            f"[zet] {r['name']:36s} {r['defs']:3d}d {r['theorems']:3d}t "
            f"cold={r['cold_verify']['median_ms']:7.2f}ms "
            f"warm={r['warm_verify']['median_ms']:6.2f}ms "
            f"o1={r['oracle1_mm0c']['median_ms']:5.2f}ms "
            f"o2={r['oracle2_audit']['median_ms']:6.2f}ms"
        )
    for r in data["lean4"]:
        print(f"[lean4] {r['name']:34s} cold={r['cold_lean_check']['median_ms']:7.2f}ms")


if __name__ == "__main__":
    main()
