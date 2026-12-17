//! `zet` CLI — Strength-Budgeted Set-Theoretic Proof Language Compiler, Dual-Oracle Verifier & LSP.

use std::env as stdenv;
use std::path::PathBuf;
use std::process;

use zet::{build_with_cache, compile_file, verify_with_cache, ZetToolchain};

const USAGE: &str = "\
zet 0.4.0 — Strength-Budgeted First-Order Set-Theoretic Proof Language

USAGE:
  zet check    <file.zet> [--root <dir>]
  zet build    <file.zet> --out-dir <dir> [--cache-dir <dir>] [--root <dir>]
  zet verify   <file.zet> [--out-dir <dir>] [--cache-dir <dir>] [--root <dir>]
  zet audit    <file.zet> [--root <dir>]
  zet clusters <file.zet> [--root <dir>]
  zet lsp      [--root <dir>]
  zet --help | -h

COMMANDS:
  check     Parse, elaborate, and statically enforce axiom strength budgets.
  build     Compile to deterministic <stem>.mm0, <stem>.mmb, and <stem>.budget.json.
  verify    Build and verify via MANDATORY Dual-Oracle (tools/mm0-c + tools/audit_mmb_axioms.py).
  audit     Print per-theorem minimal tier, declared bound, and exact set-axiom footprint.
  clusters  Print registered SB-STC soft types, clusters, instances, @[simp], and def_unique rules.
  lsp       Start the LSP 3.17 JSON-RPC 2.0 language server over stdin/stdout.

OPTIONS:
  --out-dir <dir>     Output directory for emitted .mm0 / .mmb / .budget.json artifacts.
  --cache-dir <dir>   SHA-256-verified incremental build cache (verify still runs Dual-Oracle!).
  --root <dir>        Explicit Zet toolchain root (spec/zet_zfc.mm0, tools/mm0-c, tools/audit_mmb_axioms.py).
  -h, --help          Print this help message.
";

fn take_flag_value(args: &[String], idx: &mut usize, flag: &str) -> Result<PathBuf, String> {
    if *idx + 1 >= args.len() {
        return Err(format!("missing value for option '{}'", flag));
    }
    let val = &args[*idx + 1];
    if val.starts_with('-') {
        return Err(format!("expected path after '{}', got flag '{}'", flag, val));
    }
    *idx += 2;
    Ok(PathBuf::from(val))
}

fn run() -> Result<i32, String> {
    let args: Vec<String> = stdenv::args().skip(1).collect();
    if args.is_empty() || args[0] == "-h" || args[0] == "--help" {
        print!("{}", USAGE);
        return Ok(0);
    }
    let cmd = args[0].as_str();
    if !matches!(cmd, "check" | "build" | "verify" | "audit" | "clusters" | "lsp") {
        return Err(format!("unknown subcommand '{}'\n\n{}", cmd, USAGE));
    }

    let mut file: Option<PathBuf> = None;
    let mut out_dir: Option<PathBuf> = None;
    let mut cache_dir: Option<PathBuf> = None;
    let mut root_dir: Option<PathBuf> = None;
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                print!("{}", USAGE);
                return Ok(0);
            }
            "--out-dir" => {
                if !matches!(cmd, "build" | "verify") {
                    return Err(format!("'--out-dir' is not valid for 'zet {}'", cmd));
                }
                if out_dir.is_some() {
                    return Err("duplicate '--out-dir' option".into());
                }
                out_dir = Some(take_flag_value(&args, &mut i, "--out-dir")?);
            }
            "--cache-dir" => {
                if !matches!(cmd, "build" | "verify") {
                    return Err(format!("'--cache-dir' is not valid for 'zet {}'", cmd));
                }
                if cache_dir.is_some() {
                    return Err("duplicate '--cache-dir' option".into());
                }
                cache_dir = Some(take_flag_value(&args, &mut i, "--cache-dir")?);
            }
            "--root" => {
                if root_dir.is_some() {
                    return Err("duplicate '--root' option".into());
                }
                root_dir = Some(take_flag_value(&args, &mut i, "--root")?);
            }
            other if other.starts_with('-') => {
                return Err(format!("unknown option '{}'", other));
            }
            pos => {
                if cmd == "lsp" {
                    return Err(format!("'zet lsp' takes no positional arguments (got '{}')", pos));
                }
                if file.is_some() {
                    return Err(format!("unexpected extra positional argument '{}'", pos));
                }
                file = Some(PathBuf::from(pos));
                i += 1;
            }
        }
    }

    if cmd == "lsp" {
        return Ok(zet::lsp::run_stdio_lsp(root_dir.as_deref()));
    }

    let entry = file.ok_or_else(|| format!("missing input <file.zet> for 'zet {}'", cmd))?;

    match cmd {
        "check" => {
            let env = compile_file(&entry)?;
            let def_cnt = env.terms.iter().filter(|t| !t.is_base).count();
            let thm_cnt = env.thms.iter().filter(|t| !t.is_base).count();
            println!(
                "OK [check]: {} ({} defs, {} theorems statically verified)",
                entry.display(),
                def_cnt,
                thm_cnt
            );
            Ok(0)
        }
        "build" => {
            let dir = out_dir.ok_or_else(|| "'zet build' requires --out-dir <dir>".to_string())?;
            let tc = ZetToolchain::discover(root_dir.as_deref())?;
            let (def_cnt, thm_cnt, arts, cache_hit) =
                build_with_cache(&entry, &dir, cache_dir.as_deref(), &tc)?;
            let cache_note = match cache_dir {
                Some(_) if cache_hit => " (cache: HIT)",
                Some(_) => " (cache: MISS)",
                None => "",
            };
            println!(
                "OK [build]:{} ({} defs, {} theorems)\n  mm0      = {}\n  mmb      = {}\n  manifest = {}",
                cache_note,
                def_cnt,
                thm_cnt,
                arts.mm0_path.display(),
                arts.mmb_path.display(),
                arts.manifest_path.display()
            );
            Ok(0)
        }
        "verify" => {
            let tc = ZetToolchain::discover(root_dir.as_deref())?;
            let (def_cnt, thm_cnt, arts, res, cache_hit) =
                verify_with_cache(&entry, out_dir.as_deref(), cache_dir.as_deref(), &tc)?;
            let cache_note = match cache_dir {
                Some(_) if cache_hit => " (cache: HIT, Dual-Oracle re-verified)",
                Some(_) => " (cache: MISS)",
                None => "",
            };
            println!(
                "PASS [Dual-Oracle]: {} ({} defs, {} theorems){}\n  Oracle 1 (mm0-c)            : PASS\n  Oracle 2 (audit_mmb_axioms) : PASS",
                entry.display(),
                def_cnt,
                thm_cnt,
                cache_note
            );
            if let Some(a) = arts {
                println!(
                    "  Artifacts:\n    mm0      = {}\n    mmb      = {}\n    manifest = {}",
                    a.mm0_path.display(),
                    a.mmb_path.display(),
                    a.manifest_path.display()
                );
            }
            if !res.oracle2_stdout.trim().is_empty() {
                for line in res.oracle2_stdout.lines() {
                    println!("  [oracle2] {}", line);
                }
            }
            Ok(0)
        }
        "audit" => {
            let env = compile_file(&entry)?;
            println!("Theorem Axiom-Strength Audit: {}", entry.display());
            println!("{:<28} {:<10} {:<26} {}", "THEOREM", "MIN_TIER", "DECLARED_BOUND", "ACTUAL_SET_AXIOMS");
            println!("{}", "-".repeat(88));
            for th in &env.thms {
                if th.is_base || th.is_axiom {
                    continue;
                }
                let set_axs = th.actual_axioms.set_axiom_names();
                let set_str = if set_axs.is_empty() {
                    "(FOL only)".to_string()
                } else {
                    set_axs.join(", ")
                };
                let decl_str = format!("{}", th.declared_budget);
                println!(
                    "{:<28} {:<10} {:<26} {}",
                    th.name,
                    th.actual_axioms.minimal_tier_name(),
                    decl_str,
                    set_str
                );
            }
            Ok(0)
        }
        "clusters" => {
            let env = compile_file(&entry)?;
            println!("SB-STC Registry Audit: {}", entry.display());
            println!(
                "  Soft types ({}): {}",
                env.registry.soft_types.len(),
                env.registry.soft_types.keys().cloned().collect::<Vec<_>>().join(", ")
            );
            println!("  Unique defs ({}):", env.registry.unique_defs.len());
            for u in env.registry.unique_defs.values() {
                println!("    - {} (eu={}) : {}", u.def_name, u.eu_thm_name, u.axioms);
            }
            println!("  Clusters & instances ({}):", env.registry.rules.len());
            for r in &env.registry.rules {
                println!("    - [{:?}] {} : {}", r.kind, r.thm_name, r.axioms);
            }
            println!("  @[simp] lemmas ({}):", env.registry.simp_rules.len());
            for s in &env.registry.simp_rules {
                println!("    - {} : {}", s.thm_name, s.axioms);
            }
            Ok(0)
        }
        _ => unreachable!(),
    }
}

fn main() {
    match run() {
        Ok(code) if code == 0 => {}
        Ok(code) => process::exit(code),
        Err(err) => {
            eprintln!("error: {}", err);
            process::exit(1);
        }
    }
}
