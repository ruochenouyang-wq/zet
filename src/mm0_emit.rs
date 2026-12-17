//! Deterministic `.mm0` specification and `.budget.json` manifest emitter.
//!
//! Guarantees that emitted `.mm0` files begin BYTE-FOR-BYTE with frozen `spec/zet_zfc.mm0`
//! and append ONLY conservative `def` and proven `theorem` declarations.

use std::path::Path;
use crate::env::{DeclRef, Env, KExpr, TermDecl, ThmDecl};

fn fmt_mm0_expr(env: &Env, e: &KExpr, var_names: &[String], dum_names: &[String]) -> String {
    match e {
        KExpr::Var(i) => var_names[*i as usize].clone(),
        KExpr::Dummy(i, _) => dum_names[*i as usize].clone(),
        KExpr::App(tid, args) => {
            let td = &env.terms[*tid as usize];
            let f = |sub: &KExpr| fmt_mm0_expr(env, sub, var_names, dum_names);
            match td.name.as_str() {
                "wi" => format!("({} -> {})", f(&args[0]), f(&args[1])),
                "wn" => format!("(~ {})", f(&args[0])),
                "wb" => format!("({} <-> {})", f(&args[0]), f(&args[1])),
                "wa" => format!("({} /\\ {})", f(&args[0]), f(&args[1])),
                "wo" => format!("({} \\/ {})", f(&args[0]), f(&args[1])),
                "wal" => format!("(A. {} {})", f(&args[0]), f(&args[1])),
                "wex" => format!("(E. {} {})", f(&args[0]), f(&args[1])),
                "weu" => format!("(E! {} {})", f(&args[0]), f(&args[1])),
                "weq" => format!("({} =s {})", f(&args[0]), f(&args[1])),
                "wel" => format!("({} es. {})", f(&args[0]), f(&args[1])),
                other => {
                    if args.is_empty() {
                        other.to_string()
                    } else {
                        let parts: Vec<String> = args.iter().map(f).collect();
                        format!("({} {})", other, parts.join(" "))
                    }
                }
            }
        }
    }
}

fn fmt_mm0_binders(args: &[crate::env::Binder], dummies: &[String]) -> (String, Vec<String>) {
    let mut bv_names: Vec<String> = Vec::new();
    let mut parts: Vec<String> = Vec::new();
    for b in args {
        if b.bound {
            bv_names.push(b.name.clone());
            parts.push(format!("{{{}: {}}}", b.name, b.sort.as_mm0()));
        } else {
            let mut dep_names = Vec::new();
            for (bit, bv) in bv_names.iter().enumerate() {
                if (b.deps & (1u64 << bit)) != 0 {
                    dep_names.push(bv.as_str());
                }
            }
            if dep_names.is_empty() {
                parts.push(format!("({}: {})", b.name, b.sort.as_mm0()));
            } else {
                parts.push(format!("({}: {} {})", b.name, b.sort.as_mm0(), dep_names.join(" ")));
            }
        }
    }
    for d in dummies {
        parts.push(format!("{{.{}: set}}", d));
    }
    let joined = if parts.is_empty() {
        String::new()
    } else {
        format!(" {}", parts.join(" "))
    };
    (joined, bv_names)
}

fn emit_def_mm0(env: &Env, td: &TermDecl) -> String {
    let (dummies, body) = td.def_body.as_ref().expect("post-base term must be a def");
    let (binders_str, bv_names) = fmt_mm0_binders(&td.args, dummies);
    let var_names: Vec<String> = td.args.iter().map(|b| b.name.clone()).collect();
    let mut ret_dep_names = Vec::new();
    for (bit, bv) in bv_names.iter().enumerate() {
        if (td.ret_deps & (1u64 << bit)) != 0 {
            ret_dep_names.push(bv.as_str());
        }
    }
    let ret_str = if ret_dep_names.is_empty() {
        td.ret_sort.as_mm0().to_string()
    } else {
        format!("{} {}", td.ret_sort.as_mm0(), ret_dep_names.join(" "))
    };
    let body_str = fmt_mm0_expr(env, body, &var_names, dummies);
    format!("def {}{}: {} = $ {} $;\n", td.name, binders_str, ret_str, body_str)
}

fn emit_thm_mm0(env: &Env, th: &ThmDecl) -> String {
    let (binders_str, _bv_names) = fmt_mm0_binders(&th.args, &[]);
    let var_names: Vec<String> = th.args.iter().map(|b| b.name.clone()).collect();
    let mut stmt = format!("theorem {}{}:", th.name, binders_str);
    for (_hname, hf) in &th.hyps {
        let hs = fmt_mm0_expr(env, hf, &var_names, &[]);
        stmt.push_str(&format!(" $ {} $ >", hs));
    }
    let cs = fmt_mm0_expr(env, &th.concl, &var_names, &[]);
    stmt.push_str(&format!(" $ {} $;\n", cs));
    stmt
}

/// Emit complete `.mm0` bytes starting BYTE-FOR-BYTE with frozen `spec_path`.
pub fn emit_mm0(env: &Env, spec_path: &Path) -> Result<Vec<u8>, String> {
    let mut bytes = std::fs::read(spec_path)
        .map_err(|e| format!("failed to read frozen spec '{}': {}", spec_path.display(), e))?;
    let mut suffix = String::new();
    if !env.post_base_order.is_empty() {
        suffix.push_str("\n-- =============================================================================\n");
        suffix.push_str("-- Zet Compiled Conservative Definitions & Proven Theorems\n");
        suffix.push_str("-- =============================================================================\n");
    }
    for &dref in &env.post_base_order {
        match dref {
            DeclRef::Term(tid) => suffix.push_str(&emit_def_mm0(env, &env.terms[tid as usize])),
            DeclRef::Thm(thid) => suffix.push_str(&emit_thm_mm0(env, &env.thms[thid as usize])),
        }
    }
    bytes.extend_from_slice(suffix.as_bytes());
    Ok(bytes)
}

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out
}

/// Emit deterministic sorted `.budget.json` manifest covering 100% of post-base public theorems.
pub fn emit_budget_manifest(env: &Env) -> String {
    let mut entries: Vec<(&str, String)> = Vec::new();
    for th in &env.thms {
        if !th.is_base && !th.is_axiom {
            entries.push((&th.name, th.declared_budget.to_manifest_json()));
        }
    }
    entries.sort_by(|a, b| a.0.cmp(b.0));
    let mut out = String::from("{\n");
    for (idx, (name, bjson)) in entries.iter().enumerate() {
        let comma = if idx + 1 < entries.len() { "," } else { "" };
        out.push_str(&format!("  \"{}\": {}{}\n", json_escape(name), bjson, comma));
    }
    out.push_str("}\n");
    out
}
