//! Mandatory Dual-Oracle Verification Runner:
//!   - Oracle 1: official read-only `tools/mm0-c` (Logical Soundness)
//!   - Oracle 2: independent `tools/audit_mmb_axioms.py` (Frozen Prefix + Binary Budget Soundness)

use std::fs::File;
use std::path::Path;
use std::process::{Command, Stdio};

#[derive(Debug)]
pub struct DualOracleResult {
    pub oracle2_stdout: String,
}

pub fn run_dual_oracles(
    mm0_c_bin: &Path,
    auditor_script: &Path,
    spec_mm0: &Path,
    spec_sha256: &Path,
    mm0_path: &Path,
    mmb_path: &Path,
    manifest_path: &Path,
) -> Result<DualOracleResult, String> {
    if !mm0_c_bin.is_file() {
        return Err(format!("Oracle 1 binary not found: {}", mm0_c_bin.display()));
    }
    if !auditor_script.is_file() {
        return Err(format!("Oracle 2 script not found: {}", auditor_script.display()));
    }

    // Oracle 1: `mm0-c <file.mmb> < <file.mm0>`
    let mm0_stdin = File::open(mm0_path)
        .map_err(|e| format!("failed to open '{}' for mm0-c stdin: {}", mm0_path.display(), e))?;
    let o1 = Command::new(mm0_c_bin)
        .arg(mmb_path)
        .stdin(Stdio::from(mm0_stdin))
        .output()
        .map_err(|e| format!("failed to execute Oracle 1 '{}': {}", mm0_c_bin.display(), e))?;
    if !o1.status.success() {
        let stderr = String::from_utf8_lossy(&o1.stderr);
        let stdout = String::from_utf8_lossy(&o1.stdout);
        return Err(format!(
            "Oracle 1 (`mm0-c`) REJECTED certificate (code {:?}):\n{}\n{}",
            o1.status.code(),
            stderr.trim(),
            stdout.trim()
        ));
    }

    // Oracle 2: `python3 audit_mmb_axioms.py <mm0> <mmb> --spec <spec> --sha256 <sha> --manifest <budget.json>`
    let o2 = Command::new("python3")
        .arg(auditor_script)
        .arg(mm0_path)
        .arg(mmb_path)
        .arg("--spec")
        .arg(spec_mm0)
        .arg("--sha256")
        .arg(spec_sha256)
        .arg("--manifest")
        .arg(manifest_path)
        .output()
        .map_err(|e| format!("failed to execute Oracle 2 '{}': {}", auditor_script.display(), e))?;
    let o2_stdout = String::from_utf8_lossy(&o2.stdout).to_string();
    let o2_stderr = String::from_utf8_lossy(&o2.stderr).to_string();
    if !o2.status.success() {
        return Err(format!(
            "Oracle 2 (`audit_mmb_axioms.py`) REJECTED certificate (code {:?}):\n{}\n{}",
            o2.status.code(),
            o2_stderr.trim(),
            o2_stdout.trim()
        ));
    }

    Ok(DualOracleResult { oracle2_stdout: o2_stdout })
}
