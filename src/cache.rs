//! Zero-dependency FIPS 180-4 SHA-256 and tamper-resistant incremental build cache.
//!
//! Cache key incorporates:
//!   - compiler version (`CARGO_PKG_VERSION`) + cache format tag
//!   - SHA-256 of frozen `spec/zet_zfc.mm0`, `tools/mm0-c`, `tools/audit_mmb_axioms.py`
//!   - ordered list of `(canonical_path, content_sha256)` for the entry `.zet` file and
//!     every transitively imported `.zet` module (in deterministic sorted order)
//!
//! Every cache hit verifies the SHA-256 of `.mm0`, `.mmb`, and `.budget.json` against
//! the sidecar `<key>.meta.json` before restoring; any mismatch discards the entry and
//! triggers a fresh build. Moreover, `zet verify --cache-dir` ALWAYS executes BOTH
//! Oracle 1 (`mm0-c`) and Oracle 2 (`audit_mmb_axioms.py`) on the restored artifacts.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use crate::json::{parse_json, Json};
use crate::{BuildArtifacts, ZetToolchain};

use std::sync::atomic::{AtomicU64, Ordering};

static CACHE_TMP_SEQ: AtomicU64 = AtomicU64::new(0);
const CACHE_FORMAT_TAG: &str = "zet-cache-v2";

const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

/// Compute FIPS 180-4 SHA-256 hex digest (lowercase, 64 hex chars).
pub fn sha256_hex(data: &[u8]) -> String {
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
        0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
    ];
    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut msg = Vec::with_capacity(((data.len() + 9 + 63) / 64) * 64);
    msg.extend_from_slice(data);
    msg.push(0x80);
    while (msg.len() % 64) != 56 {
        msg.push(0);
    }
    msg.extend_from_slice(&bit_len.to_be_bytes());

    let mut w = [0u32; 64];
    for chunk in msg.chunks_exact(64) {
        for i in 0..16 {
            w[i] = u32::from_be_bytes(chunk[i * 4..i * 4 + 4].try_into().unwrap());
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh.wrapping_add(s1).wrapping_add(ch).wrapping_add(K[i]).wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        h[0] = h[0].wrapping_add(a);
        h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e);
        h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g);
        h[7] = h[7].wrapping_add(hh);
    }
    let mut hex = String::with_capacity(64);
    for word in h {
        hex.push_str(&format!("{:08x}", word));
    }
    hex
}

pub fn sha256_file(path: &Path) -> Result<String, String> {
    let bytes = fs::read(path)
        .map_err(|e| format!("failed to read '{}' for sha256: {}", path.display(), e))?;
    Ok(sha256_hex(&bytes))
}

/// Collect canonical paths and raw bytes of `entry_path` and all transitively `import`ed files
/// (lexing/scanning `import "..."` statements cleanly via `crate::lexer`).
pub fn collect_transitive_sources(
    entry_path: &Path,
) -> Result<(PathBuf, BTreeMap<PathBuf, Vec<u8>>), String> {
    let canon_entry = fs::canonicalize(entry_path)
        .map_err(|e| format!("failed to resolve '{}': {}", entry_path.display(), e))?;
    let mut visited: BTreeMap<PathBuf, Vec<u8>> = BTreeMap::new();
    let mut stack = vec![canon_entry.clone()];
    while let Some(cur) = stack.pop() {
        if visited.contains_key(&cur) {
            continue;
        }
        let bytes = fs::read(&cur)
            .map_err(|e| format!("failed to read '{}': {}", cur.display(), e))?;
        if bytes.contains(&0) {
            return Err(format!("'{}': source file contains NUL byte (0x00)", cur.display()));
        }
        let src = String::from_utf8(bytes.clone())
            .map_err(|e| format!("'{}': invalid UTF-8: {}", cur.display(), e))?;
        if let Ok(tokens) = crate::lexer::lex(&src) {
            let mut i = 0;
            while i + 1 < tokens.len() {
                if tokens[i].kind == crate::lexer::TokenKind::Import {
                    if let crate::lexer::TokenKind::StrLit(ref rel) = tokens[i + 1].kind {
                        if let Some(parent) = cur.parent() {
                            if let Ok(target) = fs::canonicalize(parent.join(rel)) {
                                if !visited.contains_key(&target) {
                                    stack.push(target);
                                }
                            } else {
                                // Missing import will be diagnosed cleanly by full compile on cache miss
                                return Err(format!("missing import '{}' referenced from '{}'", rel, cur.display()));
                            }
                        }
                    }
                    i += 2;
                    continue;
                }
                i += 1;
            }
        }
        visited.insert(cur, bytes);
    }
    Ok((canon_entry, visited))
}

/// Compute a deterministic SHA-256 build key incorporating toolchain binaries, frozen spec,
/// entry path, and every transitive `.zet` source file's content hash.
pub fn compute_cache_key(entry_path: &Path, toolchain: &ZetToolchain) -> Result<String, String> {
    let (canon_entry, sources) = collect_transitive_sources(entry_path)?;
    let mut payload = String::new();
    payload.push_str(CACHE_FORMAT_TAG);
    payload.push('\n');
    payload.push_str(env!("CARGO_PKG_VERSION"));
    payload.push('\n');
    payload.push_str("spec:");
    payload.push_str(&sha256_file(&toolchain.spec_mm0)?);
    payload.push('\n');
    payload.push_str("spec_sha:");
    payload.push_str(&sha256_file(&toolchain.spec_sha256)?);
    payload.push('\n');
    payload.push_str("mm0c:");
    payload.push_str(&sha256_file(&toolchain.mm0_c)?);
    payload.push('\n');
    payload.push_str("aud:");
    payload.push_str(&sha256_file(&toolchain.auditor)?);
    payload.push('\n');
    payload.push_str("exe:");
    let exe_hash = std::env::current_exe()
        .ok()
        .and_then(|p| sha256_file(&p).ok())
        .unwrap_or_else(|| "unknown".to_string());
    payload.push_str(&exe_hash);
    payload.push('\n');
    let entry_s = canon_entry.to_string_lossy();
    payload.push_str(&format!("entry:{}:{}\n", entry_s.len(), entry_s));
    for (p, bytes) in &sources {
        payload.push_str(&format!("src:{}:{}={}\n", p.to_string_lossy().len(), p.to_string_lossy(), sha256_hex(bytes)));
    }
    Ok(sha256_hex(payload.as_bytes()))
}

#[derive(Clone, Debug)]
pub struct CachedSummary {
    pub def_count: usize,
    pub thm_count: usize,
    pub artifacts: BuildArtifacts,
}

/// Remove all cached files associated with `key` (best-effort eviction on tamper or oracle failure).
pub fn evict_cache(cache_dir: &Path, key: &str) {
    for ext in ["meta.json", "mm0", "mmb", "budget.json"] {
        let _ = fs::remove_file(cache_dir.join(format!("{}.{}", key, ext)));
    }
}

/// Attempt to restore SHA-256-verified cached artifacts into `out_dir`.
/// Returns `Some(...)` only when every single cached file exists and matches `<key>.meta.json`.
pub fn try_restore_cache(
    cache_dir: &Path,
    key: &str,
    stem: &str,
    out_dir: &Path,
) -> Option<CachedSummary> {
    let meta_p = cache_dir.join(format!("{}.meta.json", key));
    if !meta_p.is_file() {
        return None;
    }
    let meta_str = match fs::read_to_string(&meta_p) {
        Ok(s) => s,
        Err(_) => {
            evict_cache(cache_dir, key);
            return None;
        }
    };
    let meta = match parse_json(&meta_str) {
        Ok(v) => v,
        Err(_) => {
            evict_cache(cache_dir, key);
            return None;
        }
    };
    let valid_fields = (|| -> Option<(&str, &str, &str, usize, usize)> {
        if meta.get("format")?.as_str()? != CACHE_FORMAT_TAG {
            return None;
        }
        if meta.get("version")?.as_str()? != env!("CARGO_PKG_VERSION") {
            return None;
        }
        if meta.get("key")?.as_str()? != key {
            return None;
        }
        let exp_mm0 = meta.get("mm0_sha256")?.as_str()?;
        let exp_mmb = meta.get("mmb_sha256")?.as_str()?;
        let exp_man = meta.get("manifest_sha256")?.as_str()?;
        let def_count = usize::try_from(meta.get("defs")?.as_i64()?).ok()?;
        let thm_count = usize::try_from(meta.get("thms")?.as_i64()?).ok()?;
        Some((exp_mm0, exp_mmb, exp_man, def_count, thm_count))
    })();
    let (exp_mm0, exp_mmb, exp_man, def_count, thm_count) = match valid_fields {
        Some(v) => v,
        None => {
            evict_cache(cache_dir, key);
            return None;
        }
    };

    let (c_mm0, c_mmb, c_man) = match (
        fs::read(cache_dir.join(format!("{}.mm0", key))),
        fs::read(cache_dir.join(format!("{}.mmb", key))),
        fs::read(cache_dir.join(format!("{}.budget.json", key))),
    ) {
        (Ok(a), Ok(b), Ok(c)) => (a, b, c),
        _ => {
            evict_cache(cache_dir, key);
            return None;
        }
    };

    if sha256_hex(&c_mm0) != exp_mm0 || sha256_hex(&c_mmb) != exp_mmb || sha256_hex(&c_man) != exp_man {
        // Tampered cache entry: evict cleanly so caller performs a fresh rebuild
        evict_cache(cache_dir, key);
        return None;
    }

    fs::create_dir_all(out_dir).ok()?;
    let mm0_path = out_dir.join(format!("{}.mm0", stem));
    let mmb_path = out_dir.join(format!("{}.mmb", stem));
    let manifest_path = out_dir.join(format!("{}.budget.json", stem));
    fs::write(&mm0_path, c_mm0).ok()?;
    fs::write(&mmb_path, c_mmb).ok()?;
    fs::write(&manifest_path, c_man).ok()?;

    Some(CachedSummary {
        def_count,
        thm_count,
        artifacts: BuildArtifacts { mm0_path, mmb_path, manifest_path },
    })
}

/// Store freshly compiled artifacts into `cache_dir` alongside a SHA-256-sealed `.meta.json`.
pub fn store_cache(
    cache_dir: &Path,
    key: &str,
    arts: &BuildArtifacts,
    def_count: usize,
    thm_count: usize,
) -> Result<(), String> {
    fs::create_dir_all(cache_dir)
        .map_err(|e| format!("failed to create cache dir '{}': {}", cache_dir.display(), e))?;
    let mm0 = fs::read(&arts.mm0_path)
        .map_err(|e| format!("failed to read '{}': {}", arts.mm0_path.display(), e))?;
    let mmb = fs::read(&arts.mmb_path)
        .map_err(|e| format!("failed to read '{}': {}", arts.mmb_path.display(), e))?;
    let man = fs::read(&arts.manifest_path)
        .map_err(|e| format!("failed to read '{}': {}", arts.manifest_path.display(), e))?;

    let mm0_sha = sha256_hex(&mm0);
    let mmb_sha = sha256_hex(&mmb);
    let man_sha = sha256_hex(&man);

    fs::write(cache_dir.join(format!("{}.mm0", key)), mm0)
        .map_err(|e| format!("failed to write cache .mm0: {}", e))?;
    fs::write(cache_dir.join(format!("{}.mmb", key)), mmb)
        .map_err(|e| format!("failed to write cache .mmb: {}", e))?;
    fs::write(cache_dir.join(format!("{}.budget.json", key)), man)
        .map_err(|e| format!("failed to write cache .budget.json: {}", e))?;

    let meta = Json::obj(vec![
        ("format", Json::Str(CACHE_FORMAT_TAG.into())),
        ("version", Json::Str(env!("CARGO_PKG_VERSION").into())),
        ("key", Json::Str(key.into())),
        ("mm0_sha256", Json::Str(mm0_sha)),
        ("mmb_sha256", Json::Str(mmb_sha)),
        ("manifest_sha256", Json::Str(man_sha)),
        ("defs", Json::Int(def_count as i64)),
        ("thms", Json::Int(thm_count as i64)),
    ]);
    let seq = CACHE_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let meta_tmp = cache_dir.join(format!("{}.meta.json.tmp.{}.{}", key, std::process::id(), seq));
    let meta_final = cache_dir.join(format!("{}.meta.json", key));
    fs::write(&meta_tmp, meta.to_string_compact())
        .map_err(|e| format!("failed to write cache meta tmp: {}", e))?;
    fs::rename(&meta_tmp, &meta_final)
        .map_err(|e| format!("failed to commit cache meta: {}", e))?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sha256_nist_vectors() {
        assert_eq!(sha256_hex(b""), "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
        assert_eq!(sha256_hex(b"abc"), "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
        assert_eq!(
            sha256_hex(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"),
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
        );
    }
}
