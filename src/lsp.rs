//! Zero-dependency LSP 3.17 JSON-RPC 2.0 language server (`zet lsp`) over stdin/stdout.
//!
//! Supported methods:
//!   - `initialize`, `initialized`, `shutdown`, `exit`
//!   - `textDocument/didOpen`, `textDocument/didChange`, `textDocument/didSave`, `textDocument/didClose`
//!   - `textDocument/publishDiagnostics` (red errors + yellow over-provisioned budget warnings)
//!   - `textDocument/hover` (theorems, axioms, defs, soft types, local binders, budget profiles)
//!   - `textDocument/documentSymbol`
//!   - `textDocument/completion`
//!   - `zet/goalState` (live cursor hypotheses, goal target, theorem budget & minimal tier)
//!   - `zet/budgetMeter` (file-wide and per-theorem 9-tier axiom-strength summary)
//!
//! Strictly `std`-only Rust using `BTreeMap` (0 external crates, 0 `HashMap`/`HashSet`).
//! Never writes diagnostic/log text to stdout (all frames use exact UTF-8 `Content-Length`).

use std::collections::BTreeMap;
use std::io::{self, BufRead, BufReader, BufWriter, Write};
use std::path::{Path, PathBuf};

use crate::budget::BudgetMask;
use crate::env::{Env, TermDecl, ThmDecl};
use crate::json::{parse_json, Json};
use crate::tactic_auto::GoalSnapshot;
use crate::{analyze_file, normalize_path, AnalysisDiagnostic, AnalysisResult, DiagSeverity, SymbolInfo, SymbolKind};

const MAX_FRAME_BYTES: usize = 16 * 1024 * 1024;
const MAX_HEADER_LINE_BYTES: usize = 8192;
const MAX_HEADER_COUNT: usize = 64;
const MAX_COMPLETIONS: usize = 200;

const TIERS: [&str; 9] = ["FOL", "BST", "Z", "Z_Reg", "ZF", "ZFC", "Inacc1", "Inacc2", "TG"];

struct OpenDoc {
    uri: String,
    path: PathBuf,
    text: String,
    analysis: AnalysisResult,
}

struct LspServer {
    _root_hint: Option<PathBuf>,
    initialized: bool,
    shutdown_requested: bool,
    docs: BTreeMap<String, OpenDoc>,
    overlays: BTreeMap<PathBuf, String>,
}

enum FrameRead {
    Eof,
    Message(Vec<u8>),
    Fatal(String),
}

fn read_header_line<R: BufRead>(reader: &mut R) -> io::Result<Option<String>> {
    let mut buf = Vec::new();
    loop {
        let avail = reader.fill_buf()?;
        if avail.is_empty() {
            if buf.is_empty() {
                return Ok(None);
            } else {
                return Err(io::Error::new(io::ErrorKind::UnexpectedEof, "truncated LSP header"));
            }
        }
        if let Some(nl) = avail.iter().position(|&b| b == b'\n') {
            if buf.len() + nl + 1 > MAX_HEADER_LINE_BYTES {
                return Err(io::Error::new(io::ErrorKind::InvalidData, "LSP header line too long"));
            }
            buf.extend_from_slice(&avail[..=nl]);
            reader.consume(nl + 1);
            let s = String::from_utf8(buf)
                .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "non-UTF-8 LSP header"))?;
            return Ok(Some(s));
        } else {
            if buf.len() + avail.len() > MAX_HEADER_LINE_BYTES {
                return Err(io::Error::new(io::ErrorKind::InvalidData, "LSP header line too long"));
            }
            let len = avail.len();
            buf.extend_from_slice(avail);
            reader.consume(len);
        }
    }
}

fn read_frame<R: BufRead>(reader: &mut R) -> FrameRead {
    let mut content_length: Option<usize> = None;
    let mut header_count = 0usize;
    loop {
        match read_header_line(reader) {
            Ok(None) => return FrameRead::Eof,
            Err(e) => return FrameRead::Fatal(e.to_string()),
            Ok(Some(line)) => {
                let trimmed = line.trim_end_matches(&['\r', '\n'][..]);
                if trimmed.is_empty() {
                    if header_count == 0 {
                        // Ignore stray leading blank line only if no headers started yet? No, reject missing header.
                        return FrameRead::Fatal("missing Content-Length header".into());
                    }
                    break;
                }
                header_count += 1;
                if header_count > MAX_HEADER_COUNT {
                    return FrameRead::Fatal("too many LSP headers".into());
                }
                if let Some((k, v)) = trimmed.split_once(':') {
                    if k.trim().eq_ignore_ascii_case("content-length") {
                        let vs = v.trim();
                        if vs.starts_with('+') || vs.starts_with('-') {
                            return FrameRead::Fatal(format!("invalid Content-Length '{}'", vs));
                        }
                        let n = match vs.parse::<usize>() {
                            Ok(n) => n,
                            Err(_) => return FrameRead::Fatal(format!("invalid Content-Length '{}'", vs)),
                        };
                        if n > MAX_FRAME_BYTES {
                            return FrameRead::Fatal(format!(
                                "Content-Length {} exceeds limit of {} bytes",
                                n, MAX_FRAME_BYTES
                            ));
                        }
                        if let Some(prev) = content_length {
                            if prev != n {
                                return FrameRead::Fatal("conflicting duplicate Content-Length headers".into());
                            }
                        }
                        content_length = Some(n);
                    }
                } else {
                    return FrameRead::Fatal(format!("malformed LSP header '{}'", trimmed));
                }
            }
        }
    }
    let Some(len) = content_length else {
        return FrameRead::Fatal("missing Content-Length header".into());
    };
    let mut body = vec![0u8; len];
    if let Err(e) = reader.read_exact(&mut body) {
        return FrameRead::Fatal(format!("truncated LSP body: {}", e));
    }
    FrameRead::Message(body)
}

fn write_json<W: Write>(writer: &mut W, msg: &Json) -> io::Result<()> {
    let body = msg.to_string_compact();
    let bytes = body.as_bytes();
    write!(writer, "Content-Length: {}\r\n\r\n", bytes.len())?;
    writer.write_all(bytes)?;
    writer.flush()
}

fn send_response<W: Write>(writer: &mut W, id: Json, result: Json) -> io::Result<()> {
    write_json(
        writer,
        &Json::obj(vec![
            ("jsonrpc", Json::Str("2.0".into())),
            ("id", id),
            ("result", result),
        ]),
    )
}

fn send_error<W: Write>(writer: &mut W, id: Json, code: i64, message: impl Into<String>) -> io::Result<()> {
    write_json(
        writer,
        &Json::obj(vec![
            ("jsonrpc", Json::Str("2.0".into())),
            ("id", id),
            (
                "error",
                Json::obj(vec![
                    ("code", Json::Int(code)),
                    ("message", Json::Str(message.into())),
                ]),
            ),
        ]),
    )
}

fn send_notification<W: Write>(writer: &mut W, method: &str, params: Json) -> io::Result<()> {
    write_json(
        writer,
        &Json::obj(vec![
            ("jsonrpc", Json::Str("2.0".into())),
            ("method", Json::Str(method.into())),
            ("params", params),
        ]),
    )
}

/// Strictly decode a `file://` URI to a normalized `PathBuf`.
pub fn uri_to_path(uri: &str) -> Result<PathBuf, String> {
    let rest = uri
        .strip_prefix("file://")
        .ok_or_else(|| format!("unsupported URI scheme (expected file://): '{}'", uri))?;
    let rest = if let Some(after) = rest.strip_prefix("localhost/") {
        format!("/{}", after)
    } else if rest.starts_with('/') {
        rest.to_string()
    } else {
        return Err(format!("non-local file URI authority in '{}'", uri));
    };
    let bytes = rest.as_bytes();
    let mut decoded = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'%' {
            if i + 2 >= bytes.len() {
                return Err(format!("truncated percent-escape in URI '{}'", uri));
            }
            let hex = std::str::from_utf8(&bytes[i + 1..i + 3])
                .map_err(|_| "invalid percent-escape".to_string())?;
            let val = u8::from_str_radix(hex, 16)
                .map_err(|_| format!("invalid hex escape '%{}' in URI", hex))?;
            decoded.push(val);
            i += 3;
        } else {
            decoded.push(bytes[i]);
            i += 1;
        }
    }
    if decoded.contains(&0) {
        return Err("URI contains NUL byte".into());
    }
    let path_str = String::from_utf8(decoded).map_err(|_| "URI path is not valid UTF-8".to_string())?;
    Ok(normalize_path(Path::new(&path_str)))
}

fn lsp_pos_u16(line0: usize, char0_utf16: usize) -> Json {
    Json::obj(vec![
        ("line", Json::Int(line0 as i64)),
        ("character", Json::Int(char0_utf16 as i64)),
    ])
}

fn lsp_range_u16(sl0: usize, sc0_utf16: usize, el0: usize, ec0_utf16: usize) -> Json {
    Json::obj(vec![
        ("start", lsp_pos_u16(sl0, sc0_utf16)),
        ("end", lsp_pos_u16(el0, ec0_utf16)),
    ])
}

fn get_line1(text: &str, line1: usize) -> &str {
    text.lines().nth(line1.saturating_sub(1)).unwrap_or("")
}

/// Convert a 1-based UTF-8 byte column (as produced by `crate::lexer`) to a 0-based UTF-16
/// code-unit offset (as required by LSP 3.17). Safe on mid-codepoint offsets.
fn byte_col1_to_utf16_col0(line: &str, byte_col1: usize) -> usize {
    let target = byte_col1.saturating_sub(1).min(line.len());
    let mut u16_col = 0usize;
    for (bi, ch) in line.char_indices() {
        if bi + ch.len_utf8() > target {
            break;
        }
        u16_col += ch.len_utf16();
    }
    u16_col
}

/// Convert a 0-based UTF-16 code-unit offset to a 1-based UTF-8 byte column.
fn utf16_col0_to_byte_col1(line: &str, utf16_col0: usize) -> usize {
    let mut u16_acc = 0usize;
    for (bi, ch) in line.char_indices() {
        let w = ch.len_utf16();
        if u16_acc + w > utf16_col0 {
            return bi + 1;
        }
        u16_acc += w;
    }
    line.len() + 1
}

fn utf16_col_to_char_idx(line: &str, utf16_col: usize) -> usize {
    let mut u16_acc = 0usize;
    for (ci, ch) in line.chars().enumerate() {
        let w = ch.len_utf16();
        if u16_acc + w > utf16_col {
            return ci;
        }
        u16_acc += w;
    }
    line.chars().count()
}

fn is_ident_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_' || c == '\''
}

fn word_at_position(text: &str, line0: usize, char0_utf16: usize) -> Option<String> {
    let line = text.lines().nth(line0)?;
    let chars: Vec<char> = line.chars().collect();
    if chars.is_empty() {
        return None;
    }
    let idx = utf16_col_to_char_idx(line, char0_utf16).min(chars.len());
    let pivot = if idx < chars.len() && is_ident_char(chars[idx]) {
        idx
    } else if idx > 0 && is_ident_char(chars[idx - 1]) {
        idx - 1
    } else {
        return None;
    };
    let mut start = pivot;
    while start > 0 && is_ident_char(chars[start - 1]) {
        start -= 1;
    }
    let mut end = pivot + 1;
    while end < chars.len() && is_ident_char(chars[end]) {
        end += 1;
    }
    Some(chars[start..end].iter().collect())
}

fn ident_prefix_at(text: &str, line0: usize, char0_utf16: usize) -> String {
    let Some(line) = text.lines().nth(line0) else {
        return String::new();
    };
    let chars: Vec<char> = line.chars().collect();
    let idx = utf16_col_to_char_idx(line, char0_utf16).min(chars.len());
    let mut start = idx;
    while start > 0 && is_ident_char(chars[start - 1]) {
        start -= 1;
    }
    chars[start..idx].iter().collect()
}

fn fmt_diag_json(d: &AnalysisDiagnostic, text: &str) -> Json {
    let line0 = d.line.saturating_sub(1);
    let line_str = get_line1(text, d.line);
    let start_u16 = byte_col1_to_utf16_col0(line_str, d.col);
    let line_u16_len = line_str.encode_utf16().count();
    let end_u16 = line_u16_len.max(start_u16 + 1);
    Json::obj(vec![
        ("range", lsp_range_u16(line0, start_u16, line0, end_u16)),
        ("severity", Json::Int(d.severity as i64)),
        ("code", Json::Str(d.code.clone())),
        ("source", Json::Str("zet".into())),
        ("message", Json::Str(d.message.clone())),
    ])
}

fn fmt_binders_pretty(args: &[crate::env::Binder], dummies: &[String]) -> String {
    let mut bv_names: Vec<&str> = Vec::new();
    let mut parts: Vec<String> = Vec::new();
    for b in args {
        if b.bound {
            bv_names.push(&b.name);
            parts.push(format!("{{{}: {}}}", b.name, b.sort.as_mm0()));
        } else {
            let deps: Vec<&str> = bv_names
                .iter()
                .enumerate()
                .filter(|(bit, _)| (b.deps & (1u64 << bit)) != 0)
                .map(|(_, &nm)| nm)
                .collect();
            if deps.is_empty() {
                parts.push(format!("({}: {})", b.name, b.sort.as_mm0()));
            } else {
                parts.push(format!("({}: {} {})", b.name, b.sort.as_mm0(), deps.join(" ")));
            }
        }
    }
    for d in dummies {
        parts.push(format!("{{.{}: set}}", d));
    }
    if parts.is_empty() {
        String::new()
    } else {
        format!(" {}", parts.join(" "))
    }
}

fn fmt_thm_hover(env: &Env, th: &ThmDecl) -> String {
    let kw = if th.is_axiom { "axiom" } else { "theorem" };
    let binders = fmt_binders_pretty(&th.args, &[]);
    let mut sig = format!("{kw} {}{}", th.name, binders);
    for (hn, hf) in &th.hyps {
        sig.push_str(&format!(" ({}: {})", hn, env.fmt_kexpr_binders(hf, &th.args, &[])));
    }
    sig.push_str(&format!(": {}", env.fmt_kexpr_binders(&th.concl, &th.args, &[])));

    let min_tier = th.actual_axioms.minimal_tier_name();
    let set_axs = th.actual_axioms.set_axiom_names();
    let ax_str = if set_axs.is_empty() {
        "FOL only".to_string()
    } else {
        set_axs.join(", ")
    };
    let mut md = format!("```zet\n{}\n```\n", sig);
    md.push_str(&format!("- **Minimal tier**: `{}`\n", min_tier));
    if !th.is_base && !th.is_axiom {
        md.push_str(&format!("- **Declared budget**: `{}`\n", th.declared_budget));
    }
    md.push_str(&format!("- **Set axioms**: `{}`\n", ax_str));
    if env.registry.simp_rules.iter().any(|s| s.thm_id == th.id) {
        md.push_str("- **Attribute**: `@[simp]`\n");
    }
    let clusters: Vec<String> = env
        .registry
        .rules
        .iter()
        .filter(|r| r.thm_id == th.id)
        .map(|r| format!("{:?}", r.kind))
        .collect();
    if !clusters.is_empty() {
        md.push_str(&format!("- **Cluster role**: `{}`\n", clusters.join(", ")));
    }
    md
}

fn fmt_term_hover(env: &Env, td: &TermDecl, alias: Option<&str>) -> String {
    let kw = if td.def_body.is_some() { "def" } else { "term" };
    let dummies: &[String] = td.def_body.as_ref().map(|(d, _)| d.as_slice()).unwrap_or(&[]);
    let binders = fmt_binders_pretty(&td.args, dummies);
    let mut sig = format!("{kw} {}{}: {}", td.name, binders, td.ret_sort.as_mm0());
    if let Some((_, ref body)) = td.def_body {
        let bs = env.fmt_kexpr_binders(body, &td.args, dummies);
        if bs.len() <= 160 {
            sig.push_str(&format!(" := {}", bs));
        }
    }
    let mut md = String::new();
    if let Some(a) = alias {
        md.push_str(&format!("**Soft type** `{}` (alias of `{}`)\n\n", a, td.name));
    }
    md.push_str(&format!("```zet\n{}\n```\n", sig));
    let st_names: Vec<&str> = env
        .registry
        .soft_types
        .iter()
        .filter(|&(_, &tid)| tid == td.id)
        .map(|(k, _)| k.as_str())
        .collect();
    if !st_names.is_empty() {
        md.push_str(&format!("- **Soft type(s)**: `{}`\n", st_names.join("`, `")));
    }
    if let Some(u) = env.registry.unique_defs.get(&td.name) {
        md.push_str(&format!(
            "- **Unique definition**: witness `{}` (`{}`)\n",
            u.eu_thm_name, u.axioms
        ));
    }
    md
}

fn find_enclosing_theorem(symbols: &[SymbolInfo], line1: usize) -> Option<&SymbolInfo> {
    symbols
        .iter()
        .filter(|s| s.kind == SymbolKind::Theorem && s.line <= line1 && line1 <= s.end_line)
        .min_by_key(|s| (s.end_line - s.line, std::cmp::Reverse(s.line)))
}

fn select_goal_snapshot<'a>(
    snapshots: &'a [GoalSnapshot],
    enclosing_thm: Option<&str>,
    line1: usize,
    col1: usize,
) -> Option<&'a GoalSnapshot> {
    let filtered: Vec<&GoalSnapshot> = match enclosing_thm {
        Some(nm) => snapshots.iter().filter(|s| s.thm_name == nm).collect(),
        None => snapshots.iter().collect(),
    };
    if filtered.is_empty() {
        return None;
    }
    // Prefer the latest snapshot at or before cursor; on the exact tactic line,
    // pick `after == false` when cursor is at/before the tactic start column, else `after == true`.
    let mut best: Option<&GoalSnapshot> = None;
    for &snap in &filtered {
        let is_before_or_at = if snap.line < line1 {
            true
        } else if snap.line == line1 {
            if col1 <= snap.col {
                !snap.after
            } else {
                true
            }
        } else {
            false
        };
        if is_before_or_at {
            let take = match best {
                None => true,
                Some(b) => (snap.line, snap.col, snap.after as u8) >= (b.line, b.col, b.after as u8),
            };
            if take {
                best = Some(snap);
            }
        }
    }
    if best.is_some() {
        return best;
    }
    // If cursor is on the theorem header line right before `by { ... }`, show the initial goal.
    if enclosing_thm.is_some() {
        filtered
            .into_iter()
            .min_by_key(|s| (s.line, s.col, s.after as u8))
    } else {
        None
    }
}

fn extract_uri(params: &Json) -> Option<&str> {
    params.get("textDocument")?.get("uri")?.as_str()
}

fn extract_pos(params: &Json) -> Option<(usize, usize)> {
    let p = params.get("position")?;
    let line = usize::try_from(p.get("line")?.as_i64()?).ok()?;
    let ch = usize::try_from(p.get("character")?.as_i64()?).ok()?;
    Some((line, ch))
}

impl LspServer {
    fn new(root_hint: Option<PathBuf>) -> Self {
        Self {
            _root_hint: root_hint,
            initialized: false,
            shutdown_requested: false,
            docs: BTreeMap::new(),
            overlays: BTreeMap::new(),
        }
    }

    fn publish_diags<W: Write>(&self, writer: &mut W, doc: &OpenDoc) -> io::Result<()> {
        let diags: Vec<Json> = doc
            .analysis
            .diagnostics
            .iter()
            .map(|d| fmt_diag_json(d, &doc.text))
            .collect();
        send_notification(
            writer,
            "textDocument/publishDiagnostics",
            Json::obj(vec![
                ("uri", Json::Str(doc.uri.clone())),
                ("diagnostics", Json::Arr(diags)),
            ]),
        )
    }

    fn refresh_all_open<W: Write>(&mut self, writer: &mut W, skip_uri: Option<&str>) -> io::Result<()> {
        let uris: Vec<String> = self
            .docs
            .keys()
            .filter(|k| skip_uri.map_or(true, |s| k.as_str() != s))
            .cloned()
            .collect();
        for u in uris {
            let (path, text) = match self.docs.get(&u) {
                Some(d) => (d.path.clone(), d.text.clone()),
                None => continue,
            };
            let analysis = analyze_file(&path, &text, &self.overlays);
            if let Some(d) = self.docs.get_mut(&u) {
                d.analysis = analysis;
            }
            if let Some(d) = self.docs.get(&u) {
                self.publish_diags(writer, d)?;
            }
        }
        Ok(())
    }

    fn refresh_open_docs<W: Write>(&mut self, writer: &mut W, primary_uri: &str) -> io::Result<()> {
        if self.docs.len() <= 32 {
            self.refresh_all_open(writer, None)
        } else {
            let Some((path, text)) = self.docs.get(primary_uri).map(|d| (d.path.clone(), d.text.clone())) else {
                return Ok(());
            };
            let analysis = analyze_file(&path, &text, &self.overlays);
            if let Some(d) = self.docs.get_mut(primary_uri) {
                d.analysis = analysis;
            }
            if let Some(d) = self.docs.get(primary_uri) {
                self.publish_diags(writer, d)?;
            }
            Ok(())
        }
    }

    fn handle_hover(&self, params: &Json) -> Json {
        let Some(uri) = extract_uri(params) else { return Json::Null };
        let Some((line0, ch0)) = extract_pos(params) else { return Json::Null };
        let Some(doc) = self.docs.get(uri) else { return Json::Null };
        let Some(word) = word_at_position(&doc.text, line0, ch0) else { return Json::Null };
        let env = &doc.analysis.env;

        let md = if let Some(&tid) = env.thm_by_name.get(&word) {
            fmt_thm_hover(env, &env.thms[tid as usize])
        } else if let Some(&tid) = env.registry.soft_types.get(&word) {
            let td = &env.terms[tid as usize];
            let alias = if td.name != word { Some(word.as_str()) } else { None };
            fmt_term_hover(env, td, alias)
        } else if let Some(&tid) = env.term_by_name.get(&word) {
            fmt_term_hover(env, &env.terms[tid as usize], None)
        } else if let Some(sym) = doc
            .analysis
            .symbols
            .iter()
            .filter(|s| s.line <= line0 + 1 && line0 + 1 <= s.end_line)
            .min_by_key(|s| s.end_line - s.line)
            .filter(|s| s.local_binders.iter().any(|(bn, _)| bn == &word))
        {
            let desc = &sym.local_binders.iter().find(|(bn, _)| bn == &word).unwrap().1;
            format!("```zet\n{}\n```\nLocal to `{}`.", desc, sym.name)
        } else if let Some(mask) = BudgetMask::from_profile(&word) {
            let set_axs = mask.set_axiom_names();
            let desc = if set_axs.is_empty() {
                "14 FOL axioms only".to_string()
            } else {
                format!("14 FOL + {} set axioms: `{}`", set_axs.len(), set_axs.join(", "))
            };
            format!("**Budget profile** `{}`\n\n- **Total axioms**: {}\n- **Includes**: {}", word, mask.axiom_names().len(), desc)
        } else {
            return Json::Null;
        };

        Json::obj(vec![(
            "contents",
            Json::obj(vec![
                ("kind", Json::Str("markdown".into())),
                ("value", Json::Str(md)),
            ]),
        )])
    }

    fn handle_document_symbol(&self, params: &Json) -> Json {
        let Some(uri) = extract_uri(params) else { return Json::Arr(vec![]) };
        let Some(doc) = self.docs.get(uri) else { return Json::Arr(vec![]) };
        let mut out = Vec::new();
        for s in &doc.analysis.symbols {
            let (kind, detail) = match s.kind {
                SymbolKind::Budget => (3i64, s.declared_budget.map(|b| format!("{}", b)).unwrap_or_default()),
                SymbolKind::Def => (12, "def".to_string()),
                SymbolKind::SoftType => (5, "soft_type".to_string()),
                SymbolKind::Cluster => (11, "cluster".to_string()),
                SymbolKind::Theorem => {
                    let det = if let Some(&tid) = doc.analysis.env.thm_by_name.get(&s.name) {
                        let th = &doc.analysis.env.thms[tid as usize];
                        format!("[{}] <= {}", th.actual_axioms.minimal_tier_name(), th.declared_budget)
                    } else {
                        "[unverified]".to_string()
                    };
                    (14, det)
                }
            };
            let start_line0 = s.line.saturating_sub(1);
            let end_line1 = s.end_line.max(s.line);
            let end_line0 = end_line1.saturating_sub(1);
            let start_line_str = get_line1(&doc.text, s.line);
            let end_line_str = get_line1(&doc.text, end_line1);
            let start_u16_len = start_line_str.encode_utf16().count();
            let end_u16_len = end_line_str.encode_utf16().count();
            let start_char = byte_col1_to_utf16_col0(start_line_str, s.col);
            let name_u16_len = s.name.encode_utf16().count().max(1);
            let sel_end_char = (start_char + name_u16_len).min(start_u16_len.max(start_char));
            let end_char = if end_line0 == start_line0 {
                start_u16_len.max(sel_end_char)
            } else {
                end_u16_len
            };
            out.push(Json::obj(vec![
                ("name", Json::Str(s.name.clone())),
                ("detail", Json::Str(detail)),
                ("kind", Json::Int(kind)),
                ("range", lsp_range_u16(start_line0, start_char, end_line0, end_char)),
                ("selectionRange", lsp_range_u16(start_line0, start_char, start_line0, sel_end_char)),
            ]));
        }
        Json::Arr(out)
    }

    fn handle_completion(&self, params: &Json) -> Json {
        let Some(uri) = extract_uri(params) else { return Json::Arr(vec![]) };
        let Some((line0, ch0)) = extract_pos(params) else { return Json::Arr(vec![]) };
        let Some(doc) = self.docs.get(uri) else { return Json::Arr(vec![]) };
        let prefix = ident_prefix_at(&doc.text, line0, ch0);
        let env = &doc.analysis.env;

        let mut items = Vec::new();
        let mut push = |label: &str, kind: i64, detail: String| {
            if items.len() < MAX_COMPLETIONS && (prefix.is_empty() || label.starts_with(&prefix)) {
                items.push(Json::obj(vec![
                    ("label", Json::Str(label.to_string())),
                    ("kind", Json::Int(kind)),
                    ("detail", Json::Str(detail)),
                ]));
            }
        };

        for kw in [
            "import", "budget", "without", "def", "def_unique", "theorem", "soft_type",
            "cluster", "instance", "simp_add", "induction_rule", "assert_budget",
            "let", "fresh", "conv", "by", "calc", "by_cluster", "forall", "exists",
            "exists!", "in", "set", "wff",
        ] {
            push(kw, 14, "keyword".into());
        }
        for tac in [
            "intro", "apply", "exact", "rw", "simp", "cases", "induction", "use",
            "have", "split", "left", "right", "unfold", "refl",
            "assumption", "by_contra", "contradiction", "trivial",
            "eq_chain", "arith", "tauto",
        ] {
            push(tac, 2, "tactic".into());
        }
        for tier in TIERS {
            push(tier, 13, "budget profile".into());
        }
        for (st, &tid) in &env.registry.soft_types {
            push(st, 7, format!("soft_type -> {}", env.terms[tid as usize].name));
        }
        for (nm, &tid) in &env.term_by_name {
            let td = &env.terms[tid as usize];
            push(nm, 3, format!("{}: {}", if td.def_body.is_some() { "def" } else { "term" }, td.ret_sort.as_mm0()));
        }
        for (nm, &tid) in &env.thm_by_name {
            let th = &env.thms[tid as usize];
            push(
                nm,
                21,
                format!("{} [{}]", if th.is_axiom { "axiom" } else { "theorem" }, th.actual_axioms.minimal_tier_name()),
            );
        }
        Json::Arr(items)
    }

    fn handle_goal_state(&self, params: &Json) -> Json {
        let Some(uri) = extract_uri(params) else { return Json::Null };
        let Some((line0, ch0)) = extract_pos(params) else { return Json::Null };
        let Some(doc) = self.docs.get(uri) else { return Json::Null };
        let line1 = line0 + 1;
        let col1 = utf16_col0_to_byte_col1(get_line1(&doc.text, line1), ch0);

        let enclosing = find_enclosing_theorem(&doc.analysis.symbols, line1);
        let thm_name = enclosing.map(|s| s.name.as_str());
        let snap = select_goal_snapshot(&doc.analysis.goal_snapshots, thm_name, line1, col1);

        let effective_name = snap
            .map(|s| s.thm_name.as_str())
            .or(thm_name)
            .map(|s| s.to_string());

        let (declared_budget, actual_tier, actual_axioms) = match effective_name.as_deref() {
            Some(nm) => {
                if let Some(&tid) = doc.analysis.env.thm_by_name.get(nm) {
                    let th = &doc.analysis.env.thms[tid as usize];
                    let axs = th
                        .actual_axioms
                        .set_axiom_names()
                        .into_iter()
                        .map(|a| Json::Str(a.into()))
                        .collect();
                    (
                        Json::Str(format!("{}", th.declared_budget)),
                        Json::Str(th.actual_axioms.minimal_tier_name().into()),
                        Json::Arr(axs),
                    )
                } else {
                    let decl = enclosing
                        .and_then(|s| s.declared_budget)
                        .map(|b| Json::Str(format!("{}", b)))
                        .unwrap_or(Json::Null);
                    (decl, Json::Null, Json::Arr(vec![]))
                }
            }
            None => (Json::Null, Json::Null, Json::Arr(vec![])),
        };

        let (in_tactic, accomplished, goals_json, snap_line, snap_col) = match snap {
            Some(s) => {
                let gj: Vec<Json> = s
                    .goals
                    .iter()
                    .map(|g| {
                        let hj = g
                            .hyps
                            .iter()
                            .map(|(hn, hf)| Json::Arr(vec![Json::Str(hn.clone()), Json::Str(hf.clone())]))
                            .collect();
                        Json::obj(vec![
                            ("hyps", Json::Arr(hj)),
                            ("target", Json::Str(g.target.clone())),
                        ])
                    })
                    .collect();
                let snap_col_u16 = byte_col1_to_utf16_col0(get_line1(&doc.text, s.line), s.col) + 1;
                (true, s.goals.is_empty(), gj, Json::Int(s.line as i64), Json::Int(snap_col_u16 as i64))
            }
            None => (false, false, vec![], Json::Null, Json::Null),
        };

        Json::obj(vec![
            ("theorem", effective_name.map(Json::Str).unwrap_or(Json::Null)),
            ("inTacticBlock", Json::Bool(in_tactic)),
            ("goalsAccomplished", Json::Bool(accomplished)),
            ("goals", Json::Arr(goals_json)),
            ("declaredBudget", declared_budget),
            ("actualTier", actual_tier),
            ("actualSetAxioms", actual_axioms),
            ("line", snap_line),
            ("col", snap_col),
        ])
    }

    fn handle_budget_meter(&self, params: &Json) -> Json {
        let Some(uri) = extract_uri(params) else { return Json::Null };
        let Some(doc) = self.docs.get(uri) else { return Json::Null };

        let mut file_mask = BudgetMask::EMPTY;
        let mut thms_json = Vec::new();
        for s in &doc.analysis.symbols {
            if s.kind != SymbolKind::Theorem {
                continue;
            }
            if let Some(&tid) = doc.analysis.env.thm_by_name.get(&s.name) {
                let th = &doc.analysis.env.thms[tid as usize];
                file_mask = file_mask.union(th.actual_axioms);
                let act_idx = th.actual_axioms.strength_rank().0;
                let decl_idx = th.declared_budget.strength_rank().0;
                let axs = th
                    .actual_axioms
                    .set_axiom_names()
                    .into_iter()
                    .map(|a| Json::Str(a.into()))
                    .collect();
                thms_json.push(Json::obj(vec![
                    ("name", Json::Str(s.name.clone())),
                    ("line", Json::Int(s.line as i64)),
                    ("declaredBudget", Json::Str(format!("{}", th.declared_budget))),
                    ("declaredTier", Json::Str(th.declared_budget.minimal_tier_name().into())),
                    ("actualTier", Json::Str(th.actual_axioms.minimal_tier_name().into())),
                    ("actualTierIndex", Json::Int(act_idx as i64)),
                    ("actualSetAxioms", Json::Arr(axs)),
                    ("overProvisioned", Json::Bool(act_idx < decl_idx)),
                    ("status", Json::Str("ok".into())),
                ]));
            } else {
                let decl = s.declared_budget.unwrap_or(BudgetMask::from_profile("ZFC").unwrap());
                thms_json.push(Json::obj(vec![
                    ("name", Json::Str(s.name.clone())),
                    ("line", Json::Int(s.line as i64)),
                    ("declaredBudget", Json::Str(format!("{}", decl))),
                    ("declaredTier", Json::Str(decl.minimal_tier_name().into())),
                    ("actualTier", Json::Null),
                    ("actualTierIndex", Json::Null),
                    ("actualSetAxioms", Json::Arr(vec![])),
                    ("overProvisioned", Json::Bool(false)),
                    ("status", Json::Str("error".into())),
                ]));
            }
        }

        let err_cnt = doc
            .analysis
            .diagnostics
            .iter()
            .filter(|d| d.severity == DiagSeverity::Error)
            .count();
        let warn_cnt = doc
            .analysis
            .diagnostics
            .iter()
            .filter(|d| d.severity == DiagSeverity::Warning)
            .count();
        let file_axs = file_mask
            .set_axiom_names()
            .into_iter()
            .map(|a| Json::Str(a.into()))
            .collect();

        Json::obj(vec![
            ("tiers", Json::Arr(TIERS.iter().map(|&t| Json::Str(t.into())).collect())),
            ("fileTier", Json::Str(file_mask.minimal_tier_name().into())),
            ("fileTierIndex", Json::Int(file_mask.strength_rank().0 as i64)),
            ("fileSetAxioms", Json::Arr(file_axs)),
            ("errorCount", Json::Int(err_cnt as i64)),
            ("warningCount", Json::Int(warn_cnt as i64)),
            ("theorems", Json::Arr(thms_json)),
        ])
    }

    fn run<R: BufRead, W: Write>(&mut self, mut reader: R, mut writer: W) -> i32 {
        loop {
            let body = match read_frame(&mut reader) {
                FrameRead::Eof => return if self.shutdown_requested { 0 } else { 1 },
                FrameRead::Fatal(msg) => {
                    let _ = send_error(&mut writer, Json::Null, -32700, msg);
                    return 1;
                }
                FrameRead::Message(b) => b,
            };

            let text = match String::from_utf8(body) {
                Ok(s) => s,
                Err(_) => {
                    if send_error(&mut writer, Json::Null, -32700, "invalid UTF-8 JSON body").is_err() {
                        return 1;
                    }
                    continue;
                }
            };
            let msg = match parse_json(&text) {
                Ok(v) => v,
                Err(e) => {
                    if send_error(&mut writer, Json::Null, -32700, format!("parse error: {}", e)).is_err() {
                        return 1;
                    }
                    continue;
                }
            };
            let id = msg.get("id").cloned();
            let Some(method) = msg.get("method").and_then(Json::as_str) else {
                if let Some(req_id) = id {
                    let _ = send_error(&mut writer, req_id, -32600, "missing 'method'");
                }
                continue;
            };
            let empty_params = Json::Obj(BTreeMap::new());
            let params = msg.get("params").unwrap_or(&empty_params);

            if method == "exit" {
                return if self.shutdown_requested { 0 } else { 1 };
            }

            if self.shutdown_requested {
                if let Some(req_id) = id {
                    let _ = send_error(&mut writer, req_id, -32600, "server is shutting down");
                }
                continue;
            }

            if !self.initialized && method != "initialize" {
                if let Some(req_id) = id {
                    let _ = send_error(&mut writer, req_id, -32002, "server not initialized");
                }
                continue;
            }

            let io_res: io::Result<()> = match method {
                "initialize" => {
                    self.initialized = true;
                    let caps = Json::obj(vec![
                        (
                            "capabilities",
                            Json::obj(vec![
                                (
                                    "textDocumentSync",
                                    Json::obj(vec![
                                        ("openClose", Json::Bool(true)),
                                        ("change", Json::Int(1)),
                                        ("save", Json::obj(vec![("includeText", Json::Bool(true))])),
                                    ]),
                                ),
                                ("hoverProvider", Json::Bool(true)),
                                ("documentSymbolProvider", Json::Bool(true)),
                                (
                                    "completionProvider",
                                    Json::obj(vec![("triggerCharacters", Json::Arr(vec![Json::Str("[".into()), Json::Str(".".into())]))]),
                                ),
                            ]),
                        ),
                        (
                            "serverInfo",
                            Json::obj(vec![
                                ("name", Json::Str("zet-lsp".into())),
                                ("version", Json::Str(env!("CARGO_PKG_VERSION").into())),
                            ]),
                        ),
                    ]);
                    match id {
                        Some(req_id) => send_response(&mut writer, req_id, caps),
                        None => Ok(()),
                    }
                }
                "initialized" => Ok(()),
                "shutdown" => {
                    self.shutdown_requested = true;
                    match id {
                        Some(req_id) => send_response(&mut writer, req_id, Json::Null),
                        None => Ok(()),
                    }
                }
                "textDocument/didOpen" => {
                    if let Some(td) = params.get("textDocument") {
                        if let (Some(uri), Some(text)) =
                            (td.get("uri").and_then(Json::as_str), td.get("text").and_then(Json::as_str))
                        {
                            if let Ok(path) = uri_to_path(uri) {
                                self.overlays.insert(path.clone(), text.to_string());
                                let analysis = analyze_file(&path, text, &self.overlays);
                                self.docs.insert(
                                    uri.to_string(),
                                    OpenDoc {
                                        uri: uri.to_string(),
                                        path,
                                        text: text.to_string(),
                                        analysis,
                                    },
                                );
                                let mut res = if let Some(d) = self.docs.get(uri) {
                                    self.publish_diags(&mut writer, d)
                                } else {
                                    Ok(())
                                };
                                if res.is_ok() && self.docs.len() > 1 && self.docs.len() <= 32 {
                                    res = self.refresh_all_open(&mut writer, Some(uri));
                                }
                                res
                            } else {
                                Ok(())
                            }
                        } else {
                            Ok(())
                        }
                    } else {
                        Ok(())
                    }
                }
                "textDocument/didChange" => {
                    if let (Some(uri), Some(changes)) =
                        (extract_uri(params), params.get("contentChanges").and_then(Json::as_arr))
                    {
                        if let Some(last_text) = changes.iter().rev().find_map(|c| c.get("text").and_then(Json::as_str)) {
                            if let Some(doc) = self.docs.get_mut(uri) {
                                doc.text = last_text.to_string();
                                self.overlays.insert(doc.path.clone(), doc.text.clone());
                            }
                            if self.docs.contains_key(uri) {
                                self.refresh_open_docs(&mut writer, uri)
                            } else {
                                Ok(())
                            }
                        } else {
                            Ok(())
                        }
                    } else {
                        Ok(())
                    }
                }
                "textDocument/didSave" => {
                    if let Some(uri) = extract_uri(params) {
                        if let Some(new_text) = params.get("text").and_then(Json::as_str) {
                            if let Some(doc) = self.docs.get_mut(uri) {
                                doc.text = new_text.to_string();
                                self.overlays.insert(doc.path.clone(), doc.text.clone());
                            }
                        }
                        if self.docs.contains_key(uri) {
                            self.refresh_open_docs(&mut writer, uri)
                        } else {
                            Ok(())
                        }
                    } else {
                        Ok(())
                    }
                }
                "textDocument/didClose" => {
                    if let Some(uri) = extract_uri(params) {
                        let was_open = if let Some(doc) = self.docs.remove(uri) {
                            self.overlays.remove(&doc.path);
                            true
                        } else {
                            false
                        };
                        let res = send_notification(
                            &mut writer,
                            "textDocument/publishDiagnostics",
                            Json::obj(vec![
                                ("uri", Json::Str(uri.to_string())),
                                ("diagnostics", Json::Arr(vec![])),
                            ]),
                        );
                        if res.is_ok() && was_open && !self.docs.is_empty() && self.docs.len() <= 32 {
                            self.refresh_all_open(&mut writer, None)
                        } else {
                            res
                        }
                    } else {
                        Ok(())
                    }
                }
                "textDocument/hover" => match id {
                    Some(req_id) => send_response(&mut writer, req_id, self.handle_hover(params)),
                    None => Ok(()),
                },
                "textDocument/documentSymbol" => match id {
                    Some(req_id) => send_response(&mut writer, req_id, self.handle_document_symbol(params)),
                    None => Ok(()),
                },
                "textDocument/completion" => match id {
                    Some(req_id) => send_response(&mut writer, req_id, self.handle_completion(params)),
                    None => Ok(()),
                },
                "zet/goalState" => match id {
                    Some(req_id) => send_response(&mut writer, req_id, self.handle_goal_state(params)),
                    None => Ok(()),
                },
                "zet/budgetMeter" => match id {
                    Some(req_id) => send_response(&mut writer, req_id, self.handle_budget_meter(params)),
                    None => Ok(()),
                },
                _ => match id {
                    Some(req_id) => send_error(&mut writer, req_id, -32601, format!("method not found: '{}'", method)),
                    None => Ok(()), // Per LSP spec, unknown notifications are ignored
                },
            };

            if io_res.is_err() {
                return 1;
            }
        }
    }
}

/// Run the LSP server on process stdin/stdout and return the desired exit code (`0` or `1`).
pub fn run_stdio_lsp(root_hint: Option<&Path>) -> i32 {
    let stdin = io::stdin();
    let stdout = io::stdout();
    let reader = BufReader::new(stdin.lock());
    let writer = BufWriter::new(stdout.lock());
    let mut server = LspServer::new(root_hint.map(Path::to_path_buf));
    server.run(reader, writer)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn utf16_and_byte_col_conversions() {
        let line = "import \"中文😀.zet\"; budget [FOL] { theorem uni_t (ph: wff): ph -> ph := by { intro h; }; }";
        let thm_byte0 = line.find("theorem").unwrap();
        let thm_u16 = line[..thm_byte0].encode_utf16().count();
        assert_eq!(thm_byte0, 40);
        assert_eq!(thm_u16, 34);
        assert_eq!(byte_col1_to_utf16_col0(line, thm_byte0 + 1), thm_u16);
        assert_eq!(utf16_col0_to_byte_col1(line, thm_u16), thm_byte0 + 1);
        // Mid-surrogate offset inside 😀 (UTF-16 indices 10..12, UTF-8 bytes 14..18) must not panic
        let emoji_byte0 = line.find('😀').unwrap();
        assert_eq!(utf16_col0_to_byte_col1(line, 11), emoji_byte0 + 1);
        assert_eq!(byte_col1_to_utf16_col0(line, emoji_byte0 + 2), 10);
    }

    #[test]
    fn uri_decoding_edges() {
        let p = uri_to_path("file:///tmp/my%20dir/%E4%B8%AD.zet").unwrap();
        assert_eq!(p.file_name().unwrap().to_str().unwrap(), "中.zet");
        assert!(uri_to_path("https://example.com/a.zet").is_err());
        assert!(uri_to_path("file:///tmp/a%00b.zet").is_err());
        assert!(uri_to_path("file:///tmp/a%2").is_err());
        assert!(uri_to_path("file://evil.host/a.zet").is_err());
    }
}
