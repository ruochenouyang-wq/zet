use std::fs::{self, File};
use std::io::{BufRead, BufReader, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use zet::cache::{compute_cache_key, sha256_file};
use zet::json::{parse_json, Json};
use zet::{compile_file, verify_file, ZetToolchain};

static TEST_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        let id = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
        let p = std::env::temp_dir().join(format!("zet_g3_{}_{}_{}", tag, std::process::id(), id));
        let _ = fs::remove_dir_all(&p);
        fs::create_dir_all(&p).expect("create temp dir");
        TempDir(p)
    }
    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn zet_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_zet"))
}

fn file_uri(p: &Path) -> String {
    format!("file://{}", p.to_str().expect("utf8 path"))
}

fn send_raw_lsp(stdin: &mut ChildStdin, payload: &str) {
    write!(stdin, "Content-Length: {}\r\n\r\n", payload.as_bytes().len()).unwrap();
    stdin.write_all(payload.as_bytes()).unwrap();
    stdin.flush().unwrap();
}

fn send_lsp(stdin: &mut ChildStdin, msg: &Json) {
    send_raw_lsp(stdin, &msg.to_string_compact());
}

fn recv_lsp(reader: &mut BufReader<ChildStdout>) -> Json {
    let mut content_len: Option<usize> = None;
    loop {
        let mut line = String::new();
        let n = reader.read_line(&mut line).expect("read lsp header");
        assert!(n > 0, "unexpected EOF waiting for LSP header");
        let t = line.trim_end_matches(&['\r', '\n'][..]);
        if t.is_empty() {
            break;
        }
        if let Some((k, v)) = t.split_once(':') {
            if k.trim().eq_ignore_ascii_case("content-length") {
                content_len = Some(v.trim().parse().expect("valid Content-Length"));
            }
        }
    }
    let len = content_len.expect("missing Content-Length in LSP response");
    let mut body = vec![0u8; len];
    reader.read_exact(&mut body).expect("read lsp body");
    let s = String::from_utf8(body).expect("utf8 lsp body");
    parse_json(&s).expect("valid json lsp body")
}

fn recv_until_id(reader: &mut BufReader<ChildStdout>, expected_id: i64) -> (Json, Vec<Json>) {
    let mut notes = Vec::new();
    for _ in 0..32 {
        let msg = recv_lsp(reader);
        if msg.get("id").and_then(Json::as_i64) == Some(expected_id) {
            return (msg, notes);
        }
        notes.push(msg);
    }
    panic!("did not receive response with id={}", expected_id);
}

fn recv_diag_for(reader: &mut BufReader<ChildStdout>, uri: &str) -> Json {
    for _ in 0..16 {
        let msg = recv_lsp(reader);
        if msg.get("method").and_then(Json::as_str) == Some("textDocument/publishDiagnostics") {
            let p = msg.get("params").unwrap();
            if p.get("uri").and_then(Json::as_str) == Some(uri) {
                return p.get("diagnostics").unwrap().clone();
            }
        }
    }
    panic!("did not receive publishDiagnostics for {}", uri);
}

fn spawn_lsp() -> (Child, ChildStdin, BufReader<ChildStdout>) {
    let mut child = Command::new(zet_bin())
        .arg("lsp")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn zet lsp");
    let stdin = child.stdin.take().unwrap();
    let stdout = BufReader::new(child.stdout.take().unwrap());
    (child, stdin, stdout)
}

#[test]
fn sha256_matches_frozen_spec() {
    let spec = repo_root().join("spec").join("zet_zfc.mm0");
    assert_eq!(
        sha256_file(&spec).unwrap(),
        "7dae7fd5919599c5596c506bcf6d79e9330c589f5ce8dc90d4a7c854d79d7469"
    );
    let auditor = repo_root().join("tools").join("audit_mmb_axioms.py");
    assert_eq!(
        sha256_file(&auditor).unwrap(),
        "a7fb984e9854f8fa116e8d69c6a8df033d7261d9b21a68754a06eec47346ea13"
    );
}

#[test]
fn incremental_cache_hit_miss_invalidation_and_tamper_resistance() {
    let tmp = TempDir::new("cache");
    let cache_dir = tmp.path().join("cache");
    let out1 = tmp.path().join("out1");
    let out2 = tmp.path().join("out2");
    let out3 = tmp.path().join("out3");

    let dep = tmp.path().join("dep.zet");
    let entry = tmp.path().join("main.zet");
    fs::write(
        &dep,
        "budget [FOL] {\n  theorem dep_id (ph: wff): ph -> ph :=\n    ax_mp(; ax_1(ph, ph), ax_mp(; ax_1(ph, ph -> ph), ax_2(ph, ph -> ph, ph)));\n}\n",
    )
    .unwrap();
    fs::write(
        &entry,
        "import \"dep.zet\";\nbudget [FOL] {\n  theorem use_dep (ph: wff): ph -> ph := dep_id(ph);\n}\n",
    )
    .unwrap();

    // 1. Cold build -> MISS
    let c1 = Command::new(zet_bin())
        .args(["build"])
        .arg(&entry)
        .args(["--out-dir"])
        .arg(&out1)
        .args(["--cache-dir"])
        .arg(&cache_dir)
        .output()
        .unwrap();
    assert!(c1.status.success(), "{}", String::from_utf8_lossy(&c1.stderr));
    let s1 = String::from_utf8_lossy(&c1.stdout);
    assert!(s1.contains("(cache: MISS)"), "expected MISS, got: {}", s1);

    // 2. Warm build -> HIT, byte-for-byte identical artifacts
    let c2 = Command::new(zet_bin())
        .args(["build"])
        .arg(&entry)
        .args(["--out-dir"])
        .arg(&out2)
        .args(["--cache-dir"])
        .arg(&cache_dir)
        .output()
        .unwrap();
    assert!(c2.status.success(), "{}", String::from_utf8_lossy(&c2.stderr));
    let s2 = String::from_utf8_lossy(&c2.stdout);
    assert!(s2.contains("(cache: HIT)"), "expected HIT, got: {}", s2);

    let h_mm0 = sha256_file(&out1.join("main.mm0")).unwrap();
    let h_mmb = sha256_file(&out1.join("main.mmb")).unwrap();
    let h_man = sha256_file(&out1.join("main.budget.json")).unwrap();
    assert_eq!(h_mm0, sha256_file(&out2.join("main.mm0")).unwrap());
    assert_eq!(h_mmb, sha256_file(&out2.join("main.mmb")).unwrap());
    assert_eq!(h_man, sha256_file(&out2.join("main.budget.json")).unwrap());

    // 3. Warm `zet verify --cache-dir` -> HIT + Dual-Oracle re-verified
    let v1 = Command::new(zet_bin())
        .args(["verify"])
        .arg(&entry)
        .args(["--cache-dir"])
        .arg(&cache_dir)
        .output()
        .unwrap();
    assert!(v1.status.success(), "{}", String::from_utf8_lossy(&v1.stderr));
    let vs1 = String::from_utf8_lossy(&v1.stdout);
    assert!(vs1.contains("cache: HIT, Dual-Oracle re-verified"), "got: {}", vs1);

    // 4. Tamper cached `.mmb` only -> evicted & rebuilt cleanly (MISS)
    let meta_file = fs::read_dir(&cache_dir)
        .unwrap()
        .filter_map(Result::ok)
        .map(|e| e.path())
        .find(|p| p.extension().and_then(|s| s.to_str()) == Some("json") && p.to_string_lossy().ends_with(".meta.json"))
        .expect("meta.json exists");
    let key = meta_file
        .file_name()
        .unwrap()
        .to_str()
        .unwrap()
        .strip_suffix(".meta.json")
        .unwrap()
        .to_string();
    let cached_mmb = cache_dir.join(format!("{}.mmb", key));
    let mut mmb_bytes = fs::read(&cached_mmb).unwrap();
    mmb_bytes[0] ^= 0xFF;
    fs::write(&cached_mmb, &mmb_bytes).unwrap();

    let c3 = Command::new(zet_bin())
        .args(["build"])
        .arg(&entry)
        .args(["--out-dir"])
        .arg(&out3)
        .args(["--cache-dir"])
        .arg(&cache_dir)
        .output()
        .unwrap();
    assert!(c3.status.success());
    assert!(String::from_utf8_lossy(&c3.stdout).contains("(cache: MISS)"));
    assert_eq!(h_mmb, sha256_file(&out3.join("main.mmb")).unwrap());

    // 5. Tamper `.meta.json` syntax -> evicted & rebuilt (MISS)
    fs::write(&meta_file, "{corrupt json").unwrap();
    let c4 = Command::new(zet_bin())
        .args(["build"])
        .arg(&entry)
        .args(["--out-dir"])
        .arg(&out3)
        .args(["--cache-dir"])
        .arg(&cache_dir)
        .output()
        .unwrap();
    assert!(c4.status.success());
    assert!(String::from_utf8_lossy(&c4.stdout).contains("(cache: MISS)"));

    // 6. Tamper BOTH cached `.mmb` AND recompute `.meta.json` digest -> `zet verify` MUST STILL REJECT & evict!
    let mut poisoned = fs::read(&cached_mmb).unwrap();
    poisoned[0] ^= 0xAA;
    fs::write(&cached_mmb, &poisoned).unwrap();
    let poisoned_sha = zet::cache::sha256_hex(&poisoned);
    let mut meta_str = fs::read_to_string(&meta_file).unwrap();
    meta_str = meta_str.replace(&h_mmb, &poisoned_sha);
    fs::write(&meta_file, &meta_str).unwrap();

    let v_bad = Command::new(zet_bin())
        .args(["verify"])
        .arg(&entry)
        .args(["--cache-dir"])
        .arg(&cache_dir)
        .output()
        .unwrap();
    assert!(!v_bad.status.success(), "verify MUST reject poisoned cache entry via Dual-Oracle!");
    assert!(!meta_file.exists(), "poisoned cache entry must be evicted after oracle failure");

    // Subsequent verify recovers cleanly via MISS
    let v_rec = Command::new(zet_bin())
        .args(["verify"])
        .arg(&entry)
        .args(["--cache-dir"])
        .arg(&cache_dir)
        .output()
        .unwrap();
    assert!(v_rec.status.success(), "{}", String::from_utf8_lossy(&v_rec.stderr));
    assert!(String::from_utf8_lossy(&v_rec.stdout).contains("(cache: MISS)"));

    // 7. Edit transitive import -> MISS
    let tc = ZetToolchain::discover(Some(&repo_root())).unwrap();
    let key_before = compute_cache_key(&entry, &tc).unwrap();
    fs::write(
        &dep,
        "budget [FOL] {\n  -- edited transitive import\n  theorem dep_id (ph: wff): ph -> ph :=\n    ax_mp(; ax_1(ph, ph), ax_mp(; ax_1(ph, ph -> ph), ax_2(ph, ph -> ph, ph)));\n}\n",
    )
    .unwrap();
    let key_after = compute_cache_key(&entry, &tc).unwrap();
    assert_ne!(key_before, key_after);

    let c5 = Command::new(zet_bin())
        .args(["build"])
        .arg(&entry)
        .args(["--out-dir"])
        .arg(&out3)
        .args(["--cache-dir"])
        .arg(&cache_dir)
        .output()
        .unwrap();
    assert!(c5.status.success());
    assert!(String::from_utf8_lossy(&c5.stdout).contains("(cache: MISS)"));

    // 8. Edit entry file -> MISS
    fs::write(
        &entry,
        "import \"dep.zet\";\nbudget [FOL] {\n  -- edited entry\n  theorem use_dep (ph: wff): ph -> ph := dep_id(ph);\n}\n",
    )
    .unwrap();
    let c6 = Command::new(zet_bin())
        .args(["build"])
        .arg(&entry)
        .args(["--out-dir"])
        .arg(&out3)
        .args(["--cache-dir"])
        .arg(&cache_dir)
        .output()
        .unwrap();
    assert!(c6.status.success());
    assert!(String::from_utf8_lossy(&c6.stdout).contains("(cache: MISS)"));
}

#[test]
fn gate3_auto_demo_and_budget_safety() {
    let tc = ZetToolchain::discover(Some(&repo_root())).unwrap();
    let demo = repo_root().join("stdlib").join("06_auto_demo.zet");
    let (env, _, _) = verify_file(&demo, None, &tc).expect("06_auto_demo.zet Dual-Oracle PASS");

    // Verify `arith` did NOT pull `ax_ext` into `auto_arith_fol_no_bloat`
    let tid = env.thm_by_name["auto_arith_fol_no_bloat"];
    let th = &env.thms[tid as usize];
    assert!(
        th.actual_axioms.set_axiom_names().is_empty(),
        "expected FOL-only footprint, got {:?}",
        th.actual_axioms.set_axiom_names()
    );

    // Negative 1: `arith` cannot prove `zero_unique` inside `budget [FOL]` (requires `ax_ext`)
    let tmp = TempDir::new("auto_neg");
    let nats = repo_root().join("stdlib").join("03_sets_and_nats.zet");
    let neg1 = tmp.path().join("neg_arith_fol.zet");
    fs::write(
        &neg1,
        format!(
            "import \"{}\";\nbudget [FOL] {{\n  theorem bad_z (a b: set) (ha: is_zero(a)) (hb: is_zero(b)): a = b := by {{ arith }};\n}}\n",
            nats.display()
        ),
    )
    .unwrap();
    assert!(compile_file(&neg1).is_err(), "arith must not use zero_unique in FOL");

    // Negative 2: `tauto` cannot prove classical DNE inside `FOL without [ax_3]`
    let fol_extra = repo_root().join("stdlib").join("01b_fol_extra.zet");
    let neg2 = tmp.path().join("neg_tauto_no_ax3.zet");
    fs::write(
        &neg2,
        format!(
            "import \"{}\";\nbudget [FOL without [ax_3]] {{\n  theorem bad_dne (ph: wff): ~~ph -> ph := by {{ tauto }};\n}}\n",
            fol_extra.display()
        ),
    )
    .unwrap();
    assert!(compile_file(&neg2).is_err(), "tauto must not smuggle ax_3");

    // Negative 3: `eq_chain` blocked when `ax_7` is excluded
    let neg3 = tmp.path().join("neg_eq_no_ax7.zet");
    fs::write(
        &neg3,
        format!(
            "import \"{}\";\nbudget [FOL without [ax_7]] {{\n  theorem bad_eq (a b c: set) (h1: a = b) (h2: b = c): a = c := by {{ eq_chain }};\n}}\n",
            fol_extra.display()
        ),
    )
    .unwrap();
    assert!(compile_file(&neg3).is_err(), "eq_chain must not smuggle ax_7");
}

#[test]
fn lsp_jsonrpc_end_to_end_and_error_cases() {
    let tmp = TempDir::new("lsp");
    let doc_path = tmp.path().join("sample.zet");
    let uri = file_uri(&doc_path);
    let fol_extra = repo_root().join("stdlib").join("01b_fol_extra.zet");

    let (mut child, mut stdin, mut stdout) = spawn_lsp();

    // 1. Pre-initialize request -> -32002
    send_lsp(
        &mut stdin,
        &Json::obj(vec![
            ("jsonrpc", Json::Str("2.0".into())),
            ("id", Json::Int(0)),
            ("method", Json::Str("textDocument/hover".into())),
            ("params", Json::obj(vec![])),
        ]),
    );
    let (pre_resp, _) = recv_until_id(&mut stdout, 0);
    assert_eq!(pre_resp.get("error").unwrap().get("code").unwrap().as_i64(), Some(-32002));

    // 2. initialize
    send_lsp(
        &mut stdin,
        &Json::obj(vec![
            ("jsonrpc", Json::Str("2.0".into())),
            ("id", Json::Int(1)),
            ("method", Json::Str("initialize".into())),
            ("params", Json::obj(vec![("capabilities", Json::obj(vec![]))])),
        ]),
    );
    let (init_resp, _) = recv_until_id(&mut stdout, 1);
    let res = init_resp.get("result").unwrap();
    assert_eq!(res.get("serverInfo").unwrap().get("version").unwrap().as_str(), Some(env!("CARGO_PKG_VERSION")));
    assert_eq!(res.get("capabilities").unwrap().get("hoverProvider"), Some(&Json::Bool(true)));

    // initialized + unknown notification (must be silently ignored)
    send_lsp(
        &mut stdin,
        &Json::obj(vec![
            ("jsonrpc", Json::Str("2.0".into())),
            ("method", Json::Str("initialized".into())),
            ("params", Json::obj(vec![])),
        ]),
    );
    send_lsp(
        &mut stdin,
        &Json::obj(vec![
            ("jsonrpc", Json::Str("2.0".into())),
            ("method", Json::Str("$/unknownNotification".into())),
            ("params", Json::obj(vec![])),
        ]),
    );

    // 3. didOpen: valid file with over-provisioned `budget [ZFC]` theorem
    let src_v1 = [
        &format!("import \"{}\";", fol_extra.display()),
        "def is_box (x: set): wff := x = x;",
        "soft_type Box := is_box;",
        "budget [ZFC] {",
        "  theorem loose_id (b: Box) (ph: wff): ph -> ph :=",
        "    by {",
        "      intro h;",
        "      exact h;",
        "    };",
        "}",
        "",
    ]
    .join("\n");
    send_lsp(
        &mut stdin,
        &Json::obj(vec![
            ("jsonrpc", Json::Str("2.0".into())),
            ("method", Json::Str("textDocument/didOpen".into())),
            (
                "params",
                Json::obj(vec![(
                    "textDocument",
                    Json::obj(vec![
                        ("uri", Json::Str(uri.clone())),
                        ("languageId", Json::Str("zet".into())),
                        ("version", Json::Int(1)),
                        ("text", Json::Str(src_v1)),
                    ]),
                )]),
            ),
        ]),
    );
    let diags1 = recv_diag_for(&mut stdout, &uri);
    let arr1 = diags1.as_arr().unwrap();
    assert!(arr1.iter().all(|d| d.get("severity").unwrap().as_i64() != Some(1)), "unexpected errors: {:?}", arr1);
    assert!(
        arr1.iter().any(|d| {
            d.get("severity").unwrap().as_i64() == Some(2)
                && d.get("code").unwrap().as_str() == Some("over-provisioned-budget")
        }),
        "expected yellow over-provisioned warning, got: {:?}",
        arr1
    );

    // 4. hover on theorem `loose_id` (line 4, char 12)
    send_lsp(
        &mut stdin,
        &Json::obj(vec![
            ("jsonrpc", Json::Str("2.0".into())),
            ("id", Json::Int(2)),
            ("method", Json::Str("textDocument/hover".into())),
            (
                "params",
                Json::obj(vec![
                    ("textDocument", Json::obj(vec![("uri", Json::Str(uri.clone()))])),
                    ("position", Json::obj(vec![("line", Json::Int(4)), ("character", Json::Int(12))])),
                ]),
            ),
        ]),
    );
    let (hov_thm, _) = recv_until_id(&mut stdout, 2);
    let hov_md = hov_thm.get("result").unwrap().get("contents").unwrap().get("value").unwrap().as_str().unwrap();
    assert!(hov_md.contains("loose_id") && hov_md.contains("`FOL`"), "hover md: {}", hov_md);

    // hover on soft type binder `b` (line 4, char 20) and soft_type `Box` (line 2, char 11)
    send_lsp(
        &mut stdin,
        &Json::obj(vec![
            ("jsonrpc", Json::Str("2.0".into())),
            ("id", Json::Int(3)),
            ("method", Json::Str("textDocument/hover".into())),
            (
                "params",
                Json::obj(vec![
                    ("textDocument", Json::obj(vec![("uri", Json::Str(uri.clone()))])),
                    ("position", Json::obj(vec![("line", Json::Int(2)), ("character", Json::Int(11))])),
                ]),
            ),
        ]),
    );
    let (hov_st, _) = recv_until_id(&mut stdout, 3);
    let st_md = hov_st.get("result").unwrap().get("contents").unwrap().get("value").unwrap().as_str().unwrap();
    assert!(st_md.contains("Box") && st_md.contains("is_box"), "soft_type hover: {}", st_md);

    // 5. documentSymbol
    send_lsp(
        &mut stdin,
        &Json::obj(vec![
            ("jsonrpc", Json::Str("2.0".into())),
            ("id", Json::Int(4)),
            ("method", Json::Str("textDocument/documentSymbol".into())),
            ("params", Json::obj(vec![("textDocument", Json::obj(vec![("uri", Json::Str(uri.clone()))]))])),
        ]),
    );
    let (syms_resp, _) = recv_until_id(&mut stdout, 4);
    let syms = syms_resp.get("result").unwrap().as_arr().unwrap();
    let names: Vec<&str> = syms.iter().filter_map(|s| s.get("name").and_then(Json::as_str)).collect();
    assert!(names.contains(&"is_box") && names.contains(&"Box") && names.contains(&"loose_id"), "syms: {:?}", names);

    // 6. completion
    send_lsp(
        &mut stdin,
        &Json::obj(vec![
            ("jsonrpc", Json::Str("2.0".into())),
            ("id", Json::Int(5)),
            ("method", Json::Str("textDocument/completion".into())),
            (
                "params",
                Json::obj(vec![
                    ("textDocument", Json::obj(vec![("uri", Json::Str(uri.clone()))])),
                    ("position", Json::obj(vec![("line", Json::Int(6)), ("character", Json::Int(8))])),
                ]),
            ),
        ]),
    );
    let (comp_resp, _) = recv_until_id(&mut stdout, 5);
    let labels: Vec<&str> = comp_resp
        .get("result")
        .unwrap()
        .as_arr()
        .unwrap()
        .iter()
        .filter_map(|c| c.get("label").and_then(Json::as_str))
        .collect();
    assert!(
        labels.contains(&"intro") && labels.contains(&"induction") && labels.iter().all(|l| l.starts_with("in")),
        "prefix comp: {:?}",
        labels
    );
    // Empty-prefix completion includes Gate 3 automation tactics
    send_lsp(
        &mut stdin,
        &Json::obj(vec![
            ("jsonrpc", Json::Str("2.0".into())),
            ("id", Json::Int(51)),
            ("method", Json::Str("textDocument/completion".into())),
            (
                "params",
                Json::obj(vec![
                    ("textDocument", Json::obj(vec![("uri", Json::Str(uri.clone()))])),
                    ("position", Json::obj(vec![("line", Json::Int(6)), ("character", Json::Int(2))])),
                ]),
            ),
        ]),
    );
    let (comp_all, _) = recv_until_id(&mut stdout, 51);
    let all_labels: Vec<&str> = comp_all
        .get("result")
        .unwrap()
        .as_arr()
        .unwrap()
        .iter()
        .filter_map(|c| c.get("label").and_then(Json::as_str))
        .collect();
    assert!(
        all_labels.contains(&"eq_chain") && all_labels.contains(&"arith") && all_labels.contains(&"tauto"),
        "all comp missing auto tactics: {:?}",
        all_labels
    );
    // Hover on local soft-type binder `b` (line 4, char 20)
    send_lsp(
        &mut stdin,
        &Json::obj(vec![
            ("jsonrpc", Json::Str("2.0".into())),
            ("id", Json::Int(52)),
            ("method", Json::Str("textDocument/hover".into())),
            (
                "params",
                Json::obj(vec![
                    ("textDocument", Json::obj(vec![("uri", Json::Str(uri.clone()))])),
                    ("position", Json::obj(vec![("line", Json::Int(4)), ("character", Json::Int(20))])),
                ]),
            ),
        ]),
    );
    let (hov_b, _) = recv_until_id(&mut stdout, 52);
    let b_md = hov_b.get("result").unwrap().get("contents").unwrap().get("value").unwrap().as_str().unwrap();
    assert!(b_md.contains("soft-type binder") && b_md.contains("Box") && b_md.contains("is_box"), "binder hover: {}", b_md);

    // 7. zet/goalState: before `exact h;` (line 7, char 0) -> 1 goal with hyp `h`
    send_lsp(
        &mut stdin,
        &Json::obj(vec![
            ("jsonrpc", Json::Str("2.0".into())),
            ("id", Json::Int(6)),
            ("method", Json::Str("zet/goalState".into())),
            (
                "params",
                Json::obj(vec![
                    ("textDocument", Json::obj(vec![("uri", Json::Str(uri.clone()))])),
                    ("position", Json::obj(vec![("line", Json::Int(7)), ("character", Json::Int(2))])),
                ]),
            ),
        ]),
    );
    let (gs_mid, _) = recv_until_id(&mut stdout, 6);
    let gm = gs_mid.get("result").unwrap();
    assert_eq!(gm.get("theorem").unwrap().as_str(), Some("loose_id"));
    assert_eq!(gm.get("inTacticBlock"), Some(&Json::Bool(true)));
    assert_eq!(gm.get("goalsAccomplished"), Some(&Json::Bool(false)));
    assert_eq!(gm.get("goals").unwrap().as_arr().unwrap().len(), 1);

    // After `exact h;` (line 7, char 14) -> goalsAccomplished == true
    send_lsp(
        &mut stdin,
        &Json::obj(vec![
            ("jsonrpc", Json::Str("2.0".into())),
            ("id", Json::Int(7)),
            ("method", Json::Str("zet/goalState".into())),
            (
                "params",
                Json::obj(vec![
                    ("textDocument", Json::obj(vec![("uri", Json::Str(uri.clone()))])),
                    ("position", Json::obj(vec![("line", Json::Int(7)), ("character", Json::Int(14))])),
                ]),
            ),
        ]),
    );
    let (gs_end, _) = recv_until_id(&mut stdout, 7);
    assert_eq!(gs_end.get("result").unwrap().get("goalsAccomplished"), Some(&Json::Bool(true)));

    // 8. zet/budgetMeter
    send_lsp(
        &mut stdin,
        &Json::obj(vec![
            ("jsonrpc", Json::Str("2.0".into())),
            ("id", Json::Int(8)),
            ("method", Json::Str("zet/budgetMeter".into())),
            ("params", Json::obj(vec![("textDocument", Json::obj(vec![("uri", Json::Str(uri.clone()))]))])),
        ]),
    );
    let (bm_resp, _) = recv_until_id(&mut stdout, 8);
    let bm = bm_resp.get("result").unwrap();
    assert_eq!(bm.get("tiers").unwrap().as_arr().unwrap().len(), 9);
    assert_eq!(bm.get("fileTier").unwrap().as_str(), Some("FOL"));
    assert_eq!(bm.get("errorCount").unwrap().as_i64(), Some(0));
    assert_eq!(bm.get("warningCount").unwrap().as_i64(), Some(1));

    // 9. didChange -> incomplete tactic proof (unsolved goal + live goalState still available!)
    let send_change = |stdin: &mut ChildStdin, ver: i64, text: String| {
        send_lsp(
            stdin,
            &Json::obj(vec![
                ("jsonrpc", Json::Str("2.0".into())),
                ("method", Json::Str("textDocument/didChange".into())),
                (
                    "params",
                    Json::obj(vec![
                        ("textDocument", Json::obj(vec![("uri", Json::Str(uri.clone())), ("version", Json::Int(ver))])),
                        ("contentChanges", Json::Arr(vec![Json::obj(vec![("text", Json::Str(text))])])),
                    ]),
                ),
            ]),
        );
    };
    send_change(
        &mut stdin,
        2,
        format!(
            "import \"{}\";\nbudget [FOL] {{\n  theorem wip (ph: wff): ph -> ph :=\n    by {{\n      intro h;\n    }};\n}}\n",
            fol_extra.display()
        ),
    );
    let d2 = recv_diag_for(&mut stdout, &uri);
    assert!(d2.as_arr().unwrap().iter().any(|d| d.get("code").unwrap().as_str() == Some("unsolved-goal")));

    send_lsp(
        &mut stdin,
        &Json::obj(vec![
            ("jsonrpc", Json::Str("2.0".into())),
            ("id", Json::Int(9)),
            ("method", Json::Str("zet/goalState".into())),
            (
                "params",
                Json::obj(vec![
                    ("textDocument", Json::obj(vec![("uri", Json::Str(uri.clone()))])),
                    ("position", Json::obj(vec![("line", Json::Int(5)), ("character", Json::Int(4))])),
                ]),
            ),
        ]),
    );
    let (gs_wip, _) = recv_until_id(&mut stdout, 9);
    let gw = gs_wip.get("result").unwrap();
    assert_eq!(gw.get("inTacticBlock"), Some(&Json::Bool(true)));
    assert_eq!(gw.get("goalsAccomplished"), Some(&Json::Bool(false)));
    assert_eq!(gw.get("goals").unwrap().as_arr().unwrap().len(), 1);

    // 10. didChange -> budget violation (`ax_ac` inside `budget [Z]`)
    send_change(
        &mut stdin,
        3,
        "budget [Z] {\n  theorem sneak {f y z p: set} (a: set): (a = a) -> (a = a) := let _h := ax_ac(f, y, z, p, a); ax_1(a = a, a = a);\n}\n".to_string(),
    );
    let d3 = recv_diag_for(&mut stdout, &uri);
    assert!(
        d3.as_arr().unwrap().iter().any(|d| {
            d.get("severity").unwrap().as_i64() == Some(1)
                && d.get("code").unwrap().as_str() == Some("budget-violation")
        }),
        "expected red budget-violation diagnostic, got {:?}",
        d3
    );

    // 10b. didChange -> syntax error diagnostic
    send_change(
        &mut stdin,
        4,
        "budget [FOL] {\n  theorem broken ( : ;\n}\n".to_string(),
    );
    let d3b = recv_diag_for(&mut stdout, &uri);
    assert!(
        d3b.as_arr().unwrap().iter().any(|d| {
            d.get("severity").unwrap().as_i64() == Some(1)
                && d.get("code").unwrap().as_str() == Some("syntax-error")
        }),
        "expected red syntax-error diagnostic, got {:?}",
        d3b
    );

    // 11. didChange -> clean tight proof using `eq_chain`
    send_change(
        &mut stdin,
        5,
        format!(
            "import \"{}\";\nbudget [FOL] {{\n  theorem tight (a b: set) (h: a = b): b = a := by {{ eq_chain }};\n}}\n",
            fol_extra.display()
        ),
    );
    let d4 = recv_diag_for(&mut stdout, &uri);
    assert!(d4.as_arr().unwrap().is_empty(), "expected 0 diagnostics, got {:?}", d4);

    // 12. didClose -> cleared diagnostics
    send_lsp(
        &mut stdin,
        &Json::obj(vec![
            ("jsonrpc", Json::Str("2.0".into())),
            ("method", Json::Str("textDocument/didClose".into())),
            ("params", Json::obj(vec![("textDocument", Json::obj(vec![("uri", Json::Str(uri.clone()))]))])),
        ]),
    );
    let d5 = recv_diag_for(&mut stdout, &uri);
    assert!(d5.as_arr().unwrap().is_empty());

    // 13. Unknown request method -> -32601
    send_lsp(
        &mut stdin,
        &Json::obj(vec![
            ("jsonrpc", Json::Str("2.0".into())),
            ("id", Json::Int(10)),
            ("method", Json::Str("zet/doesNotExist".into())),
            ("params", Json::obj(vec![])),
        ]),
    );
    let (unk, _) = recv_until_id(&mut stdout, 10);
    assert_eq!(unk.get("error").unwrap().get("code").unwrap().as_i64(), Some(-32601));

    // 14. Malformed JSON -> -32700 (server stays alive!)
    send_raw_lsp(&mut stdin, "{not valid json");
    let parse_err = recv_lsp(&mut stdout);
    assert_eq!(parse_err.get("error").unwrap().get("code").unwrap().as_i64(), Some(-32700));

    // 15. shutdown -> post-shutdown -32600 -> exit (rc=0)
    send_lsp(
        &mut stdin,
        &Json::obj(vec![
            ("jsonrpc", Json::Str("2.0".into())),
            ("id", Json::Int(11)),
            ("method", Json::Str("shutdown".into())),
            ("params", Json::Null),
        ]),
    );
    let (sd, _) = recv_until_id(&mut stdout, 11);
    assert_eq!(sd.get("result"), Some(&Json::Null));

    send_lsp(
        &mut stdin,
        &Json::obj(vec![
            ("jsonrpc", Json::Str("2.0".into())),
            ("id", Json::Int(12)),
            ("method", Json::Str("textDocument/hover".into())),
            ("params", Json::obj(vec![])),
        ]),
    );
    let (post_sd, _) = recv_until_id(&mut stdout, 12);
    assert_eq!(post_sd.get("error").unwrap().get("code").unwrap().as_i64(), Some(-32600));

    send_lsp(
        &mut stdin,
        &Json::obj(vec![
            ("jsonrpc", Json::Str("2.0".into())),
            ("method", Json::Str("exit".into())),
            ("params", Json::Null),
        ]),
    );
    let status = child.wait().unwrap();
    assert_eq!(status.code(), Some(0));

    // 16. `exit` without `shutdown` -> exit code 1
    let (mut c_bad, mut in_bad, _out_bad) = spawn_lsp();
    send_lsp(
        &mut in_bad,
        &Json::obj(vec![
            ("jsonrpc", Json::Str("2.0".into())),
            ("method", Json::Str("exit".into())),
            ("params", Json::Null),
        ]),
    );
    assert_eq!(c_bad.wait().unwrap().code(), Some(1));

    // 17. Oversized Content-Length -> -32700 & non-zero exit (no OOM)
    let (mut c_big, mut in_big, mut out_big) = spawn_lsp();
    write!(in_big, "Content-Length: 999999999\r\n\r\n").unwrap();
    in_big.flush().unwrap();
    let big_err = recv_lsp(&mut out_big);
    assert_eq!(big_err.get("error").unwrap().get("code").unwrap().as_i64(), Some(-32700));
    assert_ne!(c_big.wait().unwrap().code(), Some(0));
}

struct XorShift64(u64);
impl XorShift64 {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn range(&mut self, lo: usize, hi: usize) -> usize {
        lo + (self.next() as usize % (hi - lo))
    }
}

fn run_oracle1(mm0_c: &Path, mm0: &Path, mmb: &Path) -> bool {
    let f = File::open(mm0).unwrap();
    Command::new(mm0_c)
        .arg(mmb)
        .stdin(Stdio::from(f))
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .unwrap()
        .success()
}

fn run_oracle2(tc: &ZetToolchain, mm0: &Path, mmb: &Path, man: &Path) -> (bool, String) {
    let o = Command::new("python3")
        .arg(&tc.auditor)
        .arg(mm0)
        .arg(mmb)
        .arg("--spec")
        .arg(&tc.spec_mm0)
        .arg("--sha256")
        .arg(&tc.spec_sha256)
        .arg("--manifest")
        .arg(man)
        .output()
        .unwrap();
    let combined = format!(
        "{}\n{}",
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    );
    (o.status.success(), combined)
}

#[test]
fn mmb_binary_mutation_and_fuzz_150_cases() {
    let tmp = TempDir::new("fuzz");
    let tc = ZetToolchain::discover(Some(&repo_root())).unwrap();
    let entry = repo_root().join("stdlib").join("05_tagged_structures_and_budget_demo.zet");
    let out_dir = tmp.path().join("clean");
    let (_, arts, _) = verify_file(&entry, Some(&out_dir), &tc).expect("baseline clean verify");
    let arts = arts.unwrap();
    let orig = fs::read(&arts.mmb_path).unwrap();

    let num_terms = u32::from_le_bytes(orig[8..12].try_into().unwrap()) as usize;
    let p_terms = u32::from_le_bytes(orig[16..20].try_into().unwrap()) as usize;
    let p_proof = u32::from_le_bytes(orig[24..28].try_into().unwrap()) as usize;
    // Active proof stream ends before the 8 trailing zero padding bytes + final CMD_END at `len - 9`
    let proof_end = orig.len() - 9;

    // Collect post-base def entries for targeted `ret_deps` and `nargs` mutations
    let mut def_entries: Vec<(usize, u16, usize)> = Vec::new();
    for idx in 19..num_terms {
        let off = p_terms + idx * 8;
        let nargs = u16::from_le_bytes(orig[off..off + 2].try_into().unwrap());
        let pdata = u32::from_le_bytes(orig[off + 4..off + 8].try_into().unwrap()) as usize;
        def_entries.push((idx, nargs, pdata));
    }

    let mut rng = XorShift64(0x5E70_6A7E_3000_2026);
    let mut cases: Vec<(String, Vec<u8>, bool /*force_oracle2*/)> = Vec::with_capacity(150);

    // 1. 20 active header mutations (magic, version, num_sorts, num_terms, num_thms, p_terms, p_thms, p_proof)
    let hdr_offsets = [0, 1, 2, 3, 4, 5, 8, 9, 12, 13, 16, 17, 18, 20, 21, 22, 24, 25, 26, 27];
    for (i, &off) in hdr_offsets.iter().enumerate() {
        let mut m = orig.clone();
        m[off] ^= 0x01u8.wrapping_shl((i % 8) as u32);
        cases.push((format!("hdr_{}", i), m, i < 8));
    }

    // 2. 15 `ret_deps` flips (bits 0..55, including bit 55!) on post-base defs
    for i in 0..15 {
        let mut m = orig.clone();
        let (_, nargs, pdata) = def_entries[i % def_entries.len()];
        let ret_off = pdata + (nargs as usize) * 8;
        let mut rw = u64::from_le_bytes(m[ret_off..ret_off + 8].try_into().unwrap());
        let bit = if i == 0 { 55 } else { i % 55 };
        rw |= 1u64 << bit;
        m[ret_off..ret_off + 8].copy_from_slice(&rw.to_le_bytes());
        cases.push((format!("ret_deps_{}", i), m, true));
    }

    // 3. 15 term-table `nargs`/`sort_byte`/`pdata` flips (including `nargs = 65535` infinite-loop guard!)
    for i in 0..15 {
        let mut m = orig.clone();
        let (idx, _, _) = def_entries[i % def_entries.len()];
        let off = p_terms + idx * 8;
        if i == 0 {
            m[off..off + 2].copy_from_slice(&65535u16.to_le_bytes());
        } else if i % 3 == 1 {
            m[off + 2] ^= 0x80; // flip is_def
        } else if i % 3 == 2 {
            m[off] ^= 0x01; // change nargs
        } else {
            m[off + 4] ^= 0x03; // unalign pdata
        }
        cases.push((format!("term_tbl_{}", i), m, i < 6));
    }

    // 4. 20 truncations (including mid-header and mid-proof)
    for i in 0..20 {
        let cut = if i < 5 {
            i * 7
        } else {
            rng.range(p_proof, proof_end)
        };
        cases.push((format!("trunc_{}", i), orig[..cut].to_vec(), i < 6));
    }

    // 5. 20 `Sorry` (0x20) injections into proof stream
    for i in 0..20 {
        let mut m = orig.clone();
        let pos = rng.range(p_proof, proof_end);
        m[pos] = 0x20;
        cases.push((format!("sorry_{}", i), m, i < 6));
    }

    // 6. 10 `STMT_END` / active tail mutations (stripping `CMD_END` and active proof tail)
    for i in 0..10 {
        let mut m = orig.clone();
        if i < 5 {
            m[proof_end] = (i as u8) + 1;
        } else {
            m.truncate(proof_end - (i - 5));
        }
        cases.push((format!("end_{}", i), m, i < 4));
    }

    // 7. 50 random single/double byte flips across active proof stream
    for i in 0..50 {
        let mut m = orig.clone();
        let flips = 1 + (i % 2);
        for _ in 0..flips {
            let pos = rng.range(p_proof, proof_end);
            m[pos] ^= 1u8 << (rng.range(0, 8) as u8);
        }
        cases.push((format!("flip_{}", i), m, i < 5));
    }

    assert_eq!(cases.len(), 150);
    let mut_mmb = tmp.path().join("mut.mmb");
    let mut o2_checked = 0usize;
    for (label, bytes, force_o2) in &cases {
        fs::write(&mut_mmb, bytes).unwrap();
        let o1_ok = run_oracle1(&tc.mm0_c, &arts.mm0_path, &mut_mmb);
        if o1_ok || *force_o2 {
            let (o2_ok, out) = run_oracle2(&tc, &arts.mm0_path, &mut_mmb, &arts.manifest_path);
            o2_checked += 1;
            assert!(!out.contains("Traceback"), "Oracle 2 traceback on {}:\n{}", label, out);
            assert!(
                !(o1_ok && o2_ok),
                "Dual-Oracle ACCEPTED mutated MMB case '{}'!",
                label
            );
        }
    }
    assert!(o2_checked >= 45, "expected broad Oracle 2 fuzz coverage, got {}", o2_checked);
}

#[test]
fn vscode_extension_manifest_and_syntax_check() {
    let ext_dir = repo_root().join("editors").join("zet-vscode");
    let pkg_str = fs::read_to_string(ext_dir.join("package.json")).unwrap();
    let pkg = parse_json(&pkg_str).expect("valid package.json");
    assert_eq!(pkg.get("version").and_then(Json::as_str), Some(env!("CARGO_PKG_VERSION")));

    for rel in ["language-configuration.json", "syntaxes/zet.tmLanguage.json"] {
        let s = fs::read_to_string(ext_dir.join(rel)).unwrap();
        parse_json(&s).unwrap_or_else(|e| panic!("invalid {}: {}", rel, e));
    }

    let js = ext_dir.join("extension.js");
    assert!(js.is_file());
    if let Ok(out) = Command::new("node").args(["--check"]).arg(&js).output() {
        assert!(
            out.status.success(),
            "node --check failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }

    // LOW-2: lexer supports only `--` line comments, never `/* ... */` block comments
    let lc_str = fs::read_to_string(ext_dir.join("language-configuration.json")).unwrap();
    let lc = parse_json(&lc_str).unwrap();
    assert!(lc.get("comments").unwrap().get("blockComment").is_none());
    let tm_str = fs::read_to_string(ext_dir.join("syntaxes/zet.tmLanguage.json")).unwrap();
    assert!(!tm_str.contains("comment.block.zet"));
}

#[test]
fn regression_gate3_r1_medium1_to_low1() {
    let tmp = TempDir::new("g3_r1");
    let (mut child, mut stdin, mut stdout) = spawn_lsp();

    let send_open = |stdin: &mut ChildStdin, uri: &str, text: &str| {
        send_lsp(
            stdin,
            &Json::obj(vec![
                ("jsonrpc", Json::Str("2.0".into())),
                ("method", Json::Str("textDocument/didOpen".into())),
                (
                    "params",
                    Json::obj(vec![(
                        "textDocument",
                        Json::obj(vec![
                            ("uri", Json::Str(uri.to_string())),
                            ("languageId", Json::Str("zet".into())),
                            ("version", Json::Int(1)),
                            ("text", Json::Str(text.to_string())),
                        ]),
                    )]),
                ),
            ]),
        );
    };

    // initialize
    send_lsp(
        &mut stdin,
        &Json::obj(vec![
            ("jsonrpc", Json::Str("2.0".into())),
            ("id", Json::Int(1)),
            ("method", Json::Str("initialize".into())),
            ("params", Json::obj(vec![("capabilities", Json::obj(vec![]))])),
        ]),
    );
    let _ = recv_until_id(&mut stdout, 1);

    // MEDIUM-1: every single DocumentSymbol in stdlib/04_numbers_hierarchy.zet satisfies
    // range.start <= selectionRange.start <= selectionRange.end <= range.end
    let num_path = repo_root().join("stdlib").join("04_numbers_hierarchy.zet");
    let num_uri = file_uri(&num_path);
    let num_src = fs::read_to_string(&num_path).unwrap();
    send_open(&mut stdin, &num_uri, &num_src);
    let _ = recv_diag_for(&mut stdout, &num_uri);

    send_lsp(
        &mut stdin,
        &Json::obj(vec![
            ("jsonrpc", Json::Str("2.0".into())),
            ("id", Json::Int(2)),
            ("method", Json::Str("textDocument/documentSymbol".into())),
            ("params", Json::obj(vec![("textDocument", Json::obj(vec![("uri", Json::Str(num_uri.clone()))]))])),
        ]),
    );
    let (syms_resp, _) = recv_until_id(&mut stdout, 2);
    let syms = syms_resp.get("result").unwrap().as_arr().unwrap();
    assert!(syms.len() >= 100, "expected >=100 symbols, got {}", syms.len());
    let pos_tuple = |p: &Json| {
        (
            p.get("line").unwrap().as_i64().unwrap(),
            p.get("character").unwrap().as_i64().unwrap(),
        )
    };
    let mut saw_has_sing_mem = false;
    for s in syms {
        let r = s.get("range").unwrap();
        let sr = s.get("selectionRange").unwrap();
        let rs = pos_tuple(r.get("start").unwrap());
        let re = pos_tuple(r.get("end").unwrap());
        let srs = pos_tuple(sr.get("start").unwrap());
        let sre = pos_tuple(sr.get("end").unwrap());
        let nm = s.get("name").unwrap().as_str().unwrap();
        assert!(
            rs <= srs && srs <= sre && sre <= re,
            "invalid DocumentSymbol '{}': range={:?}..{:?}, selectionRange={:?}..{:?}",
            nm, rs, re, srs, sre
        );
        if nm == "has_sing_mem" {
            saw_has_sing_mem = true;
            assert!(sre.1 > srs.1 && re.1 >= sre.1);
        }
    }
    assert!(saw_has_sing_mem, "expected has_sing_mem symbol");
    // Close large doc so subsequent cross-doc refreshes stay crisp
    send_lsp(
        &mut stdin,
        &Json::obj(vec![
            ("jsonrpc", Json::Str("2.0".into())),
            ("method", Json::Str("textDocument/didClose".into())),
            ("params", Json::obj(vec![("textDocument", Json::obj(vec![("uri", Json::Str(num_uri.clone()))]))])),
        ]),
    );
    let _ = recv_diag_for(&mut stdout, &num_uri);

    // MEDIUM-2: didClose on an unsaved broken overlay re-analyzes open importers
    let a_path = tmp.path().join("a.zet");
    let b_path = tmp.path().join("b.zet");
    let a_disk = "budget [FOL] {\n  theorem helper_ok (ph: wff): ph -> ph :=\n    ax_mp(; ax_1(ph, ph), ax_mp(; ax_1(ph, ph -> ph), ax_2(ph, ph -> ph, ph)));\n}\n";
    let b_disk = "import \"a.zet\";\nbudget [FOL] {\n  theorem use_helper (ph: wff): ph -> ph := helper_ok(ph);\n}\n";
    fs::write(&a_path, a_disk).unwrap();
    fs::write(&b_path, b_disk).unwrap();
    let a_uri = file_uri(&a_path);
    let b_uri = file_uri(&b_path);

    send_open(&mut stdin, &b_uri, b_disk);
    assert!(recv_diag_for(&mut stdout, &b_uri).as_arr().unwrap().is_empty());

    // Open `a.zet` with broken overlay removing `helper_ok`
    send_open(&mut stdin, &a_uri, "budget [FOL] {}\n");
    let _ = recv_diag_for(&mut stdout, &a_uri);
    let b_broken = recv_diag_for(&mut stdout, &b_uri);
    assert!(b_broken.as_arr().unwrap().iter().any(|d| d.get("severity").unwrap().as_i64() == Some(1)));

    // Close `a.zet` -> discards unsaved overlay -> `b.zet` must automatically return to 0 errors!
    send_lsp(
        &mut stdin,
        &Json::obj(vec![
            ("jsonrpc", Json::Str("2.0".into())),
            ("method", Json::Str("textDocument/didClose".into())),
            ("params", Json::obj(vec![("textDocument", Json::obj(vec![("uri", Json::Str(a_uri.clone()))]))])),
        ]),
    );
    let _ = recv_diag_for(&mut stdout, &a_uri);
    let b_recovered = recv_diag_for(&mut stdout, &b_uri);
    assert!(
        b_recovered.as_arr().unwrap().is_empty(),
        "expected b.zet diagnostics cleared after closing a.zet, got {:?}",
        b_recovered
    );
    send_lsp(
        &mut stdin,
        &Json::obj(vec![
            ("jsonrpc", Json::Str("2.0".into())),
            ("id", Json::Int(3)),
            ("method", Json::Str("zet/budgetMeter".into())),
            ("params", Json::obj(vec![("textDocument", Json::obj(vec![("uri", Json::Str(b_uri.clone()))]))])),
        ]),
    );
    let (bm_b, _) = recv_until_id(&mut stdout, 3);
    assert_eq!(bm_b.get("result").unwrap().get("errorCount").unwrap().as_i64(), Some(0));

    // MEDIUM-3: unsaved LSP overlay under a symlinked parent directory resolves cleanly
    #[cfg(unix)]
    {
        let real_dir = tmp.path().join("real_dir");
        let sym_dir = tmp.path().join("sym_dir");
        fs::create_dir_all(&real_dir).unwrap();
        std::os::unix::fs::symlink(&real_dir, &sym_dir).unwrap();
        let imp_real = real_dir.join("importer.zet");
        let imp_src = "import \"unsaved_dep.zet\";\nbudget [FOL] {\n  theorem ok (ph: wff): ph -> ph := dep_fn(ph);\n}\n";
        fs::write(&imp_real, imp_src).unwrap();

        let unsaved_sym_uri = file_uri(&sym_dir.join("unsaved_dep.zet"));
        let imp_sym_uri = file_uri(&sym_dir.join("importer.zet"));
        assert!(!real_dir.join("unsaved_dep.zet").exists());

        send_open(
            &mut stdin,
            &unsaved_sym_uri,
            "budget [FOL] {\n  theorem dep_fn (ph: wff): ph -> ph :=\n    ax_mp(; ax_1(ph, ph), ax_mp(; ax_1(ph, ph -> ph), ax_2(ph, ph -> ph, ph)));\n}\n",
        );
        let _ = recv_diag_for(&mut stdout, &unsaved_sym_uri);
        send_open(&mut stdin, &imp_sym_uri, imp_src);
        let imp_diags = recv_diag_for(&mut stdout, &imp_sym_uri);
        assert!(
            imp_diags.as_arr().unwrap().is_empty(),
            "expected symlinked unsaved overlay to resolve cleanly, got {:?}",
            imp_diags
        );
    }

    // LOW-1: UTF-16 code-unit columns for documentSymbol, publishDiagnostics, and zet/goalState
    let uni_dir = tmp.path().join("uni");
    fs::create_dir_all(&uni_dir).unwrap();
    let fol_extra = repo_root().join("stdlib").join("01b_fol_extra.zet");
    fs::write(
        uni_dir.join("中文😀.zet"),
        format!("import \"{}\";\n", fol_extra.display()),
    )
    .unwrap();
    let uni_line = "import \"中文😀.zet\"; budget [FOL] { theorem uni_t (ph: wff): ph -> ph := by { intro h; exact h; }; }";
    let uni_path = uni_dir.join("uni.zet");
    let uni_uri = file_uri(&uni_path);
    send_open(&mut stdin, &uni_uri, uni_line);
    let _ = recv_diag_for(&mut stdout, &uni_uri);

    let thm_u16 = uni_line[..uni_line.find("theorem").unwrap()].encode_utf16().count() as i64;
    let exact_u16 = uni_line[..uni_line.find("exact").unwrap()].encode_utf16().count() as i64;
    send_lsp(
        &mut stdin,
        &Json::obj(vec![
            ("jsonrpc", Json::Str("2.0".into())),
            ("id", Json::Int(4)),
            ("method", Json::Str("textDocument/documentSymbol".into())),
            ("params", Json::obj(vec![("textDocument", Json::obj(vec![("uri", Json::Str(uni_uri.clone()))]))])),
        ]),
    );
    let (us_resp, _) = recv_until_id(&mut stdout, 4);
    let uni_sym = us_resp
        .get("result")
        .unwrap()
        .as_arr()
        .unwrap()
        .iter()
        .find(|s| s.get("name").and_then(Json::as_str) == Some("uni_t"))
        .expect("uni_t symbol");
    assert_eq!(
        uni_sym.get("range").unwrap().get("start").unwrap().get("character").unwrap().as_i64(),
        Some(thm_u16)
    );

    // At `exact` start (UTF-16 col) -> 1 remaining goal (`h : ph |- ph`); after `exact` -> accomplished
    send_lsp(
        &mut stdin,
        &Json::obj(vec![
            ("jsonrpc", Json::Str("2.0".into())),
            ("id", Json::Int(5)),
            ("method", Json::Str("zet/goalState".into())),
            (
                "params",
                Json::obj(vec![
                    ("textDocument", Json::obj(vec![("uri", Json::Str(uni_uri.clone()))])),
                    ("position", Json::obj(vec![("line", Json::Int(0)), ("character", Json::Int(exact_u16))])),
                ]),
            ),
        ]),
    );
    let (gs_before, _) = recv_until_id(&mut stdout, 5);
    assert_eq!(gs_before.get("result").unwrap().get("goalsAccomplished"), Some(&Json::Bool(false)));
    assert_eq!(gs_before.get("result").unwrap().get("col").unwrap().as_i64(), Some(exact_u16 + 1));

    send_lsp(
        &mut stdin,
        &Json::obj(vec![
            ("jsonrpc", Json::Str("2.0".into())),
            ("id", Json::Int(6)),
            ("method", Json::Str("zet/goalState".into())),
            (
                "params",
                Json::obj(vec![
                    ("textDocument", Json::obj(vec![("uri", Json::Str(uni_uri.clone()))])),
                    ("position", Json::obj(vec![("line", Json::Int(0)), ("character", Json::Int(exact_u16 + 2))])),
                ]),
            ),
        ]),
    );
    let (gs_after, _) = recv_until_id(&mut stdout, 6);
    assert_eq!(gs_after.get("result").unwrap().get("goalsAccomplished"), Some(&Json::Bool(true)));

    // Unsolved goal on same Unicode line reports exact UTF-16 diagnostic column of `by`
    let uni_bad = "import \"中文😀.zet\"; budget [FOL] { theorem uni_t (ph: wff): ph -> ph := by { intro h; }; }";
    let by_u16 = uni_bad[..uni_bad.find("by {").unwrap()].encode_utf16().count() as i64;
    send_lsp(
        &mut stdin,
        &Json::obj(vec![
            ("jsonrpc", Json::Str("2.0".into())),
            ("method", Json::Str("textDocument/didChange".into())),
            (
                "params",
                Json::obj(vec![
                    ("textDocument", Json::obj(vec![("uri", Json::Str(uni_uri.clone())), ("version", Json::Int(2))])),
                    ("contentChanges", Json::Arr(vec![Json::obj(vec![("text", Json::Str(uni_bad.into()))])])),
                ]),
            ),
        ]),
    );
    let ud = recv_diag_for(&mut stdout, &uni_uri);
    let err_d = ud.as_arr().unwrap().iter().find(|d| d.get("code").and_then(Json::as_str) == Some("unsolved-goal")).expect("unsolved-goal diag");
    assert_eq!(
        err_d.get("range").unwrap().get("start").unwrap().get("character").unwrap().as_i64(),
        Some(by_u16)
    );

    // Clean shutdown
    send_lsp(
        &mut stdin,
        &Json::obj(vec![
            ("jsonrpc", Json::Str("2.0".into())),
            ("id", Json::Int(7)),
            ("method", Json::Str("shutdown".into())),
            ("params", Json::Null),
        ]),
    );
    let _ = recv_until_id(&mut stdout, 7);
    send_lsp(
        &mut stdin,
        &Json::obj(vec![
            ("jsonrpc", Json::Str("2.0".into())),
            ("method", Json::Str("exit".into())),
            ("params", Json::Null),
        ]),
    );
    assert_eq!(child.wait().unwrap().code(), Some(0));
}
