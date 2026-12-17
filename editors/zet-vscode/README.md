# Zet for VS Code (`zet-vscode`)

Zero-`npm`-dependency VS Code extension for **Zet** (`.zet`), backed directly by the native Rust LSP server `zet lsp`.

## Features

- **Syntax highlighting & bracket matching** (`syntaxes/zet.tmLanguage.json`, `language-configuration.json`) for Zet declarations, `--` line comments (matching `src/lexer.rs` 1:1), 9-tier budget profiles, tactics (`eq_chain`, `arith`, `tauto`, `soft_type`, `simp`, `rw`, `calc`, ...), and frozen 27 axioms.
- **Live diagnostics**: red squiggles for syntax, proof, unsolved-goal, and budget-violation errors; yellow warnings for over-provisioned theorem budgets (e.g. a theorem in `budget [ZFC]` whose proof only needs `FOL`).
- **Hover**: signatures, minimal axiom tier, declared budget, exact set-axiom footprint, `@[simp]` / cluster roles, and soft-type binder info.
- **Document symbols & completion**: outline of `budget` blocks, `def`, `theorem`, `soft_type`, and `cluster` declarations, plus completion for keywords, tactics, tiers, soft types, defs, and theorems.
- **Zet InfoView (`Zet: Open Proof InfoView & Budget Meter`)**: live tactic goal state (`zet/goalState`) and 9-tier axiom-strength bar (`zet/budgetMeter`), with a compact status bar tier indicator. Rendered with strict HTML escaping and `enableScripts: false` (`Content-Security-Policy: default-src 'none'; style-src 'unsafe-inline';`).
- **Dual-Oracle verification (`Zet: Verify Active File (Dual-Oracle)`)**: invokes `zet verify` (Oracle 1 `mm0-c` + Oracle 2 `audit_mmb_axioms.py`).

## Quick Start

1. Build `zet`:
   ```bash
   cargo build --release
   ```
2. Open `editors/zet-vscode` in VS Code and press `F5` (Extension Development Host), or symlink `editors/zet-vscode` into `~/.vscode/extensions/zet-lang-0.4.0`.
3. Optionally configure `zet.executablePath`, `zet.rootPath`, and `zet.cacheDir` in VS Code settings (if left as `"zet"`, the extension auto-checks `target/release/zet` and `target/debug/zet` in the open workspace).

## Packaging Check & Verification Scope

Validate manifest metadata, zero external `require()` imports, CSP/escaping guards, and optional `.vsix` ZIP assembly without `vsce`:

```bash
node --check editors/zet-vscode/extension.js
python3 tools/check_vsix_package.py --out /tmp/zet-lang.vsix
```

> **Verification scope**: Verified via static audit, `node --check`, mocked Node.js harnesses (XSS escaping, CSP, split 4-byte UTF-8 Buffer framing, strict `DocumentSymbol` containment), and offline `.vsix` archive validation. A live VS Code desktop GUI smoke test and `vsce` Marketplace publish have not yet been recorded.
