'use strict';

const vscode = require('vscode');
const cp = require('child_process');
const fs = require('fs');
const path = require('path');

const TIERS = ['FOL', 'BST', 'Z', 'Z_Reg', 'ZF', 'ZFC', 'Inacc1', 'Inacc2', 'TG'];

function escapeHtml(text) {
  return String(text)
    .replace(/&/g, '&amp;')
    .replace(/</g, '&lt;')
    .replace(/>/g, '&gt;')
    .replace(/"/g, '&quot;')
    .replace(/'/g, '&#39;');
}

function resolveExecutable(cfg) {
  const configured = (cfg.get('executablePath') || 'zet').trim();
  if (configured !== 'zet') {
    return configured;
  }
  const folders = vscode.workspace.workspaceFolders || [];
  for (const folder of folders) {
    const releaseBin = path.join(folder.uri.fsPath, 'target', 'release', 'zet');
    if (fs.existsSync(releaseBin)) {
      return releaseBin;
    }
    const debugBin = path.join(folder.uri.fsPath, 'target', 'debug', 'zet');
    if (fs.existsSync(debugBin)) {
      return debugBin;
    }
  }
  return configured;
}

/**
 * Minimal zero-dependency LSP 3.17 JSON-RPC 2.0 client over stdio.
 * Frames are parsed strictly from raw byte Buffers using exact UTF-8 Content-Length.
 */
class ZetLspClient {
  constructor(output, onDiagnostics) {
    this.output = output;
    this.onDiagnostics = onDiagnostics;
    this.proc = null;
    this.nextId = 1;
    this.pending = new Map();
    this.buffer = Buffer.alloc(0);
    this.ready = false;
  }

  start() {
    this.stop();
    const cfg = vscode.workspace.getConfiguration('zet');
    const exe = resolveExecutable(cfg);
    const rootPath = (cfg.get('rootPath') || '').trim();
    const args = ['lsp'];
    if (rootPath) {
      args.push('--root', rootPath);
    }

    const proc = cp.spawn(exe, args, { stdio: ['pipe', 'pipe', 'pipe'] });
    this.proc = proc;
    this.buffer = Buffer.alloc(0);

    proc.stdout.on('data', (chunk) => this._onData(chunk));
    proc.stderr.on('data', (chunk) => {
      this.output.appendLine(`[zet lsp stderr] ${chunk.toString('utf8').trimEnd()}`);
    });
    proc.on('error', (err) => {
      this.ready = false;
      vscode.window.showErrorMessage(`Failed to start Zet LSP (${exe}): ${err.message}`);
      this._rejectAll(err);
    });
    proc.on('exit', (code) => {
      this.ready = false;
      this.output.appendLine(`[zet lsp] exited with code ${code}`);
      this._rejectAll(new Error(`zet lsp exited with code ${code}`));
      if (this.proc === proc) {
        this.proc = null;
      }
    });

    const rootUri =
      vscode.workspace.workspaceFolders && vscode.workspace.workspaceFolders.length > 0
        ? vscode.workspace.workspaceFolders[0].uri.toString()
        : null;

    return this.request('initialize', {
      processId: process.pid,
      rootUri,
      capabilities: {
        textDocument: {
          hover: { contentFormat: ['markdown'] },
          publishDiagnostics: {},
          documentSymbol: {},
          completion: {},
        },
      },
    }).then(() => {
      this.ready = true;
      this.notify('initialized', {});
    });
  }

  _rejectAll(err) {
    for (const [, entry] of this.pending.entries()) {
      entry.reject(err);
    }
    this.pending.clear();
  }

  _send(payload) {
    if (!this.proc || !this.proc.stdin.writable) {
      return false;
    }
    const json = JSON.stringify(payload);
    const byteLen = Buffer.byteLength(json, 'utf8');
    this.proc.stdin.write(`Content-Length: ${byteLen}\r\n\r\n`, 'ascii');
    this.proc.stdin.write(json, 'utf8');
    return true;
  }

  request(method, params) {
    return new Promise((resolve, reject) => {
      const id = this.nextId++;
      this.pending.set(id, { resolve, reject });
      const ok = this._send({ jsonrpc: '2.0', id, method, params });
      if (!ok) {
        this.pending.delete(id);
        reject(new Error('Zet LSP process is not running'));
      }
    });
  }

  notify(method, params) {
    this._send({ jsonrpc: '2.0', method, params });
  }

  _onData(chunk) {
    this.buffer = Buffer.concat([this.buffer, chunk]);
    while (true) {
      let sepIdx = this.buffer.indexOf('\r\n\r\n', 0, 'ascii');
      let sepLen = 4;
      if (sepIdx === -1) {
        sepIdx = this.buffer.indexOf('\n\n', 0, 'ascii');
        sepLen = 2;
      }
      if (sepIdx === -1) {
        return;
      }
      const headerStr = this.buffer.slice(0, sepIdx).toString('ascii');
      const match = /content-length\s*:\s*(\d+)/i.exec(headerStr);
      if (!match) {
        this.output.appendLine('[zet lsp] protocol error: missing Content-Length');
        this.buffer = Buffer.alloc(0);
        return;
      }
      const contentLen = Number.parseInt(match[1], 10);
      const totalLen = sepIdx + sepLen + contentLen;
      if (this.buffer.length < totalLen) {
        return;
      }
      const bodyStr = this.buffer.slice(sepIdx + sepLen, totalLen).toString('utf8');
      this.buffer = this.buffer.slice(totalLen);
      let msg;
      try {
        msg = JSON.parse(bodyStr);
      } catch (err) {
        this.output.appendLine(`[zet lsp] JSON parse error: ${err.message}`);
        continue;
      }
      this._handleMessage(msg);
    }
  }

  _handleMessage(msg) {
    if (Object.prototype.hasOwnProperty.call(msg, 'id') && this.pending.has(msg.id)) {
      const entry = this.pending.get(msg.id);
      this.pending.delete(msg.id);
      if (msg.error) {
        entry.reject(new Error(msg.error.message || `LSP error ${msg.error.code}`));
      } else {
        entry.resolve(msg.result);
      }
      return;
    }
    if (msg.method === 'textDocument/publishDiagnostics' && msg.params) {
      this.onDiagnostics(msg.params.uri, msg.params.diagnostics || []);
    }
  }

  stop() {
    this.ready = false;
    const proc = this.proc;
    this.proc = null;
    if (!proc) {
      return;
    }
    try {
      const shutdown = JSON.stringify({ jsonrpc: '2.0', id: this.nextId++, method: 'shutdown', params: null });
      const exit = JSON.stringify({ jsonrpc: '2.0', method: 'exit', params: null });
      if (proc.stdin.writable) {
        proc.stdin.write(`Content-Length: ${Buffer.byteLength(shutdown, 'utf8')}\r\n\r\n${shutdown}`);
        proc.stdin.write(`Content-Length: ${Buffer.byteLength(exit, 'utf8')}\r\n\r\n${exit}`);
        proc.stdin.end();
      }
    } catch (_) {
      // ignore teardown pipe errors
    }
    setTimeout(() => {
      if (!proc.killed) {
        proc.kill();
      }
    }, 300);
    this._rejectAll(new Error('Zet LSP stopped'));
  }
}

function toVscodeSeverity(sev) {
  switch (sev) {
    case 1:
      return vscode.DiagnosticSeverity.Error;
    case 2:
      return vscode.DiagnosticSeverity.Warning;
    case 3:
      return vscode.DiagnosticSeverity.Information;
    default:
      return vscode.DiagnosticSeverity.Hint;
  }
}

function toVscodeRange(r) {
  return new vscode.Range(
    new vscode.Position(r.start.line, r.start.character),
    new vscode.Position(r.end.line, r.end.character)
  );
}

function renderInfoViewHtml(goalState, budgetMeter) {
  const csp = "default-src 'none'; style-src 'unsafe-inline';";
  let meterHtml = '<p class="muted">Open a <code>.zet</code> file to inspect its axiom-strength meter.</p>';
  if (budgetMeter) {
    const activeIdx = typeof budgetMeter.fileTierIndex === 'number' ? budgetMeter.fileTierIndex : 0;
    const segments = TIERS.map((tier, idx) => {
      const cls = idx <= activeIdx ? 'tier-seg active' : 'tier-seg';
      return `<div class="${cls}" title="${escapeHtml(tier)}">${escapeHtml(tier)}</div>`;
    }).join('');
    const axioms = (budgetMeter.fileSetAxioms || []).length
      ? budgetMeter.fileSetAxioms.map((a) => `<code>${escapeHtml(a)}</code>`).join(' ')
      : '<span class="muted">FOL only (0 set axioms)</span>';
    const rows = (budgetMeter.theorems || [])
      .map((t) => {
        const badge =
          t.status === 'error'
            ? '<span class="badge err">ERR</span>'
            : t.overProvisioned
              ? '<span class="badge warn">OVER</span>'
              : '<span class="badge ok">OK</span>';
        const act = t.actualTier ? escapeHtml(t.actualTier) : '—';
        return `<tr><td>${badge}</td><td><code>${escapeHtml(t.name)}</code></td><td>${act}</td><td>${escapeHtml(t.declaredBudget)}</td></tr>`;
      })
      .join('');
    meterHtml = `
      <div class="summary">File minimal tier: <strong>${escapeHtml(budgetMeter.fileTier)}</strong>
        &nbsp;·&nbsp; Errors: ${escapeHtml(budgetMeter.errorCount)}
        &nbsp;·&nbsp; Warnings: ${escapeHtml(budgetMeter.warningCount)}</div>
      <div class="tier-bar">${segments}</div>
      <div class="axioms">Set axioms: ${axioms}</div>
      ${rows ? `<table class="thm-table"><thead><tr><th></th><th>Theorem</th><th>Actual</th><th>Declared</th></tr></thead><tbody>${rows}</tbody></table>` : ''}
    `;
  }

  let goalHtml = '<p class="muted">Move cursor inside a <code>by { ... }</code> tactic block to inspect live goals.</p>';
  if (goalState && goalState.theorem) {
    const meta = `
      <div class="thm-head">
        <strong>${escapeHtml(goalState.theorem)}</strong>
        <span class="pill">declared: ${escapeHtml(goalState.declaredBudget || '—')}</span>
        <span class="pill">actual: ${escapeHtml(goalState.actualTier || 'unverified')}</span>
      </div>`;
    if (!goalState.inTacticBlock) {
      goalHtml = `${meta}<p class="muted">Term-mode proof (no tactic block at cursor).</p>`;
    } else if (goalState.goalsAccomplished) {
      goalHtml = `${meta}<div class="accomplished">Goals accomplished.</div>`;
    } else {
      const cards = (goalState.goals || [])
        .map((g, idx) => {
          const hyps = (g.hyps || [])
            .map(([hn, hf]) => `<div class="hyp"><span class="hname">${escapeHtml(hn)}</span> : <code>${escapeHtml(hf)}</code></div>`)
            .join('');
          return `
            <div class="goal-card">
              <div class="goal-title">Goal #${idx + 1}</div>
              ${hyps}
              <div class="turnstile"><span class="ts">⊢</span> <code>${escapeHtml(g.target)}</code></div>
            </div>`;
        })
        .join('');
      goalHtml = `${meta}${cards}`;
    }
  }

  return `<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="UTF-8">
<meta http-equiv="Content-Security-Policy" content="${csp}">
<style>
  body { font-family: var(--vscode-font-family, sans-serif); font-size: 13px; padding: 12px; color: var(--vscode-foreground); }
  h2 { font-size: 13px; text-transform: uppercase; letter-spacing: 0.05em; opacity: 0.8; border-bottom: 1px solid var(--vscode-panel-border); padding-bottom: 4px; margin-top: 16px; }
  code { font-family: var(--vscode-editor-font-family, monospace); font-size: 12px; }
  .muted { opacity: 0.7; }
  .thm-head { display: flex; flex-wrap: wrap; gap: 6px; align-items: center; margin-bottom: 8px; }
  .pill { font-size: 11px; padding: 1px 6px; border-radius: 10px; background: var(--vscode-badge-background); color: var(--vscode-badge-foreground); }
  .goal-card { border: 1px solid var(--vscode-panel-border); border-radius: 4px; padding: 8px; margin-bottom: 8px; }
  .goal-title { font-size: 11px; opacity: 0.7; margin-bottom: 4px; }
  .hyp { margin: 2px 0; }
  .hname { font-weight: 600; color: var(--vscode-symbolIcon-variableForeground, #9cdcfe); }
  .turnstile { margin-top: 6px; padding-top: 4px; border-top: 1px dashed var(--vscode-panel-border); }
  .ts { font-weight: 700; color: var(--vscode-terminal-ansiGreen, #4ec9b0); }
  .accomplished { padding: 8px; border-radius: 4px; background: rgba(78, 201, 176, 0.15); color: var(--vscode-terminal-ansiGreen, #4ec9b0); font-weight: 600; }
  .tier-bar { display: grid; grid-template-columns: repeat(9, 1fr); gap: 2px; margin: 8px 0; }
  .tier-seg { text-align: center; font-size: 10px; padding: 4px 2px; border-radius: 2px; background: var(--vscode-editorWidget-border, #3c3c3c); opacity: 0.45; }
  .tier-seg.active { background: var(--vscode-progressBar-background, #0e70c0); color: #fff; opacity: 1; font-weight: 600; }
  .axioms { margin: 6px 0 10px; line-height: 1.6; }
  .thm-table { width: 100%; border-collapse: collapse; font-size: 12px; }
  .thm-table th, .thm-table td { text-align: left; padding: 3px 6px; border-bottom: 1px solid var(--vscode-panel-border); }
  .badge { font-size: 10px; padding: 1px 4px; border-radius: 3px; font-weight: 700; }
  .badge.ok { background: rgba(78, 201, 176, 0.2); color: #4ec9b0; }
  .badge.warn { background: rgba(204, 167, 0, 0.25); color: #cca700; }
  .badge.err { background: rgba(241, 76, 76, 0.25); color: #f14c4c; }
</style>
</head>
<body>
  <h2>Tactic Goal State</h2>
  ${goalHtml}
  <h2>Axiom-Strength Budget Meter</h2>
  ${meterHtml}
</body>
</html>`;
}

let globalClient = null;

function activate(context) {
  const output = vscode.window.createOutputChannel('Zet');
  const diagCollection = vscode.languages.createDiagnosticCollection('zet');
  const statusBar = vscode.window.createStatusBarItem(vscode.StatusBarAlignment.Right, 100);
  statusBar.command = 'zet.openInfoView';
  statusBar.tooltip = 'Open Zet Proof InfoView & Axiom-Strength Budget Meter';

  let infoPanel = null;
  let refreshTimer = null;

  const client = new ZetLspClient(output, (uriStr, rawDiags) => {
    const uri = vscode.Uri.parse(uriStr);
    const list = rawDiags.map((d) => {
      const vd = new vscode.Diagnostic(toVscodeRange(d.range), d.message, toVscodeSeverity(d.severity));
      vd.source = d.source || 'zet';
      if (d.code !== undefined) {
        vd.code = d.code;
      }
      return vd;
    });
    diagCollection.set(uri, list);
    scheduleRefresh();
  });
  globalClient = client;

  function syncOpenDocs() {
    for (const doc of vscode.workspace.textDocuments) {
      if (doc.languageId === 'zet') {
        client.notify('textDocument/didOpen', {
          textDocument: {
            uri: doc.uri.toString(),
            languageId: 'zet',
            version: doc.version,
            text: doc.getText(),
          },
        });
      }
    }
  }

  async function refreshInfoView() {
    const editor = vscode.window.activeTextEditor;
    if (!editor || editor.document.languageId !== 'zet' || !client.ready) {
      statusBar.hide();
      return;
    }
    const uri = editor.document.uri.toString();
    const pos = editor.selection.active;
    try {
      const [goalState, budgetMeter] = await Promise.all([
        client.request('zet/goalState', {
          textDocument: { uri },
          position: { line: pos.line, character: pos.character },
        }),
        client.request('zet/budgetMeter', { textDocument: { uri } }),
      ]);
      if (budgetMeter) {
        const warnMark = budgetMeter.errorCount > 0 ? ' $(error)' : budgetMeter.warningCount > 0 ? ' $(warning)' : ' $(check)';
        statusBar.text = `Zet: ${budgetMeter.fileTier}${warnMark}`;
        statusBar.show();
      }
      if (infoPanel) {
        infoPanel.webview.html = renderInfoViewHtml(goalState, budgetMeter);
      }
    } catch (_) {
      // transient cancellation during restart/edit
    }
  }

  function scheduleRefresh() {
    if (refreshTimer) {
      clearTimeout(refreshTimer);
    }
    refreshTimer = setTimeout(() => {
      refreshTimer = null;
      refreshInfoView();
    }, 60);
  }

  const startServer = () =>
    client
      .start()
      .then(() => {
        syncOpenDocs();
        scheduleRefresh();
      })
      .catch((err) => {
        output.appendLine(`[zet lsp] init failed: ${err.message}`);
      });

  startServer();

  const selector = { language: 'zet', scheme: 'file' };

  context.subscriptions.push(
    output,
    diagCollection,
    statusBar,
    vscode.workspace.onDidOpenTextDocument((doc) => {
      if (doc.languageId === 'zet' && client.ready) {
        client.notify('textDocument/didOpen', {
          textDocument: { uri: doc.uri.toString(), languageId: 'zet', version: doc.version, text: doc.getText() },
        });
      }
    }),
    vscode.workspace.onDidChangeTextDocument((ev) => {
      if (ev.document.languageId === 'zet' && client.ready) {
        client.notify('textDocument/didChange', {
          textDocument: { uri: ev.document.uri.toString(), version: ev.document.version },
          contentChanges: [{ text: ev.document.getText() }],
        });
      }
    }),
    vscode.workspace.onDidSaveTextDocument((doc) => {
      if (doc.languageId === 'zet' && client.ready) {
        client.notify('textDocument/didSave', {
          textDocument: { uri: doc.uri.toString() },
          text: doc.getText(),
        });
      }
    }),
    vscode.workspace.onDidCloseTextDocument((doc) => {
      if (doc.languageId === 'zet' && client.ready) {
        client.notify('textDocument/didClose', { textDocument: { uri: doc.uri.toString() } });
      }
      diagCollection.delete(doc.uri);
    }),
    vscode.window.onDidChangeActiveTextEditor(() => scheduleRefresh()),
    vscode.window.onDidChangeTextEditorSelection(() => scheduleRefresh()),
    vscode.languages.registerHoverProvider(selector, {
      async provideHover(doc, pos) {
        if (!client.ready) {
          return null;
        }
        try {
          const res = await client.request('textDocument/hover', {
            textDocument: { uri: doc.uri.toString() },
            position: { line: pos.line, character: pos.character },
          });
          if (!res || !res.contents) {
            return null;
          }
          return new vscode.Hover(new vscode.MarkdownString(res.contents.value || ''));
        } catch (_) {
          return null;
        }
      },
    }),
    vscode.languages.registerDocumentSymbolProvider(selector, {
      async provideDocumentSymbols(doc) {
        if (!client.ready) {
          return [];
        }
        try {
          const res = await client.request('textDocument/documentSymbol', {
            textDocument: { uri: doc.uri.toString() },
          });
          if (!Array.isArray(res)) {
            return [];
          }
          return res.map((s) => {
            const kind =
              s.kind === 12
                ? vscode.SymbolKind.Function
                : s.kind === 14
                  ? vscode.SymbolKind.Constant
                  : s.kind === 5
                    ? vscode.SymbolKind.Class
                    : s.kind === 11
                      ? vscode.SymbolKind.Interface
                      : vscode.SymbolKind.Namespace;
            return new vscode.DocumentSymbol(s.name, s.detail || '', kind, toVscodeRange(s.range), toVscodeRange(s.selectionRange));
          });
        } catch (_) {
          return [];
        }
      },
    }),
    vscode.languages.registerCompletionItemProvider(
      selector,
      {
        async provideCompletionItems(doc, pos) {
          if (!client.ready) {
            return [];
          }
          try {
            const res = await client.request('textDocument/completion', {
              textDocument: { uri: doc.uri.toString() },
              position: { line: pos.line, character: pos.character },
            });
            if (!Array.isArray(res)) {
              return [];
            }
            return res.map((it) => {
              const ci = new vscode.CompletionItem(it.label);
              ci.detail = it.detail || '';
              return ci;
            });
          } catch (_) {
            return [];
          }
        },
      },
      '[',
      '.'
    ),
    vscode.commands.registerCommand('zet.openInfoView', () => {
      if (infoPanel) {
        infoPanel.reveal(vscode.ViewColumn.Beside, true);
      } else {
        infoPanel = vscode.window.createWebviewPanel('zetInfoView', 'Zet InfoView', vscode.ViewColumn.Beside, {
          enableScripts: false,
          retainContextWhenHidden: true,
        });
        infoPanel.onDidDispose(() => {
          infoPanel = null;
        });
        infoPanel.webview.html = renderInfoViewHtml(null, null);
      }
      refreshInfoView();
    }),
    vscode.commands.registerCommand('zet.verifyFile', () => {
      const editor = vscode.window.activeTextEditor;
      if (!editor || editor.document.languageId !== 'zet') {
        vscode.window.showWarningMessage('Open a .zet file to run Dual-Oracle verification.');
        return;
      }
      const cfg = vscode.workspace.getConfiguration('zet');
      const exe = resolveExecutable(cfg);
      const args = ['verify', editor.document.uri.fsPath];
      const rootPath = (cfg.get('rootPath') || '').trim();
      const cacheDir = (cfg.get('cacheDir') || '').trim();
      if (rootPath) {
        args.push('--root', rootPath);
      }
      if (cacheDir) {
        args.push('--cache-dir', cacheDir);
      }
      output.show(true);
      if (editor.document.isDirty) {
        output.appendLine('[zet] note: buffer has unsaved edits; verifying last saved file on disk.');
      }
      output.appendLine(`$ ${exe} ${args.join(' ')}`);
      cp.execFile(exe, args, { maxBuffer: 4 * 1024 * 1024 }, (err, stdout, stderr) => {
        if (stdout) {
          output.append(stdout);
        }
        if (stderr) {
          output.append(stderr);
        }
        if (err) {
          vscode.window.showErrorMessage(`Zet Dual-Oracle verification FAILED: ${path.basename(editor.document.uri.fsPath)}`);
        } else {
          vscode.window.showInformationMessage(`Zet Dual-Oracle verification PASSED: ${path.basename(editor.document.uri.fsPath)}`);
        }
      });
    }),
    vscode.commands.registerCommand('zet.restartServer', () => {
      startServer();
    })
  );
}

function deactivate() {
  if (globalClient) {
    globalClient.stop();
    globalClient = null;
  }
}

module.exports = { activate, deactivate };
