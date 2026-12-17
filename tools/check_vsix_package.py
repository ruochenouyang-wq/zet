#!/usr/bin/env python3
"""Offline `.vsix` manifest, security, and archive validator for `editors/zet-vscode/`.

Zero external dependencies (Python stdlib only). Note: this validates packaging
metadata, zero external npm `require()` dependencies, CSP/escaping guards, and
optional `.vsix` ZIP assembly without `vsce`; it is NOT a Marketplace publish
or a live VS Code desktop GUI smoke test.
"""

import argparse
import json
import re
import sys
import zipfile
from pathlib import Path
from xml.etree import ElementTree as ET
from xml.sax.saxutils import escape

ROOT = Path(__file__).resolve().parent.parent
EXT_DIR = ROOT / "editors" / "zet-vscode"
CARGO_TOML = ROOT / "Cargo.toml"

REQUIRED_FILES = [
    "package.json",
    "extension.js",
    "language-configuration.json",
    "syntaxes/zet.tmLanguage.json",
    "README.md",
]

ALLOWED_REQUIRES = {"vscode", "child_process", "fs", "path"}


def cargo_version() -> str:
    txt = CARGO_TOML.read_text(encoding="utf-8")
    m = re.search(r'^version\s*=\s*"([^"]+)"', txt, re.MULTILINE)
    if not m:
        raise SystemExit("Could not locate version in Cargo.toml")
    return m.group(1)


def validate() -> dict:
    for rel in REQUIRED_FILES:
        p = EXT_DIR / rel
        if not p.is_file():
            raise SystemExit(f"Missing required extension file: {p}")

    pkg = json.loads((EXT_DIR / "package.json").read_text(encoding="utf-8"))
    for key in ["name", "displayName", "description", "version", "publisher", "license", "engines", "main", "contributes"]:
        if key not in pkg or not pkg[key]:
            raise SystemExit(f"package.json missing required field '{key}'")

    cv = cargo_version()
    if pkg["version"] != cv:
        raise SystemExit(f"Version mismatch: package.json={pkg['version']} vs Cargo.toml={cv}")

    if not re.match(r"^\d+\.\d+\.\d+", pkg["version"]):
        raise SystemExit(f"Invalid semver version: {pkg['version']}")

    if "vscode" not in pkg["engines"]:
        raise SystemExit("package.json missing engines.vscode")

    if pkg.get("dependencies"):
        raise SystemExit(f"Expected zero npm runtime dependencies, found: {pkg['dependencies']}")

    if (EXT_DIR / "node_modules").exists():
        raise SystemExit("Unexpected node_modules directory inside editors/zet-vscode/")

    # Validate JSON config files & verify `/* ... */` block comments are absent (lexer has only `--`)
    lc = json.loads((EXT_DIR / "language-configuration.json").read_text(encoding="utf-8"))
    if "blockComment" in lc.get("comments", {}):
        raise SystemExit("language-configuration.json must not declare unsupported blockComment")

    tm_raw = (EXT_DIR / "syntaxes/zet.tmLanguage.json").read_text(encoding="utf-8")
    tm = json.loads(tm_raw)
    if tm.get("scopeName") != "source.zet":
        raise SystemExit(f"Unexpected grammar scopeName: {tm.get('scopeName')}")
    if "comment.block.zet" in tm_raw:
        raise SystemExit("zet.tmLanguage.json must not declare unsupported comment.block.zet")

    # Verify contributes paths resolve inside EXT_DIR
    contrib = pkg["contributes"]
    for lang in contrib.get("languages", []):
        cfg = lang.get("configuration")
        if cfg and not (EXT_DIR / cfg).is_file():
            raise SystemExit(f"Missing language configuration path: {cfg}")
    for gram in contrib.get("grammars", []):
        gp = gram.get("path")
        if gp and not (EXT_DIR / gp).is_file():
            raise SystemExit(f"Missing grammar path: {gp}")

    # Verify extension.js uses only allowed built-in/vscode requires and enforces webview hardening
    js = (EXT_DIR / "extension.js").read_text(encoding="utf-8")
    reqs = set(re.findall(r"require\(['\"]([^'\"]+)['\"]\)", js))
    disallowed = reqs - ALLOWED_REQUIRES
    if disallowed:
        raise SystemExit(f"Disallowed require() in extension.js: {sorted(disallowed)}")
    if "enableScripts: false" not in js:
        raise SystemExit("extension.js must keep webview enableScripts: false")
    if "default-src 'none'; style-src 'unsafe-inline';" not in js:
        raise SystemExit("extension.js missing strict webview Content-Security-Policy")
    if "function escapeHtml(" not in js:
        raise SystemExit("extension.js missing escapeHtml sanitizer")

    return pkg


def build_vsix(pkg: dict, out_path: Path) -> None:
    out_path.parent.mkdir(parents=True, exist_ok=True)
    pub = escape(pkg["publisher"])
    name = escape(pkg["name"])
    ver = escape(pkg["version"])
    disp = escape(pkg["displayName"])
    desc = escape(pkg["description"])
    eng = escape(pkg["engines"]["vscode"])

    content_types = (
        '<?xml version="1.0" encoding="utf-8"?>\n'
        '<Types xmlns="http://schemas.openxmlformats.org/package/2006/content-types">\n'
        '  <Default Extension="json" ContentType="application/json"/>\n'
        '  <Default Extension="js" ContentType="application/javascript"/>\n'
        '  <Default Extension="md" ContentType="text/markdown"/>\n'
        '  <Default Extension="vsixmanifest" ContentType="text/xml"/>\n'
        "</Types>\n"
    )
    manifest = (
        '<?xml version="1.0" encoding="utf-8"?>\n'
        '<PackageManifest Version="2.0.0" xmlns="http://schemas.microsoft.com/developer/vsx-schema/2011">\n'
        "  <Metadata>\n"
        f'    <Identity Language="en-US" Id="{name}" Version="{ver}" Publisher="{pub}"/>\n'
        f"    <DisplayName>{disp}</DisplayName>\n"
        f"    <Description>{desc}</Description>\n"
        "  </Metadata>\n"
        "  <Installation>\n"
        f'    <InstallationTarget Id="Microsoft.VisualStudio.Code" Version="{eng}"/>\n'
        "  </Installation>\n"
        "  <Dependencies/>\n"
        "  <Assets>\n"
        '    <Asset Type="Microsoft.VisualStudio.Code.Manifest" Path="extension/package.json" Addressable="true"/>\n'
        '    <Asset Type="Microsoft.VisualStudio.Services.Content.Details" Path="extension/README.md" Addressable="true"/>\n'
        "  </Assets>\n"
        "</PackageManifest>\n"
    )

    with zipfile.ZipFile(out_path, "w", compression=zipfile.ZIP_DEFLATED) as zf:
        zf.writestr("[Content_Types].xml", content_types)
        zf.writestr("extension.vsixmanifest", manifest)
        for rel in sorted(REQUIRED_FILES):
            zf.write(EXT_DIR / rel, f"extension/{rel}")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", type=Path, default=None, help="Optional output .vsix ZIP archive path")
    args = ap.parse_args()

    pkg = validate()
    if args.out is not None:
        build_vsix(pkg, args.out)
        with zipfile.ZipFile(args.out, "r") as zf:
            bad = zf.testzip()
            if bad is not None:
                raise SystemExit(f"Corrupt entry in generated VSIX: {bad}")
            names = set(zf.namelist())
            for req in ["[Content_Types].xml", "extension.vsixmanifest"] + [f"extension/{r}" for r in REQUIRED_FILES]:
                if req not in names:
                    raise SystemExit(f"Missing entry '{req}' in generated VSIX")
            ct_root = ET.fromstring(zf.read("[Content_Types].xml"))
            for elem in ct_root.iter():
                if elem.tag.endswith("Default"):
                    ext = elem.attrib.get("Extension", "")
                    if not ext or ext.startswith("."):
                        raise SystemExit(f"Invalid OPC [Content_Types].xml Extension={ext!r} (must omit leading '.')")
            ET.fromstring(zf.read("extension.vsixmanifest"))
        print(f"OK [vsix]: validated & packed {pkg['publisher']}.{pkg['name']}@{pkg['version']} -> {args.out} ({args.out.stat().st_size} bytes)")
    else:
        print(f"OK [vsix-meta]: validated {pkg['publisher']}.{pkg['name']}@{pkg['version']} ({len(REQUIRED_FILES)} files, 0 npm deps)")


if __name__ == "__main__":
    main()
