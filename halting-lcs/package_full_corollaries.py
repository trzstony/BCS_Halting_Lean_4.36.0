#!/usr/bin/env python3
"""Create a reviewed source-only successor. Never modifies the prior ZIP."""
from __future__ import annotations
import argparse
import json
import os
import re
import tempfile
import zipfile
from pathlib import Path

from corollary_release_plan import ROOT, digest, plan, read_config

BASELINE = "Halting-LCS_Lean_4.36.0_Verified.zip"
BASELINE_SHA = "ef4cd05868796162120ebcda9a605b23c60049570cf642abee4096c537bd67d9"
AUDIT_MARKER = "FULL_COROLLARY_AUDIT_PASS"
DECL_AXIOMS = re.compile(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]|'([^']+)' does not depend on any axioms")
AXIOMS = {"Classical.choice", "propext", "Quot.sound"}
PRIVATE = re.compile(r"/workspace/(?:scratch|shared)/|/home/[A-Za-z0-9._-]+/|/Users/[A-Za-z0-9._-]+/|"
    r"(?i:@stonybrook\.edu|(?:gh[opsu]|github_pat)_[a-z0-9_]{20,}|sk-(?:proj-)?[a-z0-9_-]{25,}|"
    r"\bASIA[A-Z0-9]{16}\b|\bAKIA[A-Z0-9]{16}\b)|"
    r"-----BEGIN (?:RSA |OPENSSH |EC )?PRIVATE KEY-----|"
    r"chatgpt\.com/(?:share|c)/[A-Za-z0-9-]{16,}")
ALLOWED_SUFFIX = {".lean", ".toml", ".json", ".md", ".txt", ".tex", ".sh", ".py", ".log", ".yaml", ".yml", ".patch"}
ALLOWED_BASENAME = {"lean-toolchain", "LICENSE", "COPYRIGHT", "NOTICE", "README", "BASELINE-SOURCE-SHA256SUMS"}

def allowed_file(name: str) -> bool:
    p = Path(name)
    return (not p.is_absolute() and "\\" not in name and not set(p.parts) & {"..",".git",".lake","__pycache__","toolchain"}
        and ".olean" not in name and (p.suffix in ALLOWED_SUFFIX or p.name in ALLOWED_BASENAME or p.name.endswith("SHA256SUMS")))

def valid_src(path: str) -> Path:
    p = ROOT/path
    if not allowed_file(path) or not p.is_file() or p.resolve() != p.absolute():
        raise ValueError(f"Unsafe or missing source path: {path}")
    return p

def sanitize_log(data: bytes) -> bytes:
    txt = data.decode("utf-8")
    # Remove transient machine paths from diagnostics, retaining the proof
    # and axiom records. This does not change any included source files.
    txt = txt.replace(str(ROOT)+"/", "")
    txt = re.sub(r"/tmp/[A-Za-z0-9._-]+/(?=[^\s:]+)", "<temporary>/", txt)
    return txt.encode("utf-8")

def checked_audit(path: Path, cfg: dict, cfg_sha: str, plan_sha: str) -> int:
    text = path.read_text()
    expected = {ep["theorem"] for ep in cfg["claims"].values()}
    matches = re.findall(
        rf"^{AUDIT_MARKER} config=([0-9a-f]{{64}}) closure=([0-9a-f]{{64}}) endpoints=(\d+) fresh_modules=(\d+)$",
        text, re.M)
    if (len(matches) != 1 or matches[0][:3] != (cfg_sha, plan_sha, str(len(expected)))
            or int(matches[0][-1]) == 0):
        raise ValueError("No full audit marker matches this manifest, closure, and endpoint list.")
    # Rebuilt source modules may voluntarily print audits of supporting
    # declarations. The replay separately checks and records every configured
    # endpoint, so retain precisely that inventory for the release gate.
    found = {dep or clean: {a.strip() for a in axioms.split(",") if a.strip()}
             for dep, axioms, clean in DECL_AXIOMS.findall(text)
             if (dep or clean) in expected}
    if found.keys() != expected or any(not a <= AXIOMS for a in found.values()):
        raise ValueError("Endpoint axiom audit is missing or uses nonstandard axioms.")
    if "sorryAx" in text or re.search(r"^.*: error:", text, re.M):
        raise ValueError("The final replay contains an error or sorry dependency.")
    return int(matches[0][-1])

def checked_build_ledger(path: Path, cl: dict, cfg_sha: str, plan_sha: str, fresh: int):
    text = path.read_text()
    if (f"Configuration SHA-256: {cfg_sha}" not in text
            or f"Final source closure SHA-256: {plan_sha}" not in text
            or "sorryAx" in text or re.search(r"^.*: error:", text, re.M)):
        raise ValueError("Build ledger is not the successful frozen source replay.")
    witnessed = re.findall(r"^Replaying (\S+) \(([^\n)]+)\)$", text, re.M)
    declared = {x["module"]: x["source"] for x in cl["modules"] if x["kind"] != "papers"}
    if (len(witnessed) != fresh or len(set(n for n,_ in witnessed)) != fresh
            or any(declared.get(n) != p for n,p in witnessed)):
        raise ValueError("Build ledger does not cover the exact successful fresh module count.")

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--config", type=Path, default=ROOT/"COROLLARY_ENDPOINTS.json")
    p.add_argument("--closure", type=Path, default=ROOT/"COROLLARY_SOURCE_CLOSURE.json")
    p.add_argument("--audit", type=Path, default=ROOT/"FULL_COROLLARY_REPLAY_AND_AXIOMS.log")
    p.add_argument("--verify", type=Path, default=ROOT/"FULL_COROLLARY_VERIFY.md")
    p.add_argument("--output", type=Path, default=ROOT/"Halting-LCS_Lean_4.36.0_AllCorollaries.zip")
    p.add_argument("--check-only", action="store_true", help="Verify all inputs and print inventory but write no ZIP.")
    a = p.parse_args()
    if a.output.resolve() == (ROOT/BASELINE).resolve() or a.output.exists():
        raise SystemExit("Refusing to overwrite the previous release or any existing archive.")
    old = ROOT/BASELINE
    if digest(old.read_bytes()) != BASELINE_SHA:
        raise SystemExit("The previous audited archive is missing or modified.")
    cfg = read_config(a.config)
    cl = json.loads(a.closure.read_text())
    if cl != plan(cfg):
        raise SystemExit("The source graph differs from the audited replay. Re-run.")
    cfg_sha, plan_sha = digest(a.config.read_bytes()), digest(a.closure.read_bytes())
    fresh = checked_audit(a.audit, cfg, cfg_sha, plan_sha)
    checked_build_ledger(ROOT/"FULL_COROLLARY_REBUILD_STAGE.log", cl, cfg_sha, plan_sha, fresh)
    if digest((ROOT/"prior/formal/lake-manifest.json").read_bytes()) != cfg["lake_manifest_sha256"]:
        raise SystemExit("The pinned Lake manifest changed.")

    # Keep the source-only baseline exactly; update only the checked new
    # transitive module closure (including deliberate runtime visibility
    # edits) and explicitly allowlisted reviewed release documentation.
    members = {}
    with zipfile.ZipFile(old) as z:
        for name in z.namelist():
            if not name.endswith("/") and name not in {"SOURCE-SHA256SUMS", "VERIFY.md"}:
                if name.endswith(".discarded"):
                    continue
                if not allowed_file(name):
                    raise ValueError(f"Unexpected file in the source-only baseline: {name}")
                members[name] = z.read(name)
        members["PREVIOUS_VERIFICATION_SCOPE.md"] = z.read("VERIFY.md")
        members["BASELINE-SOURCE-SHA256SUMS"] = z.read("SOURCE-SHA256SUMS")
    for item in cl["modules"]:
        name = item["source"]
        data = valid_src(name).read_bytes()
        if digest(data) != item["sha256"]:
            raise ValueError(f"Post-audit source change: {name}")
        if item["kind"] == "native" and members.get(name) != data:
            txt = re.sub(r"/-.*?-/", "", data.decode("utf-8"), flags=re.S)
            txt = re.sub(r"--[^\n]*", "", txt)
            if re.search(r"\b(?:sorry|admit|sorryAx)\b|^\s*(?:private |public )?axiom\b", txt, re.M):
                raise ValueError(f"Unreviewed Lean admission or axiom syntax: {name}")
        members[name] = data

    fixed = ["corollary_release_plan.py", "replay_corollary_endpoints.py", "replay_corollary_endpoints.sh",
        "package_full_corollaries.py", "COROLLARY_PROVENANCE.md", "COROLLARY_RELEASE_WORKFLOW.md",
        "prior/vidick-value-port/LICENSE", "prior/vidick-value-port/PORT.md",
        "OPTIMIZATION_LOG.md", "FULL_COROLLARY_REBUILD_STAGE.log"]
    for name in fixed + cfg.get("extra_files", []):
        data = valid_src(name).read_bytes()
        members[name] = sanitize_log(data) if name.endswith(".log") else data
    members["COROLLARY_ENDPOINTS.json"] = a.config.read_bytes()
    members["COROLLARY_SOURCE_CLOSURE.json"] = a.closure.read_bytes()
    members["FULL_COROLLARY_REPLAY_AND_AXIOMS.log"] = sanitize_log(a.audit.read_bytes())
    members["VERIFY.md"] = a.verify.read_bytes()
    if digest(members["Halting-LCS.tex"]) != "478436052b094d8e9b2c9aae1acc2e8789551f2856d6902c2587be7d0c18cdb4":
        raise ValueError("Original manuscript changed")
    for name, data in members.items():
        if PRIVATE.search(data.decode("utf-8", errors="replace")):
            raise ValueError(f"Private path, contact detail, credential-like token or link in {name}; review before packaging.")
    manifest = "".join(f"{digest(data)}  {name}\n" for name, data in sorted(members.items()))
    members["SOURCE-SHA256SUMS"] = manifest.encode()
    print(f"Audited archive inventory: {len(members)} source and verification files, "
          f"{len(cfg['claims'])} closed endpoint declarations.")
    if a.check_only:
        print("Input audit passed; no archive written.")
        return
    with tempfile.NamedTemporaryFile(dir=a.output.parent, delete=False) as temp:
        candidate = Path(temp.name)
    try:
        with zipfile.ZipFile(candidate, "w", zipfile.ZIP_DEFLATED, compresslevel=8) as z:
            for name, data in sorted(members.items()):
                info = zipfile.ZipInfo(name, date_time=(2026,12,22,0,0,0))
                info.compress_type = zipfile.ZIP_DEFLATED
                info.external_attr = (0o100755 if name.endswith(".sh") else 0o100644) << 16
                z.writestr(info, data, compresslevel=8)
        with zipfile.ZipFile(candidate) as z:
            if z.testzip() is not None or tuple(z.namelist()) != tuple(sorted(members)):
                raise RuntimeError("ZIP inventory or CRC verification failed.")
            if any(z.read(name) != data for name, data in members.items()):
                raise RuntimeError("ZIP data verification failed.")
        # Atomically fail instead of clobbering any prior release.
        os.link(candidate, a.output)
    finally:
        candidate.unlink(missing_ok=True)
    print(f"{a.output.name}: {a.output.stat().st_size:,} bytes")
    print(f"SHA256 {digest(a.output.read_bytes())}")

if __name__ == "__main__":
    main()
