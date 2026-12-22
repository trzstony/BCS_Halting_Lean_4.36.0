#!/usr/bin/env python3
"""Resolve a deterministic source closure for the Halting-LCS corollary release."""
from __future__ import annotations
import argparse
import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PRODUCER = ROOT / "native-code-producer"
PAPERS = ROOT / "prior/formal"
PORT = ROOT / "prior/vidick-value-port"
PORT_OVERRIDE = PRODUCER / "decision-port-source"
PACKAGE_ROOT = PAPERS / ".lake/packages"

# Preserve the historical local artifact resolution order.
NATIVE_ROOTS = [ROOT / p for p in (
    "native-code-producer/general-law", "native-code-producer", "native-local-templates",
    "local-word-gadget", "local-word-forward", "local-weighted-compiler", "compact-affine",
    "positive-halting", "center-walk", "spectral-roots", "elementary-extension",
    "auxiliary-gap", "weighted-schmidt", "explicit-compiler", "weighted-row-copy",
    "emitter-cost", "kernel-code", "native-weighted-law", "field-mask-cost", "palette-runtime",
    "literal-tests", "detecting-support", "local-window", "designated-corner",
    "machine-normalization", "trace-vector", "tracial-adapter", "weighted-bit",
)]
IDENT = r"[A-Za-z_][A-Za-z0-9_'.]*"
IMPORT = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s+([^\n]+)", re.M)
BLOCK_COMMENT = re.compile(r"/-.*?-/", re.S)

def imports(src: Path) -> list[str]:
    text = BLOCK_COMMENT.sub("", src.read_text())
    return [
        m for line in IMPORT.findall(text)
        for m in line.partition("--")[0].split()
        if re.fullmatch(IDENT, m)
    ]

def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()

def read_config(path: Path, *, partial: bool = False) -> dict:
    cfg = json.loads(path.read_text())
    needed = {"theorem", "weighted", "unamplified", "re_complete", "mip_re",
              "shared_state", "group_presentation", "nonhyperlinear", "machine_encoding"}
    if partial:
        needed -= {"mip_re"}
    if not isinstance(cfg.get("claims"), dict) or not needed <= cfg["claims"].keys():
        raise ValueError(f"Configure all approved claims (expected keys: {sorted(needed)}).")
    declarations = set()
    for label, ep in cfg["claims"].items():
        for key in ("module", "theorem"):
            if not re.fullmatch(IDENT, ep[key]):
                raise ValueError(f"Invalid Lean {key} for {label}")
        if ep["theorem"] in declarations:
            raise ValueError("Claim entries must name distinct kernel declarations.")
        declarations.add(ep["theorem"])
    return cfg

def find_module(name: str) -> tuple[str, Path, Path] | None:
    file = Path(*name.split(".")).with_suffix(".lean")
    if name.startswith("Papers."):
        candidates = [("papers", PAPERS)]
    elif name.startswith("MIPRE.") or name.startswith("Vidick"):
        candidates = [("port", PORT_OVERRIDE), ("port", PORT)]
    else:
        candidates = [("native", p) for p in NATIVE_ROOTS]
    for kind, source_root in candidates:
        source = source_root / file
        if source.is_file():
            return kind, source_root, source
    return None

def plan(config: dict) -> dict:
    seen, stack = set(), set()
    ordered, external = [], set()
    def visit(name: str):
        if name in seen:
            return
        if name in stack:
            raise ValueError(f"Import cycle at {name}")
        found = find_module(name)
        if found is None:
            if name.startswith(("Papers.", "MIPRE.", "Vidick", "Native")):
                raise FileNotFoundError(f"Missing project source for {name}")
            external.add(name)
        else:
            kind, source_root, source = found
            deps = imports(source)
            stack.add(name)
            for dep in deps:
                visit(dep)
            stack.remove(name)
            ordered.append(dict(module=name, kind=kind,
                root=str(source_root.relative_to(ROOT)),
                source=str(source.relative_to(ROOT)), imports=deps,
                sha256=digest(source.read_bytes())))
        seen.add(name)
    for ep in config["claims"].values():
        visit(ep["module"])
    return {"modules": ordered, "external": sorted(external)}

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--config", type=Path, default=ROOT/"COROLLARY_ENDPOINTS.json")
    p.add_argument("--out", type=Path)
    a = p.parse_args()
    destination = json.dumps(plan(read_config(a.config)), indent=2, sort_keys=True)+"\n"
    if a.out:
        a.out.write_text(destination)
    else:
        print(destination, end="")

if __name__ == "__main__":
    main()
