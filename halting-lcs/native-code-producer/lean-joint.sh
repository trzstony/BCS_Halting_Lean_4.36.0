#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(dirname "$here")"
formal="$root/prior/formal"
union="$(mktemp -d)"
trap 'rm -rf "$union"' EXIT
python - "$union" "$root/literal-tests/.joint-library" "$root/checked-modules" "$formal/.lake/build/lib/lean" <<'PYTHON'
from pathlib import Path
import sys
target, *sources = map(Path, sys.argv[1:])
for source in sources:
    for p in (source / "Papers").rglob("*"):
        if not (".olean" in p.name or p.suffix == ".ir"):
            continue
        out = target / p.relative_to(source)
        out.parent.mkdir(parents=True, exist_ok=True)
        if not out.is_symlink():
            out.symlink_to(p)
PYTHON
export LEAN_NUM_THREADS=1
export LEAN_PATH="${NATIVE_LEAN_OVERLAY:+"${NATIVE_LEAN_OVERLAY}:"}$here:$root/native-local-templates:$root/local-word-gadget:$root/local-word-forward:$root/local-word-forward/build-final:$root/local-weighted-compiler:$root/compact-affine:$root/positive-halting:$root/center-walk:$root/spectral-roots:$root/elementary-extension:$root/auxiliary-gap:$root/weighted-schmidt:$root/explicit-compiler:$root/weighted-row-copy/build:$root/weighted-row-copy:$root/compact-affine/build:$root/native-local-templates/emitter-build:$root/emitter-cost:$root/kernel-code:$root/native-weighted-law:$root/native-weighted-law/.build:$root/field-mask-cost:$root/palette-runtime:$root/literal-tests:$root/detecting-support:$root/local-window:$root/designated-corner:$root/machine-normalization:$union:$formal/.lake/build/lib/lean:$(printf '%s:' "$formal"/.lake/packages/*/.lake/build/lib/lean)"
cd "$here"
"$root/toolchain/bin/lean" -j 1 -DwarningAsError=true "$@"
