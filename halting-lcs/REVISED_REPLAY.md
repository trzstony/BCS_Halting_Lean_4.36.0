# Reproducing the revised verification

This revision preserves the earlier repository and registers only its new
verified source dependency closure. Run the commands below from
`halting-lcs/` with the pinned Lean 4.36.0 toolchain.

```bash
lean --version
lake exe cache get   # optional, to use the pinned Mathlib cache
mapfile -t targets < REVISED_TARGETS.txt
args=()
for module in "${targets[@]}"; do args+=("+$module:olean"); done
lake --no-ansi --fail-fast build "${args[@]}"
sha256sum -c REVISED_SOURCE_SHA256SUMS
```

On a clean checkout, the build may take substantial time; the actual
release validation also replays the same 42 target roots using the
minimal Lake configuration. The proof-route audit modules listed in
`REVISED_TARGETS.txt` check the actual dependency graph, including
forbidden older-emitter and halting-reduction shortcuts. `lake build`
rechecks source through the Lean kernel where rebuilding is needed. The
checked build permits cosmetic linter warnings; the independent endpoint
axiom check below treats warnings as errors.

To repeat the endpoint-only axiom check, extract each named declaration
from the JSON inventory into a temporary Lean source with its **own**
import. This avoids combining overlapping inherited namespaces in one
environment.

```bash
python - <<'PY'
import json, pathlib, subprocess, tempfile
expected = json.load(open("REVISED_ENDPOINTS.json"))
allowed = {"propext", "Classical.choice", "Quot.sound"}
import re
for module, names in expected.items():
    with tempfile.TemporaryDirectory() as tmp:
        p = pathlib.Path(tmp) / "Audit.lean"
        p.write_text("import " + module + "\n\n" +
                     "\n".join("#print axioms " + n for n in names) + "\n")
        result = subprocess.run(
            ["lake", "env", "lean", "--json", "-DwarningAsError=true", str(p)],
            check=True, text=True, capture_output=True)
        found = {}
        for line in result.stdout.splitlines():
            try:
                text = json.loads(line).get("data", "")
            except json.JSONDecodeError:
                continue
            yes = re.fullmatch(r"'(.+)' depends on axioms: \[([\s\S]*)\]", text)
            no = re.fullmatch(r"'(.+)' does not depend on any axioms", text)
            if yes:
                found[yes[1]] = {s.strip() for s in yes[2].split(",") if s.strip()}
            if no:
                found[no[1]] = set()
        assert all(n in found and found[n] <= allowed for n in names), (module, found)
        print("PASS", module)
PY
```

The release's exact axiom inventory and the compact canonical build/proof
route log accompany this report. Axiom audits and kernel acceptance
certify the Lean statements; the mapping to the revised manuscript is
documented separately in `REVISED_VERIFICATION.md`.
