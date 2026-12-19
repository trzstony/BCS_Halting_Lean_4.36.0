# Whole-project Lean axiom and sorry audit

After a successful pinned build of the project's default Lake target, run from `formal/`:

```sh
lake env lean --version
python3 Verification/whole_project_audit.py --manifest project-audit-manifest.tsv \
  | tee project-axiom-audit.log
```

Use `set -o pipefail` if invoking this as a shell pipeline in CI; the Python
launcher itself propagates Lean's exit status. It uses the installed/pinned
`lake` on PATH, or a path supplied by `--lake`. For a compiler-only check during
development, `--available` can scan the compiled subset; its output explicitly
marks a partial audit and never claims complete coverage.

For a large snapshot, the same scanner can be compiled to a native executable
by the pinned Lean distribution, then invoked with the same Lake search path:

```sh
mkdir -p /tmp/lean-project-audit
lean -c /tmp/lean-project-audit/scanner.c Verification/WholeProjectAxiomAudit.lean
leanc -O2 -o /tmp/lean-project-audit/scanner /tmp/lean-project-audit/scanner.c
python3 Verification/whole_project_audit.py --scanner /tmp/lean-project-audit/scanner \
  --manifest project-audit-manifest.tsv | tee project-axiom-audit.log
```

Both modes read the same retained kernel declarations. Enumeration visits the
private data tables only for selected modules, checks original ownership, and
uses the effective checked declaration to follow dependencies.

Use `--plan-only` (optionally with `--available`) to inspect the
module partition without loading any compiled proof environment.

The launcher inventories every Lean source module in the Lake target's
`Papers/LowTotalDegree` tree, excluding checkpoint/draft paths. `Verification/`,
workspace checkpoints, and staging sources outside that tree are not counted.
It requires the public and private compiled artifacts for each selected source
and rejects artifacts older than their sources. The optional manifest records the ownership stratum and hashes
source, public olean, and private olean for each module (SHA-256). Under other
checkouts, first rebuild with the pinned compiler rather than trusting mtimes
or an old manifest to prove that sources match compiled artifacts. Run this after
concurrent builds have stopped: the scanner loads a substantial private
artifact closure, and the launcher rejects source/artifact changes during a run.

The project includes two versions of the Cslib polynomial backports that use
some of the same Lean declaration names. They work in separate import closures
and cannot be loaded together. The launcher puts newer-Cslib modules and their
dependents in their own stratum and imports strata sequentially. A declaration
counts only in the stratum owning its source module, even if also loaded as a
dependency by the other stratum. The reported counts are added across disjoint
strata, and the axiom sets are unioned. Either a failed stratum or a changing
artifact snapshot invalidates the aggregate.

In Lean, the scanner imports private artifact data, counts kernel declarations
by their owning selected module (including private names and compiler-generated
declarations), traverses constants in retained proofs, definitions, and types,
and follows their dependencies into imported libraries. Dependencies outside
the selected modules contribute to the axiom union but not the project
declaration count. It rejects unresolved references, locally declared axioms,
any occurrence of `sorryAx` (Lean's representation of retained `sorry` or
`admit`), and any reachable axiom other than `propext`, `Classical.choice`,
or `Quot.sound`. It scans actual retained bodies rather than querying the
precomputed per-module `#print axioms` summaries. A count of private *names* is
not the same as the count of declarations absent from public interfaces.

This accepts or rejects the **retained compiled Lean statements and proof
terms**, as supplementary evidence to the successful strict Lake build. It
does not rerun the kernel on every artifact independently, prove that a formal
statement faithfully translates the manuscript, or establish that every
manuscript statement has an endpoint. Those are separate checks.
