# Reproducing the verification

From the `formal/` directory, use the distribution specified by `lean-toolchain`
and the dependency revisions in `lake-manifest.json`.

```sh
lean --version
lake build
lake env lean Verification/Axioms.lean
```

The build uses warning-as-error settings, including the standard Mathlib linters.
`build.log` and `axioms.log` record the verification run. The audit selects
declarations by owning module and checks their transitive dependencies against
the standard Lean allowlist. It also reports the main proof endpoints separately.

- Lean 4.36.0, release commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`.
- The original toolchain, manifest and Lake configuration were unchanged. The
  local dependency checkouts were checked against the exact manifest revisions.
- Only required Mathlib cached targets were fetched. The remaining project and
  dependency modules were built locally; the excluded full cache was not restored.
  This archive contains neither a Lake cache nor compiled Lean artifacts.
- The only original Lean module edited was `Subspace.lean`. Its existing proof
  terms needed pinned-toolchain repairs; its declarations and the original
  `ChoiMap.stability` proof were preserved.

See [the main README](../README.md) for the theorem-to-source map and scope audit.
