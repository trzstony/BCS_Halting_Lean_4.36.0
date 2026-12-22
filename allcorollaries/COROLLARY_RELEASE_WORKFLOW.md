# Final source release workflow

1. Populate COROLLARY_ENDPOINTS.json only once final declarations are
   genuinely checked, using the schema below. Keep the old verified ZIP
   intact. Write FULL_COROLLARY_VERIFY.md from the exact final statements;
   do not copy provisional statuses from COROLLARY_STATUS.md or from the
   working correspondence notes. Cite the original manuscript and explain
   both computational input encodings, exact bounds, proof routes, scope of a
   fresh replay, and the absence of any extra trusted axiom.
2. In the pinned Lean 4.36.0 setup, build the release's listed Papers and
   external prerequisites (Lake manifest unchanged). The planner resolves
   the narrow upstream Vidick finite value port from its licensed source
   tree and selected Games.lean override; the replay compiles those port
   modules from source. On a new installation use the pinned Lean binary at
   toolchain/bin/lean and fetch only needed dependencies/caches where possible.
3. Run from the workspace root:
   
       ./replay_corollary_endpoints.sh > FULL_COROLLARY_REPLAY_AND_AXIOMS.log
   
   Unchanged original modules may use published-baseline prerequisite
   artifacts from the same previously audited workspace. All new sources,
   changed runtime sources, and reverse dependencies of rebuilt sources
   are checked in an empty output directory. Pass --clean-local to rebuild
   all native sources as well. This is not a cold rebuild of every Mathlib
   dependency. The log prints final declarations and their transitive
   axioms and ends with a successful marker tied to exact config and
   source-closure hashes. Do not edit audited modules between replay and
   packaging. Optional: pass --papers-overlay ABSOLUTE_PATH to preregister a
   pinned earlier Papers artifact directory; paths should not go into the ZIP.
4. Run python3 package_full_corollaries.py --check-only. Address any privacy,
   admission or integrity finding before writing an archive. Then run
   python3 package_full_corollaries.py to create the successor ZIP.
   This is deliberately blocked on the exact full audit marker. The old ZIP
   and old package_verified.py are never overwritten.
5. Optional focused logs: include only chosen successful checks for
   NONHYPERLINEAR_REPLAY.log, GRID_NUMERIC_REPLAY.log, the explicit-table
   bridge, and group/encoding/decision/MIP checks. Keep old unsuccessful
   proof variants, private debugging paths, and all compiled artifacts out.
   Native scripts and reviewed docs may be explicitly added to extra_files.
6. Verify source hashes and ZIP inventory on clean extraction before
   delivering. The final source archive contains the original manuscript and
   is for authorized researchers, not an automatic public release.

## Endpoint configuration schema

The JSON object has a pinned lake_manifest_sha256 string, a claims object,
and optional extra_files (workspace-relative reviewed documentation,
successful logs, and reproducibility scripts). Every claims entry contains
module (an import name) and theorem (the fully qualified Lean declaration).
Required keys: theorem, weighted, unamplified, re_complete, mip_re,
shared_state, group_presentation, nonhyperlinear, and machine_encoding.
Use additional distinct entries for exact weighted explicit-table output,
operator-solution alternative, short-answer logarithmic verifier,
arbitrary one-round verifier reverse inclusion, explicit group table
translation, nonembedding endpoint, and actual runtime evidence where
they are delivered. No placeholder or previously conditional declaration
can stand in for an endpoint. Confirm each endpoint's statement against
the manuscript when preparing the final claim-to-code table.

## Resuming a long strict replay

Use a private persistent cache when moving from a frozen provisional set to
the final claim set. For example:

```sh
./replay_corollary_endpoints.sh --partial \
  --checkpoint-dir .corollary-replay-checkpoints \
  --config COROLLARY_ENDPOINTS.provisional.json \
  --plan COROLLARY_SOURCE_CLOSURE.provisional.json \
  > PROVISIONAL_COROLLARY_REPLAY_AND_AXIOMS.log 2>&1
# When the final endpoint configuration is complete:
./replay_corollary_endpoints.sh --checkpoint-dir .corollary-replay-checkpoints \
  > FULL_COROLLARY_REPLAY_AND_AXIOMS.log 2>&1
```

The provisional mode may omit the MIP endpoint and never prints the
release-authorizing marker. It writes a different marker even when every
provisional check succeeds. A checkpoint is committed only after the
strict Lean invocation succeeds and its source hash is rechecked. Its key
binds the exact module source and transitive local dependencies, identities
of reused pinned artifacts, the Lean binary/version, pinned Lake manifest,
previous baseline, and the replay commands. Artifact payloads are rehashed
before reuse. The final run still rechecks every configured endpoint and
its transitive axiom set and rejects any source/config change during replay.
Its log distinguishes newly rebuilt modules from kernel-checked modules
reused from exact matching checkpoints. The cache is never packaged.
This is a fresh project-layer replay against pinned earlier library
artifacts; it is not a claim that Mathlib or the Lean toolchain was built
cold in the final run.
