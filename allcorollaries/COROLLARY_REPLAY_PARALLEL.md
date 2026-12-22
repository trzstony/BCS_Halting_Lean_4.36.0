# Optional bounded parallel checkpoint seed

This is an optional accelerator, not a second release verification path.
No change was made to the running serial driver or its content keys.

The frozen provisional closure has 181 modules requiring fresh checking
under the existing baseline rule, arranged in 17 dependency layers with
22 roots. With equal work per job the ideal two-worker lower bound is 91
job slots, not 17. Actual speed depends on large imports, the memory
cap and retries; no wall-clock speedup is claimed without a pilot.

After all proof workers have finished and the existing checkpoint replay
has exited or has been stopped at an acknowledged checkpoint, run:

```sh
python3 seed_corollary_checkpoints.py \
  --config COROLLARY_ENDPOINTS.json \
  --checkpoint-dir .corollary-replay-checkpoints --jobs 2 \
  --light-memory 3800 --heavy-memory 6400 --limit 8
```

If logs show enough RAM for two workers and the pilot has few heavy
retries, repeat without `--limit`, then run the original serial audit using
the same cache. This accelerator refuses to start during a replay that
owns the cache, or while a strict Lean job is active or queued. It holds
the cache and strict locks in the same order as the primary driver to
avoid deadlock. The machine has about 9.7 GiB of memory, no swap and about
3.3 GiB available disk at initial assessment. Two Lean allocations alone
do not cover process RSS, so the accelerator conservatively admits
parallelism only with at least twice the chosen worker cap plus 950 MiB
available initially. Otherwise it uses one worker. During two-worker
mode it will not launch a second job when the current memory reserve is
under the chosen cap plus 850 MiB. Very memory-hungry jobs can still
require the ordinary serial route.

The root scheduler only admits dependency-ready modules, including
verified transitive prerequisites of cached children. Each light-cap
resource failure waits for its sibling to finish and retries once alone
under the heavy cap; semantic failures stop. Fresh Lean outputs enter the
cache only after a successful strict command and source rehash. Keys use
the same direct/transitive data as the primary replay, so existing
strictly checked entries are retained. For endpoint certification, the
original driver still checks cached artifact bytes, recompiles cache
misses, checks every endpoint and axiom set, rehashes the full closure and
prints the only release-authorizing marker. No pilot output or seeder log
can be used as that marker.

Schedule details are internal to verification; the source archive stays
cache-free. This project-layer replay still uses pinned previous library
artifacts and is not a cold build of Lean or Mathlib.

## If the final joint import does not fit

The normal audit imports all configured modules in one Lean invocation.
If that import fails for memory, time or a confirmed duplicate-name collision after the fresh project rebuild
has already completed, use the independently gated, sequential batched
fallback:

```sh
python3 audit_corollary_checkpoints_batched.py \
  --checkpoint-dir .corollary-replay-checkpoints \
  --modules-per-batch 3 --memory 6400 --time 600s \
  > FULL_COROLLARY_REPLAY_AND_AXIOMS.batched.log 2>&1
```

This fallback refuses an incomplete configuration or any missing strict
fresh checkpoint. It verifies each configured declaration exactly once
in a successful batch, with both `#check` and `#print axioms`. It splits
only on resource failures or a recognized import-only duplicate-name
collision; a one-module failure, any declaration elaboration failure,
or an unexpected axiom blocks the marker. It uses
the same configuration, pinned dependency and source closure identities
as the original checker, and revalidates strict artifacts after the
checks. If the package uses a successful fallback, pass its audit log
as `package_full_corollaries.py --audit` and include the fallback and
seeder helpers as reviewed extra sources. The batched marker certifies
the exact endpoint inventory against one frozen project closure; it
does not assert that the monolithic all-endpoint import fit in memory.
