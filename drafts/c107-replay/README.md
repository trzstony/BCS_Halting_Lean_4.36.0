# Pinned manuscript verification replay

From the release root (the directory containing `formal/` and `drafts/`):

```sh
python3 drafts/c107-replay/replay.py --check
python3 drafts/c107-replay/replay.py
```

`--check` is read-only and does not invoke a build or audit. The full
command stops at the first failure and keeps its logs and artifacts.
The output defaults to a newly created `c107-replay-…/` directory.
`--output /path/to/new-directory` selects a new directory on another
disk; it will never replace an existing directory.

## Inputs and resources

- Linux, Python 3.9 or newer, Git (for checking package checkout pins),
  and the pinned Lean distribution, including Lake and `leanc`. Place
  the distribution in `toolchain/`, or pass `--toolchain /path/to/lean`.
  The replay checks Lean 4.36.0 and its release commit, Lake's Lean
  version, `formal/lean-toolchain`, and the SHA-256 of the unchanged
  `formal/lake-manifest.json`. It checks the recorded HEAD for each
  installed Lake package with Git metadata.
- Install the Lake dependency checkouts and their matching Lean build
  artifacts in `formal/.lake/packages/` before replay. Cache hydration
  is a separate setup step; the script uses `--no-cache` to avoid
  downloading or substituting remote build caches during replay. The
  package checkout paths, cached objects, and traces must match the
  pinned compiler and manifest. A configured local `LAKE_CACHE_DIR`
  is respected, defaulting to `build-cache/`.
- Supply the [pinned upstream MIPRE source](https://github.com/vidick/MIPRE-formalization/tree/5926bdff5db621f44682a101007ef2fe3ae8d970)
  at `upstream-mipre/`, or pass `--mipre /path/to/checkout` for a
  checkout or source export at that commit. Every file used from it
  must match the included SHA-256 inventory; no upstream build outputs
  or upstream toolchain are used. The staged `repetition-port/` also
  works if its relevant source files match those hashes.
- Keep `drafts/c101-source-runtime/`, `drafts/c102-source-runtime/`,
  `drafts/c103-cook-levin-source/`, and `drafts/c107-answer-log/` from
  this release. The preflight checks the C102 and C103 bundle manifests
  and validates import order. The replay snapshots the staged inputs
  and refuses a pass if they change.
- Keep the source-only `vidick-value-port/` from this release, or select
  its location with `--vidick-port /path/to/port`. The source SHA-256
  inventory pins its 18 ported MIPRE modules, nine local bridge
  modules, five audit files, and Apache-2.0 license. This is a separate
  source port from the Cook–Levin compatibility closure. Installed
  Vidick object files are not an input.
- Prefer a clean checkout whose **dependency** artifacts are installed
  but whose own `formal/.lake/build/` has not been restored. This forces
  the default project sources through Lean. In a reused checkout, Lake
  can legitimately reuse current local artifacts; `--rehash` checks
  content rather than trusting stored hashes but does not force already
  valid jobs to run. Do not clean or remove another run's artifacts.
  Allow about 8 GiB additional free space beyond the dependency cache
  for a clean build. For reference, this project's used dependency
  tree was about 8.8 GiB and its populated project build 5.6 GiB.
  The script's 2 GiB initial check is only a lower bound, not a clean
  build estimate. Run without concurrent writes to this checkout.

## What runs

1. Run the project’s **default** Lake build with the checked project
   options. Then request the supplemental Mathlib module targets:
   `Mathlib.Computability.Language`, `Mathlib.Data.Sign.Defs`, and
   `Mathlib.Analysis.CStarAlgebra.CStarMatrix`. These supplement the
   installed cache and may already be current; they are logged
   separately from the default target.
2. Use a fresh isolated overlay. Link the source-owned default
   `Papers` objects into its search root, but compile all 80 pinned
   MIPRE compatibility modules from their sources in dependency order.
   This reproduces the C103 namespace relocation and small import/name
   ports. The legacy compatibility source builds allow historical
   upstream warnings; the overlay proof builds use warning-as-error.
   Recheck the needed C101/C102 native inputs, the C103 padded protocol,
   and all four C107 ceiling-log modules. The C103 proof uses the
   original full `MIPRE.TM.Interp.Run`, so the standalone C102 extract
   and the superseded C102 Eval/PolyTime pair are not put in the same
   import closure. The old `.native_bridge_lib`, `.native_overlay`,
   and C107's `.checked` directory are not reused.
3. Check the C101, C102 (against its final C103 bridge), C103 and C107
   endpoint axiom queries against the fresh overlay. Reject any axiom
   except `propext`, `Classical.choice`, and `Quot.sound`.
4. In a fresh, separate Vidick source and object root, recompile all 27
   source modules in dependency order and run its five axiom files
   (41 queries). This is the wire-promise and RE bridge described in
   `vidick-value-port/PORT.md`, including
   `VidickWirePromiseTheorem.wire_promise_re_complete`,
   `halt_wire_reduction`, and `universal_game_gap_semidecider`. The
   Vidick search path consists only of its freshly generated objects
   followed by the default Lake path. It does not include Cook–Levin
   or the original port directory: their `MIPRE` module names overlap.
   The older upstream source may emit compatibility warnings, but a
   sorry warning or a failed/missing axiom query is an error.
5. Build the existing native whole-project scanner and run the
   default-project artifact inventory with **neither** overlay path. The
   scanner requires complete Lake artifact coverage, checks retained
   public/private declaration bodies, and rejects sorry, local
   axioms, unresolved references, or nonstandard reachable axioms.
   The driver requires `FULL PROJECT AXIOM AUDIT PASS` and retains
   `whole-project-inventory.tsv` and `whole-project-audit.log`.

The whole-project inventory covers the default Lake source tree. The
isolated Cook–Levin and Vidick declarations are covered by their own
source replays and axiom queries, not by that inventory. These checks
do not establish manuscript-to-Lean correspondence beyond their
formal statements.

## Smoke checks for this driver

The driver was checked in read-only mode against the pinned toolchain,
installed package pins, both supported upstream source layouts, and the
published checkpoint hashes and import plans. Its relocated Cook–Levin
inputs were compared byte-for-byte with the previous checked compatibility
sources. The Vidick preflight checks that each declared port import has a
source and that its project imports exist under the default source tree.
The December 18 release ran the full driver successfully on Linux with no
pre-existing project build artifacts and 4,595 targeted Mathlib cache files.
The build checked 2,018 project modules, then replayed both isolated ports.
The whole-project audit scanned 42,424 declarations (11,234 private names)
and found only `propext`, `Classical.choice`, and `Quot.sound`. The isolated
Cook–Levin and wire-promise ports passed their 91 and 41 endpoint queries,
respectively. See the archived clean replay logs and manifest for evidence.
Earlier strict Lean run logs are separate evidence.
