# Clean-build storage: reviewed procedure, not executed

## Decision

Use a clean checkout with its installed pinned **dependency** artifacts on a
durable filesystem that has about 8 GiB free beyond those artifacts. This
does not touch the active checkout and is the lowest-risk way to obtain a
source re-elaboration. Do not run a clean build while this checkout has only
about 223 MiB free. If the active checkout is the only possible target, a
verified compressed backup of exactly `formal/.lake/build` can make enough
initial space, but the resulting available space is marginal for finishing
the clean build. Put replay output on a separate adequately sized filesystem
and verify sustained build headroom. The replay driver's 2 GiB minimum checks
are only start gates.

`/tmp` currently has about 3.7 GiB free, but is tmpfs, so a backup there is
volatile and consumes memory also used by Lean's private-artifact scanner.
Do not make a tmpfs archive the only copy of prior proof artifacts if an
environment shutdown or memory failure is unacceptable. Uncompressed
`formal/.lake/build` does not fit there.

## Scoped read-only findings

- The root build tree contains 32,014 regular files (5,866,167,219 logical
  bytes; about 5.6 GiB allocated). It contains no symlinks, hard-linked
  regular files, or special files. Its 1,996 generated `.setup.json` files
  account for 4,549,098,855 bytes. A 40-file sample selected evenly by
  file-size rank compressed 90,232,462 bytes to 3,481,406 bytes with
  `tar | zstd -T1 -3`; the actual whole-archive size is not measured.
  The other regular files total 1,317,068,364 logical bytes. A compressed
  backup is likely to fit on tmpfs; this is an estimate, not verification.
- Removing only `.setup.json` would not cause an independent source
  recheck. Pinned Lake generates setup files when compiling but its
  `Module.checkArtifactsExist` does not require them for an up-to-date
  module. Do not remove anything while a writer may be using it.
- Preserve `formal/.lake/packages` (8.8 GiB), `.lake/config`, `.lake/cache`,
  the sibling `build-cache`, pinned toolchain, `lean-toolchain`,
  `lakefile.toml`, `lake-manifest.json`, sources, proof/audit/checkpoint logs,
  and the Cook–Levin source and compatibility trees. No `lake clean`,
  dependency cleanup, `lake update`, or manifest regeneration is needed.
  The checked lake-manifest SHA-256 is
  `b0df67ee404977ed75c3d7b36f666f28bc39b79cbbf1ce22cea16c07ce2f690c`.
- `--no-cache` in pinned Lake disables downloading package build caches;
  it does not prohibit all local artifact reuse. `--rehash` checks source
  and trace content; it does not force up-to-date work to run. The inspected
  current local output maps have only the cslib-frontier scope, not this
  project's root scope. Retain the installed package objects and cache.
  For an independent project-source replay, use no pre-existing root
  build objects or root output maps and inspect the default Lake log.
- The inspected source graph contained 1,993 default modules, with no
  missing project-source imports and no default imports of the MIPRE or
  historical overlay/draft module names. There were 31 orphan compiled
  objects in the root build library, and 34 default source names also
  found in historical formal overlays. Do not put historical
  `.native_overlay*`, `.native_bridge_lib`, or C107 `.checked` before the
  default library. The replay links only objects with default source
  owners; no C101–C103/C107 overlay module name collides with a current
  default source name. Both existing Cslib polynomial versions have
  overlapping declarations, so keep the default audit's two disjoint
  loading strata. These are static checks, not compilation results.
- The snapshot's non-loading audit plan showed 1,990 available compiled
  sources and three missing or stale (ProjectionPCPDyadicSampler,
  ProjectionPCPDyadicCountedGame and ProjectionPCPManuscriptHardness).
  It was partial and does not certify a default build or full audit.

## Backup and validation (only after all writers are stopped)

Use GNU tar and zstd. Run from the release root. Set `BACKUP_ROOT` to an
existing directory on a separately sized, preferably durable filesystem.
Do not continue if a build, direct Lean replay, editor build task, audit, or
another worker can still modify this tree. The archive block below does not
remove or modify project files.

```bash
set -euo pipefail
goal=$(pwd -P)
lake_dir="$goal/formal/.lake"
test -d "$lake_dir/build" && test ! -L "$lake_dir" && test ! -L "$lake_dir/build"
test -f "$goal/formal/lake-manifest.json"
: "${BACKUP_ROOT:?set BACKUP_ROOT to the approved backup filesystem}"
test -d "$BACKUP_ROOT"
test "$(stat -c %d "$BACKUP_ROOT")" != "$(stat -c %d "$lake_dir")"
df -h "$lake_dir" "$BACKUP_ROOT"; free -h
backup=$(mktemp -d "$BACKUP_ROOT/bcs-c107-build.XXXXXXXX")
printf 'Backup directory: %s\n' "$backup"
(
  cd "$goal"
  sha256sum formal/lean-toolchain formal/lakefile.toml formal/lake-manifest.json \
    > "$backup/pinned-inputs.sha256"
)
(
  cd "$lake_dir"
  find build -xdev -printf '%y %p\0' | LC_ALL=C sort -z > "$backup/paths.before"
  find build -xdev -type f -print0 | LC_ALL=C sort -z | xargs -0r sha256sum \
    > "$backup/build-files.sha256"
  tar --format=pax --one-file-system --atime-preserve=system -cf - -- build \
    | zstd -q -T1 -3 -c > "$backup/build.tar.zst.part"
  zstd -q -t "$backup/build.tar.zst.part"
  zstd -q -dc "$backup/build.tar.zst.part" | tar --compare --numeric-owner -f -
  find build -xdev -printf '%y %p\0' | LC_ALL=C sort -z > "$backup/paths.after"
  cmp "$backup/paths.before" "$backup/paths.after"
  sha256sum --check --quiet "$backup/build-files.sha256"
)
mv -- "$backup/build.tar.zst.part" "$backup/build.tar.zst"
(
  cd "$backup"
  sha256sum build.tar.zst > build.tar.zst.sha256
  sha256sum --check build.tar.zst.sha256
)
```

`zstd -t` checks the compressed stream and GNU tar compare reads the
archived members back against the live originals. The path snapshots also
catch additional/missing entries, which a plain compare need not catch;
the file digests are independent rollback evidence. A failed or
interrupted check means keep the original tree.

## Separate removal and rebuild decision

Only after the above succeeds, the backup location/retention is approved,
and writers are still stopped: re-check compressed and pinned digests,
confirm the exact generated path again, and remove **only**
`"$goal/formal/.lake/build"`. The deliberately separate command, if approved,
is `rm -rf --one-file-system -- "$goal/formal/.lake/build"`. Never broaden
it to `.lake`, project roots, dependency paths, archive paths, or source
overlays. If enough disk is still not available, stop rather than deleting
anything else. Run the C107 replay with a new `--output` directory on the
ample output filesystem. Preserve the old archive until both isolated replays
and the whole-project inventory pass; copy proof/audit results off tmpfs before shutdown.

For rollback, stop all writers and make sure no new `build` is at the
destination (move or archive a failed new tree elsewhere if it is worth
retaining). With enough space, run `sha256sum -c build.tar.zst.sha256` in
the backup directory, then
`zstd -dc "$backup/build.tar.zst" | tar --extract --keep-old-files --no-same-owner -C "$lake_dir" -f -`
with pipefail set. Validate `build-files.sha256` from `"$lake_dir"` and the
pinned manifest from `"$goal"`. Archive extraction will not restore the
old inode numbers; compare bytes and paths, not inode IDs.
