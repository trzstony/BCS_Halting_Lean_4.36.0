# Halting–LCS: Lean 4.36.0 formalization

A Lean 4.36.0 formalization of the manuscript *The halting problem and binary linear-system
games* (`Halting-LCS.tex`). The manuscript gives a polynomial-time reduction from the halting
problem to explicit lists of three-variable equations over 𝔽₂. A halting computation gives a
perfect finite-dimensional operator solution; for a nonhalting computation every
finite-dimensional entangled strategy in the associated game succeeds with probability at most
0.9135. The 90 endpoint declarations cover all 20 numbered results of the manuscript, including
the corollaries of Section 10; Lemmas 4, 5, 7 and 8 are each represented by several theorems.

This folder holds the contents of the archive `Halting-LCS_Lean_4.36.0_AllCorollaries.zip`
unchanged (every file verifies against `SOURCE-SHA256SUMS`). Despite its name, that archive is
the complete formalization: it contains everything in the earlier `…_Verified.zip` (Theorem 1
and Proposition 6) and adds the remaining results through Corollary 20. Added here are a Lake
configuration that builds every Lean file in place, this README and `scripts/gen_lakefile.py`.
All paths below are relative to this folder. The other top-level folders of the repository
hold the earlier release for the December 17 manuscript (`../VERIFY.md`).

## Building

You need [elan](https://github.com/leanprover/elan). From this folder:

```sh
lake exe cache get   # optional: download Mathlib's prebuilt files
lake build
```

* `lean-toolchain` selects Lean 4.36.0.
* `lake-manifest.json` pins the 13 dependencies (PaperLib, Mathlib `fc4f59e5`, cslib,
  cslib-frontier, TauCeti and their dependencies). Its pins are identical to
  `prior/formal/lake-manifest.json`; do not run `lake update`.
* `lakefile.toml` defines 27 libraries, one per source directory, and lists every module.
  After adding or removing a `.lean` file, regenerate it with `python3 scripts/gen_lakefile.py .`
  (Python 3.11 or later).
* Options: the Papers library uses the options of `prior/formal/lakefile.toml` except
  `warningAsError`, so warnings are reported but do not fail the build. The native and port
  libraries use Lean's default options, as the archive's own build does.

**Build status (2026-12-22).** `lake build` compiled all 2,995 modules of the 27 libraries
with no errors and no `sorry`, in 1 h 15 min on 8 cores with about 10 GB of memory at peak.
The pinned packages were prebuilt locally, except for 254 cslib-frontier modules that the
pinned package ships only as source; the build compiled those too. 49 modules print
warnings, all deprecations or linter remarks: 27 in `prior/formal`, from the Mathlib linters
its options enable, plus 16 native and 6 port modules.

## Layout

| Path | Contents |
|---|---|
| `Halting-LCS.tex` | the manuscript (SHA-256 `478436052b094d8e9b2c9aae1acc2e8789551f2856d6902c2587be7d0c18cdb4`) |
| `prior/formal/Papers/LowTotalDegree/` | the prior `Papers.LowTotalDegree` library (2,087 modules, Lean module system) |
| `prior/vidick-value-port/`, `native-code-producer/decision-port-source/` | the ported `MIPRE` library (19 modules) |
| `native-code-producer/` and the other top-level directories | the Halting–LCS development (889 modules, plain Lean files, one library per directory) |
| `VERIFY.md`, `MANUSCRIPT_LABEL_AUDIT.md`, `COROLLARY_*.md`, `*.log` | the archive's verification notes, statement map and replay logs |
| `COROLLARY_ENDPOINTS.json`, `COROLLARY_SOURCE_CLOSURE.json`, `SOURCE-SHA256SUMS` | the 90 endpoint declarations, their source closure, and file hashes |
| `*.py`, `*.sh` at the top level and in `native-code-producer/` | the archive's replay scripts, written for its original build environment |

## Main declarations

`COROLLARY_ENDPOINTS.json` lists all 90 endpoint declarations with their modules, and
`MANUSCRIPT_LABEL_AUDIT.md` maps them to the manuscript's statements. The main ones:

| Manuscript | Declaration | Module |
|---|---|---|
| Theorem 1 (`thm:poly`) | `HaltingLCS.NativeHaltingLCSSpecification.theorem_1_1` | `NativeHaltingLCSVerified` |
| Theorem 1, explicit machine tables | `HaltingLCS.NativeExplicitTableHalting.theorem_for_explicit_tables` | `NativeExplicitTableHalting` |
| Proposition 6 (`prop:main`) | `HaltingLCS.NativeHaltingLCSSpecification.weighted_presentation_verified` | `NativeHaltingLCSVerified` |
| Proposition 13 (`prop:weighted-compile`) | `HaltingLCS.NativeWeightedConversion.weighted_conversion` | `NativeWeightedConversionVerified` |
| Corollary 14 (`cor:algorithm`) | `HaltingLCS.NativeHaltingLCSSpecification.cor_algorithm` | `NativeCorollaryAlgorithm` |
| Proposition 15 (`prop:binary`) | `HaltingLCS.NativeBinaryComparison.binary_comparison` | `NativeBinaryComparisonProposition` |
| Corollary 16 (`cor:decision`) | `HaltingLCS.NativeGridFeasibility.LiteralWire.binary_wire_re_complete_poly` | `NativeBitWireREComplete` |
| Corollary 17 (`cor:mip`) | `HaltingLCS.NativeAdaptiveTranscript.mipStar_eq_RE` | `NativeMIPProofRouteAudit` |
| Corollary 18 (size of the shared state) | `HaltingLCS.NativeHaltingLCSSpecification.verified_shared_state_size_corollary` | `NativeGridSharedStateCorollary` |
| Corollary 19 (finite quotients) | `HaltingLCS.NativeGroupPromiseCode.marked_group_re_complete_bits` | `NativeGroupPromiseBits` |
| Corollary 20 (`cor:separate`) | `HaltingLCS.NativeHaltingLCSSpecification.nonhyperlinear_corollary` | `NativeHaltingLCSNonhyperlinear` |

`lake build` compiles all of them. They cannot all be imported into one Lean environment: the
endpoint modules downstream of `NativeGeneralLawBundle` and the module of Proposition 13, which
uses standalone copies of some of the bundle's sections, both define
`HaltingLCS.NativeBasisParametricJoint.PairRegistry` (see "Import boundary" in `VERIFY.md`).

## Notes on the included documents

* `VERIFY.md` prints the manuscript's SHA-256 with 18 hex digits missing; the full value is the
  one in the table above.
* `COROLLARY_CORRESPONDENCE.md` and `MANUSCRIPT_LABEL_AUDIT.md` are working documents that still
  describe Corollary 17 as pending; the final list of endpoints is `COROLLARY_ENDPOINTS.json`.

## December 28 quadratic revision

The revised degree-two Halting–LCS construction and its revised corollaries
have now been checked end to end in Lean 4.36.0. See
[REVISED_VERIFICATION.md](REVISED_VERIFICATION.md) for the manuscript-to-Lean
mapping, exact axiom and dependency audits, and the distinction between the
actual quadratic compiler and the earlier construction documented above.
[REVISED_REPLAY.md](REVISED_REPLAY.md) gives the pinned replay instructions.
