# LIN-MIP* = RE — Lean 4 formalization

**Honghao Fu, Nengkun Yu, Xingjian Zhang, and Tianrun Zhao**

This repository contains the Lean 4.36.0 formalization accompanying the paper [**LIN-MIP* = RE** (arXiv:2612.47621)](https://arxiv.org/abs/2612.47621) ([PDF](https://arxiv.org/pdf/2612.47621), [Hexagon](https://hexagonmath.org/2612.11903v1)).

The formalized results include:

- **Theorem 1:** a deterministic polynomial-time reduction from the halting problem to binary linear-system games with exactly three distinct variables per equation, perfect completeness, and soundness at most `0.9135`.
- **Theorem 2:** quantum soundness of the total-degree line-versus-point test for maximally entangled strategies, with a decoding error linear in the rejection probability.
- The revised quadratic construction and consequences of the reduction, including `MIP* = RE` without recursive compression and a finitely presented non-hyperlinear group.

The main development is in [`halting-lcs/`](halting-lcs/). The other top-level development files and [earlier verification report](VERIFY.md) document an earlier manuscript version.

## Where to start

| Result | Lean declaration / source |
| --- | --- |
| Theorem 1 — halting to three-variable linear systems | [`HaltingLCS.NativeRevisionQuadraticFinal.linmip_halting`](halting-lcs/native-code-producer/NativeRevisionQuadraticFinal.lean) |
| Theorem 1 — explicit machine encoding | [`HaltingLCS.NativeRevisionQuadraticFinal.explicit_machine_tables`](halting-lcs/native-code-producer/NativeRevisionQuadraticFinal.lean) |
| Theorem 2 — line-versus-point decoding | [`Papers.LowTotalDegree.BCSHalting.HaltingLCSRevisedTracial.polynomial_decoder`](halting-lcs/prior/formal/Papers/LowTotalDegree/BCSHalting/HaltingLCSRevisedTracial.lean) |
| Weighted presentation and uniform mean-defect theorem | [`HaltingLCS.NativeRevisionQuadraticFinal.weighted_presentation_revised`](halting-lcs/native-code-producer/NativeRevisionQuadraticFinal.lean) |
| Fixed-gap `MIP* = RE` | [`HaltingLCS.NativeAdaptiveTranscript.quadratic_mipStar_eq_RE`](halting-lcs/native-code-producer/NativeRevisionQuadraticMIPComplete.lean) |
| Finitely presented non-hyperlinear group | [`HaltingLCS.NativeRevisionConsequencesActualQC.standalone2_group_corollary`](halting-lcs/native-code-producer/NativeStandalone2Nonhyperlinear.lean) |

Some declarations are defined in a module imported by the indicated entry point. The [revision-specific verification report](halting-lcs/STANDALONE2_VERIFICATION.md) maps the manuscript's revised statements to the checked Lean declarations; the [revised verification report](halting-lcs/REVISED_VERIFICATION.md) includes the full endpoint mapping and proof-route details.

## Build and reproduce

Install [elan](https://github.com/leanprover/elan), then run:

```sh
git clone https://github.com/trzstony/BCS_Halting_Lean_4.36.0.git
cd BCS_Halting_Lean_4.36.0/halting-lcs
lean --version
lake exe cache get  # optional: download pinned Mathlib cache
lake build
```

The [Lean toolchain](halting-lcs/lean-toolchain) is pinned to **4.36.0**, and [`lake-manifest.json`](halting-lcs/lake-manifest.json) pins package dependencies. Do not run `lake update` when reproducing the verification. A full build may require substantial disk space, memory, and time.

For a focused replay of the revised target modules and endpoint axiom checks, follow [`halting-lcs/REVISED_REPLAY.md`](halting-lcs/REVISED_REPLAY.md); the five additional standalone2 modules and their build command appear in [`STANDALONE2_VERIFICATION.md`](halting-lcs/STANDALONE2_VERIFICATION.md#follow-up-verification). The project also has a more detailed [development README](halting-lcs/README.md).

## Verification and axioms

The December 28 verification completed with Lean 4.36.0. The revised release passed 42 target-module builds and 94 named endpoint axiom checks; the standalone2 follow-up added five target modules and 14 named checks (including five re-audits of existing declarations). The audited conclusions depend only on the standard Lean axioms:

```text
propext
Classical.choice
Quot.sound
```

No extra mathematical axioms or `sorry` are required for those audited endpoints. The earlier conditional hypotheses needed by the quadratic construction are discharged by formally verified sufficient results. The concrete compiler also establishes a stronger negative-case bound of `0.9134`.

- [Revised endpoint inventory](halting-lcs/REVISED_ENDPOINTS.json)
- [Standalone2 axiom audit](halting-lcs/STANDALONE2_AXIOMS.log)
- [Standalone2 release manifest](halting-lcs/STANDALONE2_RELEASE_MANIFEST.json)
- [Verified source snapshot (December 28, 2026)](https://github.com/trzstony/BCS_Halting_Lean_4.36.0/tree/476b5d2504c1d237481095c8e248cb4a45adcb69)

Lean verifies the precise formal statements. The correspondence to the paper is documented in the reports above, including their stated scope and limitations; it is not a separate machine-checked translation of the prose.

A compact ancillary source artifact with restoration instructions is also available in the [Hexagon source files](https://hexagonmath.org/src/2612.11903v1/files).

## Citation

```bibtex
@misc{fu2026linmip,
  title         = {{LIN-MIP}* = {RE}},
  author        = {Fu, Honghao and Yu, Nengkun and Zhang, Xingjian and Zhao, Tianrun},
  year          = {2026},
  eprint        = {2612.47621},
  archivePrefix = {arXiv},
  primaryClass  = {quant-ph},
  url           = {https://arxiv.org/abs/2612.47621}
}
```
