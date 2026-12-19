# Native binary-field multiplication

This is the multiplication primitive for the December 17 manuscript's
answer-reduction verifier. It complements the flat-packet parser and the
already-verified native XOR addition/subtraction.

* `TupleNativeBinaryConvolution` scans each coefficient antidiagonal,
  combines products by XOR, and emits exactly the original padded
  `2e+1` coefficients. The uniform native machine is certified using
  CslibFrontier's bounded list-map and Boolean-fold rules.
* `TupleNativeBinaryReduction` reproduces each existing high-coefficient
  cancellation at the same index and in descending order, keeping every
  padded coefficient. On every loop iteration the encoded state length
  does not increase; a unary counter controls the number of iterations.
  The result agrees with the original counted remainder loop.
* `TupleNativeBinaryFieldMul` composes these stages and returns exactly
  the first `e` coefficients. Its native multitape polynomial-time
  certificate is uniform in the width, the modulus, and both operands.
  `nativeBinaryFieldMul_countedExpr` identifies the result with the
  multiplication node of the counted verifier. For a monic modulus
  of the stated degree, the prior `residueMul_remainder` identifies this
  same result with polynomial remainder, not a replacement algorithm.

Pinned replay:

```sh
lake build Papers.LowTotalDegree.TupleNativeBinaryFieldMul
lake env lean Verification/TupleNativeBinaryFieldMulAxioms.lean
```

This does not certify the native verifier as a whole. The companion
[field-setup proof](TupleNativeBinaryFieldSetup.md) certifies counted
inversion, division, and initial irreducible-modulus search. Their
enumeration cost depends on the chosen field size, which is polynomial in
the manuscript's public layout size rather than the coefficient width alone.
