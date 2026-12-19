# Native field setup and division

These modules certify the binary-field search primitives used by the
December 17 answer-reduction verifier. The existing counted algorithms are
unchanged.

* `TupleNativeBinaryEnumeration` proves literal, ordered list equality between the
  CslibFrontier bit enumeration and the little-endian `chargedBinaryTails` list.
  For total native polynomial time the requested width is capped by
  `log₂(25600(h+1))`, where the public layout size `h` is supplied in unary.
  The bound `2^e < 25600(h+1)` for the actual exponent makes the cap inert,
  including for all smaller trial-divisor degrees.
* `TupleNativeBinaryInverse` runs the original first-hit test against serialized
  one. The native optional result equals the serialized counted search result
  before applying the original width-preserving all-zero fallback. Division
  uses exactly this inverse on the denominator and the existing verified
  serialized multiplication.
* `TupleNativeBinaryModulus` appends the monic high bit to the same candidate
  list, checks exactly the degrees zero through `k/2` (skipping zero), and
  tests the original descending padded remainder against zero for each
  divisor. The first candidate whose tests all pass is precisely the counted
  output. For native search, the pinned `findWith` certificate guards
  predicate evaluation with the already-found flag. On first success (or
  first failure for the universal modulus checks), there are no further
  predicate calls; the machine may continue scanning the already-materialized
  encoded list. Neither certificate claims a machine-level bound that
  depends only on the length of the successful prefix.
* `TupleNativeBinaryFieldSetup` also computes the exact public field exponent
  from unary `(h,s)` and proves the original search succeeds on this layout
  whenever `s ≤ h`. No precomputed modulus is supplied to the native machine.

Pinned replay:

```sh
lake build Papers.LowTotalDegree.TupleNativeBinaryFieldSetup
lake env lean Verification/TupleNativeBinaryFieldSetupAxioms.lean
```

This milestone certifies field setup and the arithmetic primitives
independently of the remaining native whole-verifier composition.
