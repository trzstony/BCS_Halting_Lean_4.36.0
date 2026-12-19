# Native answer comparison

The native comparison modules implement the comparison half of the
December 17 answer-reduction verifier. They use the original flat typed
layouts certified in `TupleNativeWire.md` and the original counted binary
field algorithms certified in `TupleNativeBinaryFieldSetup.md`.

* `TupleNativeWirePivot` scans the original direction in coordinate order and
  produces exactly the existing smallest nonzero field coordinate. For a
  nonzero direction it divides the corresponding checked-point coordinate by
  that pivot value once; for a zero direction it returns no scalar, preserving
  the verifier's separate accepting branch for legal line replies.
* `TupleNativeWireLineCheck` compares every answer-index row against Bob's
  matching row, using the parsed line coefficients and verified Horner fold
  at that exact scalar. It matches the counted line comparison.
* `TupleNativeWireComparison` dispatches the original tag zero, tags one
  through five, and dummy tags six and seven. It preserves the comparison
  of a one-value prediction with Bob's correct leading coordinate, and
  rejects mismatched reply constructors.

Pinned replay:

```sh
lake build Papers.LowTotalDegree.TupleNativeWireComparison
lake env lean Verification/TupleNativeWireComparisonAxioms.lean
```

This does not certify the separate field identity check or generate the
actual succinct source circuit from the sampled source seed. They remain
necessary for the unconditional native accepting-verifier endpoint.
