# Native factored identity and supplied-register verification

This certifies the second half of the December 17 verifier's arithmetic
decision and composes it with the already checked reply comparison.

* `TupleNativeFieldFolds` implements the exact right-associated finite
  sums and products of the counted checker using the native binary-field
  algorithms. Every accumulator has at most the field width, including
  for malformed machine inputs.
* `TupleNativeGateIdentity` evaluates each gate's original eight Boolean
  rows in their original bit order, using the same complements, products,
  Boolean acceptance bit, and sum. It produces the exact counted output.
* `TupleNativeFactoredIdentity` and its `Exact` companion implement the two
  original factored sides. The native inputs use regular wire indices and
  the exact point and Bob reply row order. Both computed field words
  individually match the counted evaluator; their final bit-word equality
  is the verifier's field identity check.
* `TupleNativeVerifierCore` combines that identity with the original
  comparisons for all eight tags. `TupleNativeSuppliedVerifier` adds the
  native field search and the literal flat reply parsers. The resulting
  native decision is polynomial time on unary layout dimensions, a
  supplied serialized circuit and draw registers, and the actual reply
  packets. On the manuscript's typed draw it equals the existing
  counted acceptance decision on every pair of packets.

Pinned replay:

```sh
lake build Papers.LowTotalDegree.TupleNativeSuppliedVerifier
lake env lean Verification/TupleNativeFactoredIdentityAxioms.lean
```

This does not assert that the native machine generates the supplied circuit
or source questions from the random seed. The native source/circuit
generation and the packaging of the complete randomized experiment remain
separate from the arithmetic and reply checks verified here.
