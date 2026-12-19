# Native draw tape and supplied raw source lowering

* `TupleNativeDrawSeed` parses the original tag, source seed, raw direction,
  and checked point in that order. The complete public tape length is
  enforced before slicing; both field registers use the exact row-major
  coefficient representation. The three-bit tag uses the original
  little-endian interpretation.
* `TupleNativeDrawUniform` identifies the full fixed-size Boolean tape with
  the original disjoint seed-register type by an explicit equivalence.
  Each physical tape decodes exactly as the original draw, and the
  average of every test function is unchanged. This verifies the joint
  law, including independence, without a field-table sampler.
* `TupleNativeRawCircuit` lowers a supplied topologically ordered raw
  clause list into the exact native verifier circuit descriptor. It
  preserves primary-wire order, output wire, and local gates; it guards
  invalid references by false gates and pads to the given number of slots.
* `TupleNativeSeededVerifier` composes this sampler and lowerer with
  the complete supplied-register verifier. The source hypothesis is
  an explicit deterministic native circuit program, not an existential
  choice from an output-size estimate. The strengthened valid-source
  interface retains the seed domain, topological validity, and the
  public padded gate bound. The native accepting decision equals the
  original flat-packet decision on every typed draw and reply pair.

Pinned replay:

```sh
lake build Papers.LowTotalDegree.TupleNativeSeededVerifier
lake env lean Verification/TupleNativeSourceAndDrawAxioms.lean
```

A native lowerer is not a constructor of the raw source circuit from the
source seed. The manuscript assumes a deterministic polynomial-time
constructor. The local existing MIPRE decoupled describer represents one
candidate realization in its own explicit program runtime model; a bridge
of that program and its encodings to this native multitape runtime is not
established by these modules.
