# Flat binary packet parser

This module closes the wire-format adapter for the composed answer reduction
in the December 17 manuscript's Appendix `comp:answer`. It is separate from
the statement about a native multitape runtime.

* `parseBinaryFixed_eq_some_iff` and
  `parseBinaryCoefficientPacket_eq_some_iff` characterize a successful
  fixed-width and row-major coefficient parse by exact equality with the
  canonical encoding, rather than just proving a one-sided retraction.
* `parseBinaryBobPacket_encode` and `parseBinaryAlicePacket_actual`
  round-trip the actual generated questions. For the prediction branches
  that include an original question, the hypotheses are roundtrips for the
  original source codecs only. The field-valued address is an exact
  fixed-width suffix, independent of the source question's encoded length.
* `parseBinaryAliceReply_eq_some_iff` and
  `parseBinaryBobReply_eq_some_iff` handle both directions on replies.
  Missing fields, trailing bits, and the unused two-bit tag are malformed.
* `chargedBinaryAcceptOnPackets_encode` identifies the composed verifier's
  literal Boolean decision on canonical flat packets;
  `chargedBinaryAcceptOnPackets_malformed` proves outright rejection when
  either player's packet is not an encoding.

Pinned Lean target and audit:

```sh
lake build Papers.LowTotalDegree.TupleComposedBinaryWire
lake env lean Verification/BCSTupleFlatWireAxioms.lean
```

All 11 audited endpoints use at most `propext`, `Classical.choice`, and
`Quot.sound`. This checks semantics of the functional parser and its output
widths, but not a native-machine runtime bound for the complete reducing
verifier.

## Native certificate for addition and subtraction

`TupleNativeBinaryAddition` uses CslibFrontier's checked
`ZipTransducer.computableInTimeAndSpace` with a concrete one-state XOR
transducer. The same transducer handles every operand width. For two
`e`-bit operands its step bound is `9e+4` and its work-space bound is
`e+2`. The proofs `nativeResidueAddition_counted` and
`nativeResidueSubtraction_counted` identify the native output exactly
with the already-counted residue operations (charged `e` and `2e`).

This is a native certificate for those two primitives only. Native
multiplication/remainder, inversion, modulus search, and composition
into a native certificate for the complete answer verifier remain open.

```sh
lake build Papers.LowTotalDegree.TupleNativeBinaryAddition
lake env lean Verification/BCSTupleNativeXorAxioms.lean
```
