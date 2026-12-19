# Native flat-wire front end and line-row evaluation

This milestone composes the native binary-field primitives with the original
flat question and reply formats in the December 17 answer reduction.

* `TupleNativeWireRows` checks exact widths and partitions the literal bit list
  into row-major coefficient words. The full optional result agrees with the
  typed flat parser on all packets, including malformed lengths and zero widths.
* `TupleNativeWireReplies` preserves Alice's original two-bit tags and payload
  widths and Bob's full reply layout. Both parsers commute with the original
  exact wire parser on every packet.
* `TupleNativeSourceTape` reads the original numeric source answer-tape bit,
  including the 00/01/10 zero, one, and blank codes. Access via the tuple
  verifier's little-endian address agrees literally. A requested finite prefix
  is polynomial in its unary length; no full exponential address domain
  is materialized.
* `TupleNativeWireQuestions` certifies the literal Bob seed/point packet and
  preserves the exact variable-length source prefix before Alice's
  fixed-width prediction address. The source service's own question codec
  still interprets that prefix.
* `TupleNativeWireHorner` evaluates the original coefficient list in low-first
  order by the verified native field primitives. `TupleNativeWireLineRow`
  connects the actual parsed line reply's answer-index row directly to
  the original counted Horner output at a specified field point.
* `TupleNativeWireFrontEnd` computes the exact modulus from the unary public
  layout and rejects malformed replies before handing off to a supplied
  verifier core. Its compatibility theorem identifies the resulting flat
  decision on all packets under the separately stated core correspondence.

Pinned replay:

```sh
lake build Papers.LowTotalDegree.TupleNativeWireFrontEnd \
  Papers.LowTotalDegree.TupleNativeWireQuestions \
  Papers.LowTotalDegree.TupleNativeWireLineRow
lake env lean Verification/TupleNativeWireAxioms.lean
```

The native verifier core remains open: the actual seed-driven circuit-source
adapter, identity check, and complete tag-dependent comparison need native
composition. In particular, the line-row certificate takes an evaluation
point and does not claim it has computed the hidden first-pivot scalar.
