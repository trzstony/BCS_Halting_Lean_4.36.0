# Third-party provenance

This archive preserves the source headers and third-party license files of
the pinned prior formal library. The following are relevant to the
Halting–LCS dependency chain:

- The `UpstreamGame` and `RepetitionProof` source headers identify the
  OpenAI `ten-proofs` Apache-2.0 distribution (upstream commit `94bc0feb`),
  with the game interface adapted via the Vidick `MIPRE-formalization`
  checkout at `5926bdff5db621f44682a101007ef2fe3ae8d970`.
- `WangSyntax.lean` identifies the Apache-2.0 `lean-wang` tile syntax and
  encoding, at `64268a3aaaef3eac65559352ef94f62ab9c00482`. It does not
  import that project's plane-tilability theorem as this manuscript's
  marked-periodic reduction. The text of Apache 2.0 is included at
  `prior/formal/ThirdParty/TenProofs/LICENSE`.
- Mathlib, CSLib, CSLib Frontier and the other dependencies remain
  external, at the versions in `prior/formal/lake-manifest.json`. The
  optional Fourier ticket positional readback imports the already pinned
  CSLib Frontier FlatMapPositions module; it does not vendor a new package.

The manuscript and original portions are not assigned a new license by
this notice. See `RELATED_LEAN_REUSE.md` for the reuse and compatibility
review.
