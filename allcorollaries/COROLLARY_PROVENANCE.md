# Corollary release provenance

The December 21 manuscript and the original two-endpoint source release
are retained unchanged. The new integration modules are explicitly listed
in COROLLARY_SOURCE_CLOSURE.json. Visibility adjustments in runtime files
are included as source changes and trigger replay of their dependents.

The recursively enumerable value route imports the narrow Vidick
[MIP*=RE formalization](https://github.com/vidick/MIPRE-formalization)
value-approximation closure pinned at
5926bdff5db621f44682a101007ef2fe3ae8d970, rather than its final MIP*=RE
theorem. The license from that release is preserved at
prior/vidick-value-port/LICENSE (Apache-2.0). Its PORT.md documents the
original port. This release resolves MIPRE.Foundations.Games to
native-code-producer/decision-port-source/MIPRE/Foundations/Games.lean,
which removes unused downstream synchronous-to-commuting declarations
(the CStarMatrix dependency) while retaining the finite value definitions
and proofs used here. The exact selected sources and their hashes are in
the closure manifest. Upstream lint and deprecation warnings are not
promoted to errors for the port; all checked final endpoint axiom sets
are audited without exception.

The non-hyperlinearity bridge adapts the pinned BCS Halting regular
representation and unitary-ultraproduct proof to the literal compiler's
occurrence-indexed questions, rather than substituting an older compiler
or collapsing equal rows. Grid, group and encoding proof reuse is
documented in VERIFY.md and the focused replay logs. See
THIRD_PARTY_NOTICE.md for the original upstream sources and license
notices. No new license is assigned to original manuscripts or proofs.
