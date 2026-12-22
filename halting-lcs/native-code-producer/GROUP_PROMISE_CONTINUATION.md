# Group-presentation promise corollary

`NativeGroupPromiseGap` strictly verifies the positive fixed rational tolerance from the weighted gap, exact finite marker and length ≤5, and polynomial erasure of weights while preserving list occurrences. `NativeGroupPromiseCode` strictly verifies renumbering by first occurrence, emitting an explicit natural names presentation (including unreferenced ordinals, which can be assigned identity), and bit-polynomial complexity. The positive membership certificate checker `NativeMarkedPermutationSearch` ports the archived same-name checker with the actual freeWord convention via `NativeMarkedPresentationSyntax`; the former proves the checker is primitive recursive, its existential is RE, and certificate existence is equivalent to finite quotient detection. `NativeGroupPromiseDisjointGeneric` adapts the old regular representation norm proof for the actual freeWord convention.

Final source modules: `NativeGroupPromiseMembership` checks syntactic renumbering, unitary assignment transport, and accept/reject; `NativeGroupPromiseComplete` uses the checked `NativeHaltingDecisionCore.re_halts_poly` to prove exact full promise completeness on binary naturals. `NativeBinaryRETransport` and `NativeGroupPromiseBits` transport the source to arbitrary finite binary strings using the independently verified pack map. `NativeGroupPromiseTables` transports the emitted presentation to the explicit multitape transition table source.

Strict command in native-code-producer: `NATIVE_LEAN_OVERLAY="$PWD/general-law" ./serial-strict.sh timeout 120s ./lean-joint.sh -o MODULE.olean MODULE.lean`. Preserve original archive; require strict replay and transitive standard axiom audit on each final endpoint before reporting.

Membership module v3 source passed a direct warning-as-error Lean check with no output object, including code normalization, exact recognition, and both promised predicates on the actual output. Log: NativeGroupPromiseMembership.direct.log. Serialized object replay and final composition follow.

## Closed group promise

Verified warning-as-error in pinned Lean 4.36.0:
- `NativeGroupPromiseComplete.direct.log` and fresh-object `NativeGroupPromiseComplete.overlay.log`: `HaltingLCS.NativeGroupPromiseCode.actual_group_problem`, `marked_group_re_complete_nat`.
- `NativeBinaryRETransport.v3.log`: `HaltingLCS.NativeBinaryRETransport.bit_image_re`.
- `NativeGroupPromiseBits.direct.log`: `HaltingLCS.NativeGroupPromiseCode.marked_group_re_complete_bits`.
- `NativeGroupPromiseTables.direct.log`: `HaltingLCS.NativeGroupPromiseCode.marked_group_for_explicit_tables`.

All four closed endpoints have precisely the three standard transitive axioms; the typed finite symmetric-group certificate checker is sound and complete with respect to the actual literal relators after first-occurrence renumbering. Actual output omits all weights, keeps relator lengths ≤5, and has one designated generator. The universal rational tolerance is fixed before the input. Polynomial reductions are shown from any RE language on raw binary strings, plus a separate polynomial transformation of explicit deterministic multitape tables and raw inputs. The latter uses the checked fixed interpreter, so the old growing Nat.Partrec.Code index caveat is removed for that explicit machine model. This does not rely on the old manuscript's group hardness theorem, only the prior certificate checker and regular permutation norm argument.

Include source modules in order: NativeGroupPromiseGap, NativeMarkedPresentationSyntax, NativeMarkedPermutationSearch, NativeGroupPromiseDisjointGeneric, NativeGroupPromiseCode, NativeGroupPromiseMembership, NativeGroupPromiseComplete, NativeBinaryRETransport, NativeGroupPromiseBits, NativeGroupPromiseTables. Existing checked external prerequisites are NativeHaltingDecisionCore, NativeTableSerializationPrimrec, and NativeExplicitTableHalting. NativeGroupPromiseDisjoint is an earlier optional actual-output-only lemma, superseded by the generic disjointness module.
