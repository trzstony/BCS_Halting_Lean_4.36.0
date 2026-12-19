# Exact ceiling-log promise for the padded answer reduction

This independent overlay does not edit the compatibility replay, the
main source tree, or the existing Valid path. From the BCS workspace
root, replay with the pinned C103 objects available:

    bash bcs-goal/drafts/c107-answer-log/replay.sh \
      TupleNativeMIPRELogResources TupleNativeMIPRELogCircuit \
      TupleNativeMIPRELogProtocol TupleNativeMIPRELogBudget

The replay assembles a private Papers module root from links to the
already-compiled workspace, plus the newly built local files. It uses
strict options and then prints the axioms of the new endpoints.

- LogValid changes only 2 * Nat.size n ≤ T to
  2 * Nat.clog 2 n ≤ T. logValid_of_valid retains compatibility.
- runBound_le_two_pow_relaxed and fixedLen_of_logValid establish the
  original runtime majorant and fixed tape sizing for the exact original
  tableau. The displayed n=8,T=6 example is accepted only by LogValid.
- Pad.describe_describes_logValid gives the original accepting
  predicate, bounded by the same T, for the actual unchanged
  Pad.describe circuit and original answer tapes.
- nativeMIPREPaddedProtocol_instantiates_logValid supplies both source
  circuit witnesses and the strict native polynomial-time protocol,
  taking the original question codecs and the literal promise. It is
  about the same source and reply types as the C103 soundness,
  perfect completeness and Schmidt-rank declarations.
- nativeMIPREPaddedPacket_size_manuscript bounds the original source
  input packet (including its unary cap) by a polynomial in the
  manuscript's external B. OPTIMIZATION-NOTE.md records the mathematical
  reason the proof repair needs no longer timeout.

This overlay does not separately package a uniform all-resources
corollary for every malformed raw reply string: the native verifier
runs in time polynomial in actual encoded input length; the manuscript's
legal reply size is bounded separately by the existing wire estimates.
