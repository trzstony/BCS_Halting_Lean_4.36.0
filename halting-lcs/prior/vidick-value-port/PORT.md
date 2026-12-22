# Pinned Vidick value approximation port

Upstream: https://github.com/vidick/MIPRE-formalization at
5926bdff5db621f44682a101007ef2fe3ae8d970. The MIPRE subtree here
includes the 18-source import closure of MIPRE.Foundations.ValueApprox.RE.
Apache 2.0 attribution is in LICENSE and the source headers. One
compatibility change for Lean / Mathlib 4.36.0 qualifies
Matrix.mul_apply and Matrix.transpose_apply in
MIPRE/Foundations/Games.lean; the statement and proof dependencies
are unchanged. Upstream deprecation warnings are not promoted to errors.

From the pinned paper Lean project, use:
  lake build Mathlib.Analysis.CStarAlgebra.CStarMatrix
  lake env python3 ../vidick-value-port/build-port.py

To check the mixed/pure strategy bridge in the same environment, use:
  lake env bash -c 'p="$PWD/../vidick-value-port"; export LEAN_PATH="$p:$LEAN_PATH"; cd "$p"; lean -DautoImplicit=false -o VidickGameValueBridge.olean VidickGameValueBridge.lean'

The import-closure log is vidick-value-port-third.log. The strategy
bridge is unrelated to recovery on the original spaces; it only
identifies unrestricted suprema for the semidecision route.

## Raw wire adapter

VidickTaggedData.lean constructs GameData from numeric rows, using
even tags for the encoded equation keys and odd tags for the
encoded variable names. It enumerates the three outcomes of the
single uniform slot choice per row, clears rational denominators, and
rejects illegal padded answers. The checked normalization, pair-probability and
supported-slot predicate calculations are exact. The synchronous
equal-question clause cannot fire for any accepted entry or
positive-weight question pair on the diagonal. The 19/20
semidecider is checked given a computable description with the
same value as the input verifier.

### Distribution fidelity

For a valid wire table the encoded probability of any tagged
(row, variable) pair agrees exactly with the sum, over its occurrences
in the original ordered table, of the corresponding rational row mass
divided by three. The tabulator records all three slot contributions of
each positive row, with integer weight equal to its row mass times the
common denominator, and the total integer weight is three times that
denominator. Omitted zero-mass rows cannot contribute. These facts are
`questionWeight_exact`, `normalized_total`, and
`encoded_pair_probability` in VidickTaggedData.

Even equation keys and odd variable keys make diagonal question
probability zero. On a positive pair, `encoded_slot_predicate` tests
exactly the original parity and the consistency of the designated bit;
the padded Bob answers contribute zero acceptance. The exact transport
does not assume that the question sets are exhausted by the positive
pairs: missing and unused labels contribute zero mass.
`VidickSerializedValue.value_eq` ties this table directly to the
unchanged three-variable verifier, rather than to a comparison game
with a correlated or otherwise modified question law.

The checked adapter comprises:


* VidickTaggedComputability proves primitive recursion of the exact
  integer tabulator and computability of its composition with ordered
  numeric wire emission.
* LiveVerifierQuestionValue (in the formal project) and
  VidickSerializedValue prove exact unrestricted value on the
  two original question roles, with arbitrary extension or restriction
  on unsampled labels and rejection of extra Bob answer codes.
* VidickUniversalEndpoint wires the primitive tabulator, exact value,
  universal finite TM0 emitter, and strict rational semidecider.
* VidickWirePromise canonically interprets every valid positively
  weighted rational three-variable wire table, in its original order.
  Its RE separator accepts attained perfection and avoids the no case.
* VidickPerfectTransport proves attainment compatibility with the exact
  value adapter. VidickWirePromiseCompleteness reduces every RE predicate
  to the exact attained-perfect versus 914/1000 numerical wire promise.

### Unconditional wire promise theorem

VidickWirePromiseTheorem.lean supplies the ambient reconstruction for
the literal fixed finite universal machine by applying
PrecisionCoordinateReconstruction.ambient_of_coordinate_reconstruction
to ALTFiniteReconstruction.coordinate_reconstruction. Its
wire_promise_re_complete proves an RE separator on all valid tables and
a total computable many-one reduction from every REPred to the same
wire promise: attained perfect completeness and unrestricted entangled
value at most 914/1000 in the no case.

The other public statements are halt_wire_reduction for the universal
program and universal_game_gap_semidecider for the matching executable
integer GameData and exact threshold 19/20. None of these statements
takes ambient reconstruction, a base gap, or a precision cutoff as
an assumption.

To replay the adapter after building the formal project, check these
source files in order with the LEAN_PATH and working directory above:

  VidickGameValueBridge.lean
  VidickTaggedData.lean
  VidickTaggedComputability.lean
  VidickSerializedValue.lean
  VidickUniversalEndpoint.lean
  VidickWirePromise.lean
  VidickPerfectTransport.lean
  VidickWirePromiseCompleteness.lean
  VidickWirePromiseTheorem.lean

Audit sources: ValueBridgeAxioms.lean, C84Axioms.lean,
UniversalEndpointAxioms.lean, WirePromiseCompletenessAxioms.lean,
and WirePromiseTheoremAxioms.lean. The last audit reports only the three
standard Lean axioms for all six declarations, including the complete
ambient reconstruction and the final promise theorem.

To check the whole port without using any port-side object files, copy
only its Lean sources, license, and build script to a temporary
directory. From the pinned formal project (with the native Theorem 2
dependencies built), run:

```sh
src="$PWD/../vidick-value-port"
dst="$(mktemp -d)"
(cd "$src" && find . -type f \( -name '*.lean' -o -name 'build-port.py' \
  -o -name 'LICENSE' \) -print0 | tar --null -T - -cf -) | tar -C "$dst" -xf -
lake env bash -c '
  set -e
  p="$1"; export LEAN_PATH="$p:$LEAN_PATH"; cd "$p"
  test -z "$(find . -name "*.olean" -print -quit)"
  python3 build-port.py
  for m in VidickGameValueBridge VidickTaggedData VidickTaggedComputability \
    VidickSerializedValue VidickUniversalEndpoint VidickWirePromise \
    VidickPerfectTransport VidickWirePromiseCompleteness VidickWirePromiseTheorem; do
    lean -DautoImplicit=false -o "$m.olean" "$m.lean"
  done
  for a in ValueBridgeAxioms C84Axioms UniversalEndpointAxioms \
    WirePromiseCompletenessAxioms WirePromiseTheoremAxioms; do
    lean -DautoImplicit=false "$a.lean"
  done
' _ "$dst"
```
