module

public import Papers.LowTotalDegree.BCSHalting.UniversalComputableVerifierEndpoint
public import Papers.LowTotalDegree.BCSHalting.TaggedRawVerifierWeights

/-! Rebracket the exact computable wire output for the integer-weight,
disjoint-tagged representation used by the RE bridge. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.UniversalTaggedWireInput

open Turing Primrec Encodable
open RationalComparisonRows VerifierWireFormat PrimitiveGaussianCodes NumericWireCode
open TaggedRawVerifierWeights
open PrecisionComputableVerifierEndpoint UniversalComputableVerifierEndpoint
open UniversalTM0Pipeline (Program)
open UniversalTM0TapeComputability (programTape)
open UniversalFiniteTM0 (machine)

def rebracket (r : RowCode) : EncodedRow :=
  ((r.1, r.2.1, r.2.2.1, r.2.2.2.1), r.2.2.2.2)

theorem rebracket_rec : Primrec rebracket := by
  have h₀ : Primrec (fun r : RowCode => r.1) := fst
  have h₁ : Primrec (fun r : RowCode => r.2.1) := fst.comp snd
  have h₂ : Primrec (fun r : RowCode => r.2.2.1) := fst.comp (snd.comp snd)
  have hb : Primrec (fun r : RowCode => r.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  have hm : Primrec (fun r : RowCode => r.2.2.2.2) := snd.comp (snd.comp (snd.comp snd))
  exact (h₀.pair (h₁.pair (h₂.pair hb))).pair hm

theorem decode_rebracket (r : RowCode) :
    TaggedRawVerifierWeights.decode (rebracket r) = realize r :=
  rfl

theorem rebracketList_rec : Primrec (List.map rebracket) :=
  list_map .id (rebracket_rec.comp snd).to₂

theorem rebracketList_decode (L : List RowCode) :
    (L.map rebracket).map TaggedRawVerifierWeights.decode = L.map realize := by
  rw [List.map_map]
  rfl

theorem rebracketList_nonneg {L : List RowCode} (h : ∀ r ∈ L, 0 < (realize r).mass) :
    ∀ w ∈ L.map rebracket, w.2.2.1 ≤ w.2.1 := by
  intro w hw
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hw
  have hb : positive r = true := by rw [positive_exact, decide_eq_true (h r hr)]
  exact (of_decide_eq_true hb : _ < _).le

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod 2) F] [CharP F 2] {q : ℕ}

theorem computable_tagged_input (e : F ≃ Fin q) (T : TraceTable F) (n k : ℕ) (hk : 0 < k)
    (C : ℚ) (hC : 0 < C) (H : UniversalOutputSpec e T n k hk C hC) :
    ∃ emit : Program → List EncodedRow, Computable emit ∧ ∀ p : Program,
      (emit p).map TaggedRawVerifierWeights.decode =
        endpointRows e T n k hk machine C hC (programTape p) ∧
      (∀ w ∈ emit p, w.2.2.1 ≤ w.2.1) ∧
      ((TM0.eval machine (programTape p)).Dom ↔ (p.eval 0).Dom) := by
  obtain ⟨_, emit, hComp, hOut⟩ := H
  refine ⟨fun p => (emit p).map rebracket, rebracketList_rec.to_comp.comp hComp, fun p => ?_⟩
  obtain ⟨hEq, hDom⟩ := hOut p
  refine ⟨(rebracketList_decode (emit p)).trans hEq, rebracketList_nonneg ?_, hDom⟩
  intro r hr
  have hm : realize r ∈ endpointRows e T n k hk machine C hC (programTape p) := by
    rw [← hEq]
    exact List.mem_map_of_mem hr
  exact of_decide_eq_true (List.mem_filter.mp hm).2

end Papers.LowTotalDegree.BCSHalting.UniversalTaggedWireInput
