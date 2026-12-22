import NativeWeightedConversionFidelity
import NativeWeightedConversionQuotient
import OperatorTransport
import HaltingLCSLocalSoundness

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 4000
namespace HaltingLCS.NativeWeightedConversion

open Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition
open NativeLocalTemplates NativeRowSyntax NativeRowEmitter
open LocalWeighted ConcreteBaseLayout NativePackedActive
open BaseGame

noncomputable section

def conversionGap (L : ℕ) (δ : ℝ) : ℝ :=
  localGap (uniformBound (max L 1)) δ / 2

theorem conversionGap_pos (L : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    0 < conversionGap L δ :=
  div_pos (localGap_pos _ (uniformBound_positive (max L 1)) _ hδ) (by norm_num)

theorem meanSeparation_of_defect {z : Input} {δ : ℝ} (hd : MeanDefect z δ) :
    LocalWeighted.MeanSeparation (rel z) (marker z) (weight z) δ := by
  intro m N hN U hsep
  let _ : Nonempty N := by obtain ⟨i,hi⟩ := hN; exact ⟨⟨i,hi⟩⟩
  exact hd (D := N) U hsep


theorem source_gap {L : ℕ} {z : Input} {δ : ℝ} (hz : Valid L z) (hδ : 0 < δ)
    (hd : MeanDefect z δ) :
    entangledValue (uniformGame (rel z) (marker z) (weight z) (source_pos hz)) ≤
      1 - conversionGap L δ := by
  have hr (i : Fin z.1.length) : (rel z i).length ≤ max L 1 := by
    rw [rel_length]
    exact (hz.2.1 _ (List.get_mem _ _)).1.trans (le_max_left L 1)
  have hw : (marker z).length ≤ max L 1 := by
    rw [marker_length]
    obtain ⟨a,ha⟩ := hz.1
    simpa only [ha,List.length_cons,List.length_nil,Nat.zero_add] using (le_max_right L 1)
  exact (local_uniform_soundness (rel z) (marker z) (weight z) (source_pos hz)
    hz.2.2 δ hδ (meanSeparation_of_defect hd) (max L 1) hr hw).2.2

theorem weighted_conversion (L : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ComputableInPolyTime (run L) (encSourceInput encNat) (encList rowEncoding) ∧
    ∃ g : ℝ, 0 < g ∧ ∀ z : Input, Valid L z →
      let out := baseArray (run L z)
      ∃ (B : ℕ) (fit : Fits out B) (sorted : Sorted out)
        (N : Nonempty (Fin out.size)), let _ := N
      let D := ConcreteBaseLayout.layout out B fit sorted
      (∀ i, (D.support i).card = 3) ∧
      (DetectingQuotient z → ∃ d, 0 < d ∧ Nonempty (OperatorSolution D d)) ∧
      (MeanDefect z δ → entangledValue (BaseGame.game D) ≤ 1 - g) := by
  refine ⟨run_polytime L, conversionGap L δ,conversionGap_pos L hδ,?_⟩
  intro z hz
  let F := fidelity hz
  let hs := uniformRowNonempty (rel z) (marker z) (weight z) (source_pos hz)
  let N := Nonempty.intro (F.rowEquiv.symm (Classical.choice hs))
  let _ := N
  refine ⟨bound L z,F.fit,F.sorted,N, layout_width _ _ _ _,?_,?_⟩
  · intro hq
    obtain ⟨Q,hQ,hFin,u,hr,hw⟩ := finiteWitness_of_quotient hq
    let _ : Group Q := hQ
    let _ : Finite Q := hFin
    obtain ⟨d,hd,⟨O⟩⟩ := quotient_uniform_operator_solution
      (rel z) (marker z) (weight z) u hr hw
    exact ⟨d,hd,⟨HaltingLCS.Positive.renameOperator _ _ F.rowEquiv F.nameEmbedding
      F.support_eq F.rhs_eq O⟩⟩
  · intro hd
    let _ := hs
    exact F.value_le.trans (source_gap hz hδ hd)

end
end HaltingLCS.NativeWeightedConversion

#print axioms HaltingLCS.NativeWeightedConversion.weighted_conversion
