import HaltingLCSLocalRestriction
import HaltingLCSLocalUniform
import HaltingLCSWeightedStrategyCrop

/-! Proposition 9.1's quantitative conversion on the actual local
compiler output, assuming the manuscript's mean separation premise. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace HaltingLCS.LocalWeighted

open Finset Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition
open BaseRestrictionGap LocalCertificates SlofstraSixRows WeightedSchmidt
open HaltingGroupWitness (Word)

noncomputable section

variable {I R : Type} [DecidableEq I] [DecidableEq R] [Fintype I] [Fintype R]
variable (rels : R → Word I) (W : Word I)

def canonicalLocalSlots : LocalSlots rels W := by
  intro s x
  have hc := support_card rels W ⟨s, x⟩
  change (((localLayout rels W s).support x).map (localEmbedding rels W s)).card = 3 at hc
  rw [Finset.card_map] at hc
  exact Fintype.equivOfCardEq (by simp [hc])

def gluedTripleSlots (S : LocalSlots rels W) : TripleSlots (layout rels W) := fun x =>
  Equiv.ofBijective (fun j => ⟨globalSlot rels W S x j, globalSlot_mem rels W S x j⟩) ⟨
    fun i j h => (globalSlot_injective rels W S x) (congrArg Subtype.val h),
    fun y => by
      have hy : y.val ∈ ((localLayout rels W x.1).support x.2).map (localEmbedding rels W x.1) :=
        y.property
      obtain ⟨i, hi, h⟩ := Finset.mem_map.mp hy
      obtain ⟨j, hj⟩ := (S x.1 x.2).surjective ⟨i, hi⟩
      exact ⟨j, Subtype.ext ((congrArg (localEmbedding rels W x.1) (congrArg Subtype.val hj)).trans h)⟩
    ⟩

def localConstant (K : ℕ) : ℝ := 100 * (768 + 12 * Real.sqrt 2) * (K : ℝ) ^ 3

def localGap (K : ℕ) (δ : ℝ) : ℝ := (min (δ / 2) (1 / 16) / localConstant K) ^ 2

theorem localConstant_ge_one (K : ℕ) (hK : 1 ≤ K) : 1 ≤ localConstant K := by
  have hreal : (1 : ℝ) ≤ K := by exact_mod_cast hK
  unfold localConstant
  calc
    1 ≤ 100 * (768 + 12 * Real.sqrt 2) := by nlinarith only [Real.sqrt_nonneg 2]
    _ ≤ _ := le_mul_of_one_le_right (by positivity)
      (by simpa using pow_le_pow_left₀ zero_le_one hreal 3)

theorem localGap_pos (K : ℕ) (hK : 1 ≤ K) (δ : ℝ) (hδ : 0 < δ) : 0 < localGap K δ := by
  have hc : 0 < localConstant K := zero_lt_one.trans_le (localConstant_ge_one K hK)
  unfold localGap
  positivity

theorem localGap_le_one (K : ℕ) (hK : 1 ≤ K) (δ : ℝ) (hδ : 0 < δ) : localGap K δ ≤ 1 := by
  have hc := localConstant_ge_one K hK
  have hc' := zero_lt_one.trans_le hc
  have h : min (δ / 2) (1 / 16) / localConstant K ≤ 1 := by
    rw [div_le_iff₀ hc', one_mul]
    exact (min_le_right _ _).trans ((by norm_num : (1 / 16 : ℝ) ≤ 1).trans hc)
  unfold localGap
  simpa using pow_le_pow_left₀ (by positivity) h 2

variable (ν : R → ℚ) (hν : ∀ r, 0 < ν r) (hν₁ : ∑ r, ν r = 1)

def MeanSeparation (δ : ℝ) : Prop :=
  ∀ (m : ℕ) (N : Finset (Fin m)) (_ : N.Nonempty) (F : I → U N),
    1 / 2 ≤ hsDistance (HaltingGroupWitness.value F W) 1 →
      δ ≤ ∑ r, (ν r : ℝ) * hsDistance (HaltingGroupWitness.value F (rels r)) 1 ^ 2

theorem local_weighted_soundness (δ : ℝ) (hδ : 0 < δ)
    (hSep : MeanSeparation rels W ν δ)
    (S : LocalSlots rels W) (K : ℕ) (hK : 1 ≤ K)
    (hLocal : ∀ s, (systemRows rels W s).card ≤ K ∧
      ∃ C : List (BaseNormalClosureCertificate.Letter (F (localVar rels W s))
        (Relator (localVar rels W s) (localRow rels W s))),
        BaseNormalClosureCertificate.eval (relator (localLayout rels W s) (S s)) C =
          systemTarget rels W s ∧ C.length ≤ K) :
    entangledValue (game rels W ν hν hν₁) ≤ 1 - localGap K δ := by
  let p (r : GlobalRow rels W) : ℝ := rowWeightRat rels W ν r
  have hp (r : GlobalRow rels W) : 0 ≤ p r := by
    dsimp only [p]
    exact_mod_cast (rowWeightRat_pos rels W ν hν r).le
  have hpn : ∑ r, p r = 1 := by
    dsimp only [p]
    exact_mod_cast rowWeightRat_normalized rels W ν hν₁
  unfold entangledValue
  by_cases hne : (Set.range (Strategy.winProbability (G := game rels W ν hν hν₁))).Nonempty
  · refine csSup_le hne ?_
    rintro _ ⟨T, rfl⟩
    obtain ⟨m, N, Z, hN, hZ, _, hRow⟩ :=
      weighted_strategy_crop (layout rels W) (gluedTripleSlots rels W S) p hp hpn T
    letI : Nonempty N := by obtain ⟨i, hi⟩ := hN; exact ⟨⟨i, hi⟩⟩
    have hgap := rounded_rejection_gap rels W Z ν hν S hZ K hK (fun s => (hLocal s).1)
      (fun s => (hLocal s).2) δ (1 - T.winProbability) hδ
      (hSep m N hN (originalU rels W Z)) hRow
    change localGap K δ < 1 - T.winProbability at hgap
    linarith only [hgap]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact sub_nonneg.mpr (localGap_le_one K hK δ hδ)

theorem local_uniform_soundness (δ : ℝ) (hδ : 0 < δ)
    (hSep : MeanSeparation rels W ν δ) (L₀ : ℕ)
    (hRel : ∀ k, (rels k).length ≤ L₀) (hW : W.length ≤ L₀) :
    0 < localGap (uniformBound L₀) δ ∧
      entangledValue (game rels W ν hν hν₁) ≤ 1 - localGap (uniformBound L₀) δ ∧
      entangledValue (uniformGame rels W ν hν) ≤ 1 - localGap (uniformBound L₀) δ / 2 := by
  let S := canonicalLocalSlots rels W
  have hK := uniformBound_positive L₀
  have hLocal := local_cert_at_uniformBound rels W S L₀ hRel hW
  have hg := local_weighted_soundness rels W ν hν hν₁ δ hδ hSep S (uniformBound L₀) hK hLocal
  exact ⟨localGap_pos _ hK δ hδ, hg, uniform_value_gap rels W ν hν hν₁ hg⟩

end
end HaltingLCS.LocalWeighted
