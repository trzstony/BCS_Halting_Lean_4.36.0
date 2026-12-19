module

public import Papers.LowTotalDegree.BCSHalting.CVYBaseRelatorLaw
public import Papers.LowTotalDegree.BCSHalting.CVYBaseEnlargement
import Mathlib.Tactic

/-! Concrete uniform generator stability for the exact four-experiment
bounded-length CVY presentation. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYBase

open Matrix Finset CVY CVYFullWordWalk
open scoped BigOperators Matrix.Norms.Frobenius

variable {k : ℕ}
variable {D : Type} [Fintype D] [DecidableEq D]
local notation "Mat" => Matrix D D ℂ

theorem splitLaw_individual_height (hk : 0 < k) (J : ℕ) (U : Binary k → unitary Mat)
    (h : ℕ) (hh : 2 ≤ h) (hJ : h ≤ min J k) :
    splitDefectMean U h ≤
      (J : ℝ) * bitRealExpect (splitWordLaw hk J) (wordDefect U) := by
  classical
  let j : splitHeight k J := ⟨h, mem_Icc.mpr ⟨hh, hJ⟩⟩
  have hne : (Icc 2 (min J k)).Nonempty := ⟨h, j.property⟩
  have hcard : Fintype.card (splitHeight k J) ≤ J := by
    rw [Fintype.card_coe, Nat.card_Icc]
    omega
  unfold splitWordLaw
  rw [dite_eq_left hne, bitRealExpect_bind]
  rw [@bitRealExpect_uniform (splitHeight k J) _ ⟨j⟩]
  have hmean (i : splitHeight k J) : 0 ≤ splitDefectMean U i.val :=
    expect_nonneg fun _ _ => hsSq_nonneg _
  have hsplit (i : splitHeight k J) : Nonempty (splitIndex k i.val) := by
    obtain ⟨v⟩ := weightSlice_nonempty ((mem_Icc.mp i.property).2.trans (min_le_right ..))
    have hs : (support v.val).Nonempty := card_pos.mp (by
      change 0 < weight v.val
      rw [v.property]
      have := (mem_Icc.mp i.property).1
      omega)
    exact ⟨⟨v, ⟨hs.choose, hs.choose_spec⟩⟩⟩
  simp_rw [bitRealExpect_map, bitRealExpect_uniform, Function.comp_apply, wordDefect,
    shortList_shortWord]
  change splitDefectMean U h ≤ (J : ℝ) *
    (𝔼 i : splitHeight k J, splitDefectMean U i.val)
  have hsum := single_le_sum (fun i _ => hmean i) (mem_univ j)
  rw [← Fintype.card_mul_expect] at hsum
  exact hsum.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
    (expect_nonneg fun i _ => hmean i))

section ExactBase
variable (k : ℕ) [Fintype (BitField 3200 k)] [DecidableEq (BitField 3200 k)]

local notation "F₀" => BitField 3200 k
local notation "M₀" => bitOuterDim k
local notation "S₀" => bitInnerDim k

def concreteBaseConstant : ℝ :=
  uniformExtensionConstant concreteBaseScale (4 * concreteBasisConstant) 862 concreteBaseHeight

/-- The bounded-length CVY base-law stability conclusion, with uniform
generator sampling, true physical normalized HS squared defect, and an
exact representation in the original finite dimension. -/
theorem concreteBaseStability [Nonempty D] (hk : 0 < k)
    (U : Binary k → unitary Mat) (h0 : U 0 = 1) :
    ∃ π : Multiplicative (Binary k) →* unitary Mat,
      (𝔼 v ∈ baseGenerators (concreteInitialVectors k) concreteBaseHeight,
        hsSq ((U v : Mat) - (π (label k v) : Mat))) ≤
          concreteBaseConstant *
            bitRealExpect (concreteBaseLaw k hk concreteBaseHeight) (wordDefect U) := by
  let J := concreteBaseHeight
  let initial := concreteInitialVectors k
  let p := parityWordLaw k hk
  let allRelators := concreteRawRelatorSet k hk J
  let ε := bitRealExpect (concreteBaseLaw k hk J) (wordDefect U)
  have hε : 0 ≤ ε := wordDefect_mean_nonneg _ _
  have hC : 0 ≤ 4 * concreteBasisConstant := by
    unfold concreteBasisConstant cvyProbeConstant RevisedTensor.revisedConstant
      RevisedTensor.tableConstant
    positivity
  obtain ⟨π, hb⟩ := concreteBase_standard_bound k hk J U h0
  have hB : basisErrorMean U π ≤ (4 * concreteBasisConstant) * ε := by
    simpa only [basisErrorMean, generatorError, generatorDistance, hsLength_sq] using hb
  have hprefix (v : Binary k) (hv : v ∈ initial) (i : Fin k) (hi : i ∈ support v) :
      hsSq ((eval U (prefixWord v i)).val - 1) ≤ 4 * (prefixRelators initial).card * ε := by
    have h₁ := prefixLaw_individual hk U initial v hv i hi
    have h₂ := fourLaw_controls_prefix hk J initial p allRelators U
    have hm := mul_le_mul_of_nonneg_left h₂
      (Nat.cast_nonneg (α := ℝ) (prefixRelators initial).card)
    exact h₁.trans (hm.trans_eq (by
      change ((prefixRelators initial).card : ℝ) * (4 * ε) = _
      ring))
  have hsplit (h : ℕ) (hh : 2 ≤ h) (hJ : h ≤ min J k) :
      splitDefectMean U h ≤ 4 * J * ε := by
    have h₁ := splitLaw_individual_height hk J U h hh hJ
    have h₂ := fourLaw_controls_split hk J initial p allRelators U
    exact h₁.trans ((mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) J)).trans_eq (by
      change (J : ℝ) * (4 * ε) = _
      ring))
  refine ⟨π, ?_⟩
  have hu := generatorError_uniform_extension U h0 π initial hk 862 J (by decide)
    concreteBaseScale (4 * concreteBasisConstant) ε (by unfold concreteBaseScale; positivity)
    hC hε (concreteInitialLabels_poly_real k hk) hB hprefix hsplit
  change (𝔼 v ∈ baseGenerators initial J,
    hsSq ((U v : Mat) - (π (label k v) : Mat))) ≤
      uniformExtensionConstant concreteBaseScale (4 * concreteBasisConstant) 862 J * ε
  simpa only [generatorError, generatorDistance, hsLength_sq] using hu

end ExactBase

end Papers.LowTotalDegree.BCSHalting.CVYBase
