module

public import Papers.LowTotalDegree.BCSHalting.ALTActualStack
public import Papers.LowTotalDegree.BCSHalting.ALTIntertwiningCoarea
public import Papers.LowTotalDegree.BCSHalting.ALTOrthogonalNumerics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Correcting a genuine covering family to an orthogonal family of
subequivalent ranges, with the quantitative boundary and coverage losses. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTTheorem35

open Matrix Round ALTPartitionStretch ALTStackedFamily ALTStackedPartition ALTActualStack
open ALTIntertwiningCoarea ALTDilationFunctional ALTTheorem34 ALTOrthogonalPieces ALTRectEnergy
open ALTOrthogonalNumerics ALTTraceCoverage ALTNormalizedCoarea ALTMatrixCoarea
open EffectiveConjugationError ALTResolventIncrementEnergy
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

variable {h j l : Type} [Fintype h] [DecidableEq h] [Fintype j] [Fintype l]

local notation "H" => Matrix h h ℂ
local notation "comm" => ALTResolventAlgebra.commutator

theorem initial_energy (U : l → unitary H) (A : H) (hA : IsProj (Aᴴ * A)) :
    normalizedEnergy U (Aᴴ * A) ≤ 4 * normalizedEnergy U A := by
  have h : energy U (Aᴴ * A) ≤ 4 * energy U A := by
    unfold energy
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hAc := hA.one_sub.posSemidef
    have hm := (norm_add_le (comm (U i : H) Aᴴ * A) (Aᴴ * comm (U i : H) A)).trans
      (add_le_add (right_contraction A _ (ALTContractionLift.opposite_contraction A hAc))
        (left_contraction Aᴴ _ (by
          simpa only [Matrix.conjTranspose_conjTranspose] using
            ALTContractionLift.opposite_contraction A hAc)))
    rw [comm_conjTranspose_norm, ← two_mul] at hm
    have hs := pow_le_pow_left₀ (norm_nonneg _) hm 2
    change ‖comm (U i : H) (Aᴴ * A)‖ ^ 2 ≤ 4 * ‖comm (U i : H) A‖ ^ 2
    rw [ALTResolventAlgebra.commutator_mul]
    nlinarith only [hs]
  unfold normalizedEnergy
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (by unfold denom; positivity)

theorem correct_at_parameters [Nonempty h] [Nonempty l]
    (U : l → unitary H) (q : j → H) (hq : ∀ i, IsProj (q i))
    (hTrace : (∑ i, normalizedTrace (q i)) ≤ 3) (s : ℝ)
    (hEnergy : (∑ i, normalizedEnergy U (q i)) ≤ s)
    (a t : ℝ) (ha : 0 < a) (ha' : a ≤ 1 / 4) (ht : 1 ≤ t)
    (hQ : (∑ i, q i).PosSemidef) :
    ∃ X : j → H,
      (∀ i, IsProj ((X i)ᴴ * X i) ∧ IsProj (X i * (X i)ᴴ) ∧ X i * (X i)ᴴ ≤ q i) ∧
      (∀ i l, i ≠ l → ((X i)ᴴ * X i) * ((X l)ᴴ * X l) = 0) ∧
      (∑ i, normalizedEnergy U (X i)) ≤
        2 * s + 16 * Real.exp (4 * t) * √s / a + 64 / √t ∧
      (∑ i, normalizedEnergy U ((X i)ᴴ * X i)) ≤
        4 * (∑ i, normalizedEnergy U (X i)) ∧
      normalizedTrace (1 - ∑ i, (X i)ᴴ * X i) ≤ deficit hQ / Fintype.card h + 4 * a := by
  classical
  obtain ⟨S⟩ := exists_actual_stack U q hq hTrace
  let k := Σ i, Fin (S.rank i)
  let F : Matrix k h ℂ := (columnStack S.frames)ᴴ
  have hF : Fᴴ * F = ∑ i, q i := by
    unfold F
    rw [Matrix.conjTranspose_conjTranspose, columnStack_gram]
    exact Finset.sum_congr rfl fun i _ => (S.frame i).2
  have hFI : intertwining U S.units F ≤ s := S.row_error.trans hEnergy
  obtain ⟨b, _, _, hY, hCover, hCut⟩ := exists_rect_cut U S.units F S.dim_le a ha ha'
  let Y := rectCut F b
  let E (i : j) : Matrix k k ℂ := slot i
  have hE : Partition E := slot_partition
  have hSCom (l : l) (i : j) : (S.units l : Matrix k k ℂ) * E i = E i * S.units l :=
    S.reducing l i
  obtain ⟨Z, hZ₀, hZR, hZenergy⟩ :=
    orthogonalize t ht S.dim_le U S.units E hE hSCom Y hY
  have hZ : IsProj (Zᴴ * Z) := hZ₀.symm ▸ hY
  let J (i : j) : Matrix h k ℂ := S.frames i * selector i
  have hJ (i : j) : (J i)ᴴ * J i = E i := by
    unfold J E
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (S.frames i)ᴴ,
      (S.frame i).1, Matrix.one_mul, selector_star_mul]
  have hqJ (i : j) : q i * J i = J i := by
    unfold J
    rw [← (S.frame i).2, Matrix.mul_assoc, ← Matrix.mul_assoc (S.frames i)ᴴ,
      (S.frame i).1, Matrix.one_mul]
  obtain ⟨X, hX, hPr, hOrth, hSum⟩ := orthogonal_pieces Z hZ E hE hZR J hJ q hq hqJ
  have hXenergy := pieces_energy U S.units Z hZ E hE J hJ q S.column_error
  simp_rw [← hX] at hXenergy
  have hCut' : intertwining U S.units Y ≤ 4 * √s / a := by
    apply (le_div_iff₀ ha).mpr
    rw [mul_comm]
    exact hCut.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hFI) (by norm_num))
  have hZenergy' : intertwining U S.units Z ≤
      2 * Real.exp (4 * t) * (4 * √s / a) + 32 / √t :=
    hZenergy.trans (add_le_add (mul_le_mul_of_nonneg_left hCut' (by positivity)) le_rfl)
  refine ⟨X, hPr, hOrth, ?_, ?_, ?_⟩
  · refine hXenergy.trans ?_
    have hh := add_le_add (mul_le_mul_of_nonneg_left hEnergy (by norm_num : (0 : ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left hZenergy' (by norm_num : (0 : ℝ) ≤ 2))
    refine hh.trans_eq ?_
    ring
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => initial_energy U (X i) (hPr i).1
  · rw [hSum, hZ₀]
    have hDef {A B : H} (he : A = B) (hA : A.PosSemidef) (hB : B.PosSemidef) :
        deficit hA = deficit hB := by subst B; rfl
    rwa [hDef hF _ hQ] at hCover

theorem correct_small_cover [Nonempty h] [Nonempty l]
    (U : l → unitary H) (q : j → H) (hq : ∀ i, IsProj (q i))
    (hTrace : (∑ i, normalizedTrace (q i)) ≤ 3) (L : ℝ)
    (hL : 32 ≤ L) (hEnergy : (∑ i, normalizedEnergy U (q i)) ≤ Real.exp (-L))
    (hQ : (∑ i, q i).PosSemidef) :
    ∃ X : j → H,
      (∀ i, IsProj ((X i)ᴴ * X i) ∧ IsProj (X i * (X i)ᴴ) ∧ X i * (X i)ᴴ ≤ q i) ∧
      (∀ i l, i ≠ l → ((X i)ᴴ * X i) * ((X l)ᴴ * X l) = 0) ∧
      (∑ i, normalizedEnergy U (X i)) ≤ 300 / √L ∧
      (∑ i, normalizedEnergy U ((X i)ᴴ * X i)) ≤ 1200 / √L ∧
      normalizedTrace (1 - ∑ i, (X i)ᴴ * X i) ≤ deficit hQ / Fintype.card h + 8 / √L := by
  obtain ⟨ha, ha', ht, hA, hT⟩ := parameter_bounds L hL
  obtain ⟨X, hX, hOrth, hE, hP, hC⟩ :=
    correct_at_parameters U q hq hTrace _ hEnergy _ _ ha ha' ht hQ
  have hEt := hE.trans hA
  have hPt := hP.trans (mul_le_mul_of_nonneg_left hEt (by norm_num : (0 : ℝ) ≤ 4))
  have hNum : (4 : ℝ) * (300 / √L) = 1200 / √L := by rw [← mul_div_assoc]; norm_num
  exact ⟨X, hX, hOrth, hEt, hPt.trans_eq hNum, hC.trans (add_le_add le_rfl hT)⟩

theorem correct_positive_cover [Nonempty h] [Nonempty l]
    (U : l → unitary H) (q : j → H) (hq : ∀ i, IsProj (q i))
    (hTrace : (∑ i, normalizedTrace (q i)) ≤ 3)
    (s : ℝ) (hs : 0 < s) (hs' : s ≤ Real.exp (-32))
    (hEnergy : (∑ i, normalizedEnergy U (q i)) ≤ s)
    (hQ : (∑ i, q i).PosSemidef) :
    ∃ X : j → H,
      (∀ i, IsProj ((X i)ᴴ * X i) ∧ IsProj (X i * (X i)ᴴ) ∧ X i * (X i)ᴴ ≤ q i) ∧
      (∀ i l, i ≠ l → ((X i)ᴴ * X i) * ((X l)ᴴ * X l) = 0) ∧
      (∑ i, normalizedEnergy U (X i)) ≤ 300 / √(Real.log (1 / s)) ∧
      (∑ i, normalizedEnergy U ((X i)ᴴ * X i)) ≤ 1200 / √(Real.log (1 / s)) ∧
      normalizedTrace (1 - ∑ i, (X i)ᴴ * X i) ≤
        deficit hQ / Fintype.card h + 8 / √(Real.log (1 / s)) := by
  let L := -Real.log s
  have hL : 32 ≤ L := by
    have h := Real.log_le_log hs hs'
    rw [Real.log_exp] at h
    dsimp [L]
    linarith
  have he : Real.exp (-L) = s := by unfold L; rw [neg_neg, Real.exp_log hs]
  have hLog : L = Real.log (1 / s) := by rw [one_div, Real.log_inv]
  have hex := correct_small_cover U q hq hTrace L hL (he.symm ▸ hEnergy) hQ
  rwa [hLog] at hex


end Papers.LowTotalDegree.BCSHalting.ALTTheorem35
