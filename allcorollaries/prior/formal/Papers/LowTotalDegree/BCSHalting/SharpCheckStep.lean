module

public import Papers.LowTotalDegree.BCSHalting.OffDiagonalCheck
public import Papers.LowTotalDegree.BCSHalting.CheckScalarStep
public import Papers.LowTotalDegree.RevisedTensor.StateCheckIteration
import Mathlib.Tactic

/-! The manuscript's state-preserving check (m6), with its stronger mass loss. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting

open Matrix Finset RevisedTensor
open scoped ComplexOrder MatrixOrder

variable {N Q A I : Type*} [Fintype N] [DecidableEq N] [Fintype Q]
  [Fintype A] [Fintype I]

set_option maxHeartbeats 850000 in
-- The proof aggregates two independently indexed lists and then restricts to the diagonal.
theorem sharp_check_step (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (W : I → Matrix N N ℂ) {X : Matrix N N ℂ} (hX : X.PosDef)
    (ht : (X * X).trace.re = 1)
    (hl : (X * X - ∑ i, W i * (W i)ᴴ).PosSemidef)
    (hr : (X * X - ∑ i, (W i)ᴴ * W i).PosSemidef)
    (hδ : blockDefect p M X ≤ (1 / 4096 : ℝ) ^ 8)
    (hM3 : Real.sqrt (checkedListDefect p M (fun x a => CFC.sqrt (M x a)) W) ≤
      Real.sqrt ((∑ i, blockDefect p M (W i)) / 2) + 14 * (1 / 4096 : ℝ) ^ 4) :
    let L (x : Q) := stateCheckFactor (fun a => CFC.sqrt (M x a)) X
    let U (x : Q) (j : A × I) := L x j.1 * W j.2 * (L x j.1)ᴴ
    arrayDefect p M U ≤ 3 / 4 * (∑ i, blockDefect p M (W i)) + 75 * (1 / 4096 : ℝ) ^ 4 ∧
      (∑ i, rectSquare (W i)) - 2 * (∑ i, blockDefect p M (W i)) -
        40 * (1 / 4096 : ℝ) ^ 4 ≤ ∑ x, p x * ∑ j, rectSquare (U x j) := by
  classical
  let s : ℝ := 1 / 4096
  change blockDefect p M X ≤ s ^ 8 at hδ
  let K (x : Q) (a : A) := CFC.sqrt (M x a)
  let L (x : Q) := stateCheckFactor (K x) X
  let U (x : Q) (a b : A) (i : I) := L x a * W i * (L x b)ᴴ
  let V (x : Q) (a b : A) (i : I) := K x a * W i * (K x b)ᴴ
  let Ud (x : Q) (j : A × I) := U x j.1 j.1 j.2
  let Vd (x : Q) (j : A × I) := V x j.1 j.1 j.2
  let d := ∑ i, blockDefect p M (W i)
  let m := ∑ i, rectSquare (W i)
  have hK (x : Q) (a : A) : (K x a).IsHermitian :=
    (CFC.sqrt_nonneg (M x a)).posSemidef.isHermitian
  have hsq (x : Q) (a : A) : K x a * K x a = M x a :=
    CFC.sqrt_mul_sqrt_self _ ((hM x).1 a).nonneg
  have hK1 (x : Q) : ∑ a, K x a * K x a = 1 := by simpa only [hsq] using (hM x).2
  have hKcap (x : Q) : (1 - ∑ a, (K x a)ᴴ * K x a).PosSemidef := by
    simp only [(hK _ _).eq, hK1, sub_self, Matrix.PosSemidef.zero]
  have hLcap (x : Q) := stateCheckFactor_gram_cap (K x) (hK x) hX
  have hsmall := stateCheck_small_change_4096 p hp hp1 M
    (fun x => (hM x).1) (fun x => (hM x).2) hX ht hδ
  change Real.sqrt (∑ x, p x * ∑ a, rectSquare ((L x a - K x a) * X)) ≤ 2 * s ^ 2 at hsmall
  have hfullChange : Real.sqrt (jointMass p (fun x a b i => U x a b i - V x a b i)) ≤
      4 * s ^ 2 := by
    have hh := independent_sandwich_change p hp K L hKcap hLcap W hX.isHermitian hl hr
    exact hh.trans (by linarith only [hsmall])
  have hKsingle (x : Q) (a : A) : (1 - (K x a)ᴴ * K x a).PosSemidef := by
    rw [(hK x a).eq, hsq, ← (hM x).2, ← sum_erase_add _ _ (mem_univ a), add_sub_cancel_right]
    exact Matrix.posSemidef_sum _ fun b _ => (hM x).1 b
  have hLsingle (x : Q) (a : A) : (1 - (L x a)ᴴ * L x a).PosSemidef :=
    stateCheckFactor_contraction (K x) (hK x) hX a
  have hdChange : Real.sqrt (∑ x, p x * ∑ j, rectSquare (Ud x j - Vd x j)) ≤ 4 * s ^ 2 := by
    simp only [Ud, Vd, U, V, Fintype.sum_prod_type]
    exact (weighted_double_sandwich_change p hp K L hKsingle hLsingle W hX.isHermitian hl hr).trans
      (by linarith only [hsmall])
  have hA_V : arrayDefect p M Vd = checkedListDefect p M K W := by
    simp only [arrayDefect, checkedListDefect, Vd, V, Fintype.sum_prod_type, (hK _ _).eq]
    exact sum_congr rfl fun x _ => congrArg (p x * ·) Finset.sum_comm
  have hnonneg (Y : Matrix N N ℂ) :=
    blockDefect_nonneg p hp1 hp M K hK hsq (fun x => (hM x).2) Y
  have hd : 0 ≤ d := sum_nonneg fun i _ => hnonneg (W i)
  have hu : 0 ≤ arrayDefect p M Ud :=
    sum_nonneg fun x _ => mul_nonneg (hp x) (sum_nonneg fun j _ => hnonneg (Ud x j))
  have hA := arrayDefect_change p hp hp1 M K hK hsq (fun x => (hM x).2) Ud Vd
  rw [hA_V] at hA
  refine ⟨defect_m6 hd hu (hA.trans (add_le_add hM3 hdChange)), ?_⟩
  have hO_V : offDiagMass p V = d := by
    unfold d offDiagMass
    simp_rw [blockDefect_off_diagonal p hp1 M K hK hsq (fun x => (hM x).2)]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    refine sum_congr rfl fun x _ => congrArg (p x * ·) ?_
    rw [sum_comm (s := (univ : Finset I)) (t := (univ : Finset A))]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm (s := (univ : Finset I)) (t := univ.erase a)]
    simp only [V, (hK _ _).eq, hsSquare, rectSquare]
  have hO := offDiagMass_comparison p hp U V
  rw [hO_V] at hO
  have hO_nonneg : 0 ≤ offDiagMass p U := by
    refine sum_nonneg fun x _ => mul_nonneg (hp x) (sum_nonneg fun a _ =>
      sum_nonneg fun b _ => sum_nonneg fun i _ => ?_)
    exact (Complex.nonneg_iff.mp
      (Matrix.posSemidef_conjTranspose_mul_self (U x a b i)).trace_nonneg).1
  have hOD :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) (hO.trans (add_le_add (le_refl _) hfullChange)) 2
  rw [Real.sq_sqrt hO_nonneg] at hOD
  have hComm := block_sqrt_commutator_budget p hp1 hp M
    (fun x => (hM x).1) (fun x => (hM x).2) hX.isHermitian
  have hE := checkEnvelope_weighted_cost p hp hp1 K hK hK1 hX.isHermitian ht
  have hE' : (∑ x, p x * (checkEnvelope (K x) (X * X) - X * X).trace.re) ≤ 4 * s ^ 4 := by
    refine hE.trans ?_
    have hh : (∑ x, p x * ∑ a, rectSquare (K x a * X - X * K x a)) ≤ 4 * s ^ 8 :=
      hComm.trans (by linarith only [hδ, show (0 : ℝ) ≤ s ^ 8 by positivity])
    have hs : 0 ≤ 2 * s ^ 4 := by positivity
    have hs' : (2 * s ^ 4) ^ 2 = 4 * s ^ 8 := by ring
    have hh' := Real.sqrt_le_iff.mpr ⟨hs, hh.trans_eq hs'.symm⟩
    linarith only [hh']
  have hfull : m - 8 * s ^ 4 ≤ jointMass p U := by
    have hpoint (x : Q) : m - (∑ a, ∑ b, ∑ i, rectSquare (U x a b i)) ≤
        2 * (checkEnvelope (K x) (X * X) - X * X).trace.re := by
      have hh := (independent_mass_loss (L x) W (X * X) (hLcap x) hl hr).trans
        (mul_le_mul_of_nonneg_left (adjusted_trace_loss (K x) (hK x) (hK1 x) hX)
          (by norm_num))
      change m - (∑ i, ∑ a, ∑ b, rectSquare (U x a b i)) ≤ _ at hh
      have he : (∑ i, ∑ a, ∑ b, rectSquare (U x a b i)) =
          ∑ a, ∑ b, ∑ i, rectSquare (U x a b i) := by
        rw [sum_comm (s := (univ : Finset I)) (t := (univ : Finset A))]
        exact sum_congr rfl fun a _ => Finset.sum_comm
      rwa [he] at hh
    have hh := sum_le_sum (s := (univ : Finset Q)) fun x _ =>
      mul_le_mul_of_nonneg_left (hpoint x) (hp x)
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul] at hh
    change m - jointMass p U ≤
      ∑ x, p x * (2 * (checkEnvelope (K x) (X * X) - X * X).trace.re) at hh
    simp_rw [← mul_left_comm (2 : ℝ), ← Finset.mul_sum] at hh
    linarith only [hh, hE']
  rw [jointMass_split] at hfull
  have hmass : m - 8 * s ^ 4 - (Real.sqrt d + 4 * s ^ 2) ^ 2 ≤ diagMass p U := by
    linarith only [hfull, hOD]
  simpa only [diagMass, Fintype.sum_prod_type] using mass_m6 hd hmass

end Papers.LowTotalDegree.BCSHalting
