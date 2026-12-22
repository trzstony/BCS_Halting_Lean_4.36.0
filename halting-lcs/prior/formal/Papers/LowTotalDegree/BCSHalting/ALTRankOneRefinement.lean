module

public import Papers.LowTotalDegree.BCSHalting.ALTGlobalCornerUnits
import Mathlib.Tactic

/-! Split the exceptional projection into literal orthogonal rank-one
corners. Every matrix supported on such a corner is exactly scalar. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTRankOneRefinement

open Matrix Round ALTCornerGapFrame ALTSpectralCheeger BaseSchmidtMismatch
open ALTLowTransport ALTNormalizedCoarea ALTGreedyReducing ALTGlobalCornerUnits
open ALTActualCornerGaps
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius

variable {d k : Type} [Fintype d] [DecidableEq d] [Fintype k]
local notation "M" => Matrix d d ℂ

def atom {r : ℕ} (i : Fin r) : Matrix (Fin r) (Fin r) ℂ :=
  BaseSpectralCutEstimate.cut {i}

theorem atom_sum (r : ℕ) : (∑ i : Fin r, atom i) = 1 := by
  ext a b
  by_cases h : a = b
  · subst b
    simp_rw [Matrix.sum_apply, atom, BaseSpectralCutEstimate.cut, weight,
      Matrix.diagonal_apply_eq, BaseSpectralLayer.bit, Finset.mem_singleton]
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
    · simp
    · intro x _ hx
      simp [Ne.symm hx]
  · simp [Matrix.sum_apply, atom, BaseSpectralCutEstimate.cut, weight, Matrix.diagonal_apply_ne,
      h, Matrix.one_apply_ne]

theorem atom_orth {r : ℕ} (i j : Fin r) (hij : i ≠ j) : atom i * atom j = 0 := by
  unfold atom BaseSpectralCutEstimate.cut weight
  rw [Matrix.diagonal_mul_diagonal]
  ext a b
  by_cases hab : a = b
  · subst b
    by_cases hai : a = i
    · subst a
      simp [BaseSpectralLayer.bit, hij]
    · simp [BaseSpectralLayer.bit, hai]
  · simp [Matrix.diagonal_apply_ne, hab]

omit [DecidableEq d] in
theorem exists_atoms (e : M) (he : IsProj e) :
    ∃ A : Fin e.rank → M,
      (∀ i, IsProj (A i) ∧ A i ≤ e ∧ (A i).rank = 1) ∧
      (∀ i j, i ≠ j → A i * A j = 0) ∧ ∑ i, A i = e := by
  obtain ⟨J, hJ, hE⟩ := exists_rank_frame e he
  let A (i : Fin e.rank) := lift J (atom i)
  have hp (i : Fin e.rank) : IsProj (atom i) := proj_cut {i}
  refine ⟨A, fun i => ⟨(lift_proj J e he hJ hE _ (hp i)).1,
    (lift_proj J e he hJ hE _ (hp i)).2, ?_⟩, ?_, ?_⟩
  · change (lift J (atom i)).rank = 1
    rw [lift_rank J hJ e he hE _ (hp i)]
    exact (rank_cut {i}).trans (Finset.card_singleton i)
  · intro i j h
    change lift J (atom i) * lift J (atom j) = 0
    rw [← lift_mul J hJ, atom_orth i j h, lift, Matrix.mul_zero, Matrix.zero_mul]
  · change (∑ i, J * (atom i) * Jᴴ) = e
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, atom_sum, Matrix.mul_one, hE]

theorem one_card_matrix_scalar {r : ℕ} (hr : r = 1) (X : Matrix (Fin r) (Fin r) ℂ) :
    X = X.trace • (1 : Matrix (Fin r) (Fin r) ℂ) := by
  have hn : Fintype.card (Fin r) = 1 := by rwa [Fintype.card_fin]
  obtain ⟨i, hi⟩ := Fintype.card_eq_one_iff.mp hn
  ext a b
  rw [hi a, hi b, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.trace,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rfl
  · intro j _ hji
    exact (hji (hi j)).elim

omit [DecidableEq d] in
theorem rank_one_corner_scalar (e X : M) (he : IsProj e) (hRank : e.rank = 1)
    (hEX : e * X = X) (hXE : X * e = X) :
    X = (X.trace / e.rank) • e := by
  obtain ⟨J, hJ, hE⟩ := exists_rank_frame e he
  have hx := lift_pull_eq J e X hE hEX hXE
  have hTr := lift_trace J hJ (pull J X)
  rw [hx] at hTr
  calc
    X = lift J (pull J X) := hx.symm
    _ = lift J ((pull J X).trace • 1) := congrArg (lift J) (one_card_matrix_scalar hRank _)
    _ = _ := by
      rw [lift_complex_smul, ← hTr, lift, Matrix.mul_one, hE, hRank, Nat.cast_one, div_one]

theorem refined_identity_corner (U : k → unitary M) (e : M) (he : IsProj e)
    (hU : ∀ j, (U j : M) * e = e ∧ e * (U j : M) = e) (c : ℝ) :
    ∃ A : Fin e.rank → M,
      (∀ i, IsProj (A i) ∧ A i ≤ e ∧ (A i).rank = 1) ∧
      (∀ i l, i ≠ l → A i * A l = 0) ∧ (∑ i, A i) = e ∧
      (∀ j i, (U j : M) * A i = A i ∧ A i * (U j : M) = A i) ∧
      ∀ i (X : M), A i * X = X → X * A i = X →
        c * (‖X - (X.trace / (A i).rank) • A i‖ ^ 2 / Fintype.card d) ≤
          normalizedEnergy U X := by
  obtain ⟨A, hA, hO, hS⟩ := exists_atoms e he
  refine ⟨A, hA, hO, hS, ?_, ?_⟩
  · intro j i
    have h1 := support_left e (A i) he (hA i).1 (hA i).2.1
    have h2 := support_right e (A i) he (hA i).1 (hA i).2.1
    constructor
    · calc
        _ = (U j : M) * (e * A i) := by rw [h1]
        _ = _ := by rw [← Matrix.mul_assoc, (hU j).1, h1]
    · calc
        _ = (A i * e) * (U j : M) := by rw [h2]
        _ = _ := by rw [Matrix.mul_assoc, (hU j).2, h2]
  · intro i X hAX hXA
    rw [sub_eq_zero.mpr (rank_one_corner_scalar (A i) X (hA i).1 (hA i).2.2 hAX hXA)]
    simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, mul_zero]
    unfold normalizedEnergy ALTMatrixCoarea.energy denom
    positivity

end Papers.LowTotalDegree.BCSHalting.ALTRankOneRefinement
