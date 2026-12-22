module

public import Papers.LowTotalDegree.BCSHalting.ALTPartitionRound
import Mathlib.Tactic

/-! The actual subequivalence family produced by a block-reducing partial
isometry, as used in ALT Proposition 3.5. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTOrthogonalPieces

open Matrix Round ALTPartitionStretch ALTPartitionRound
open scoped MatrixOrder ComplexOrder

variable {h k j : Type} [Fintype h] [DecidableEq h] [Fintype k] [DecidableEq k]
  [Fintype j]

local notation "H" => Matrix h h ℂ
local notation "K" => Matrix k k ℂ
local notation "A" => Matrix k h ℂ

omit [DecidableEq h] in
theorem subprojection_le (P Q : H) (hP : IsProj P) (hQ : IsProj Q) (hPQ : P * Q = Q) :
    Q ≤ P := by
  have hQP : Q * P = Q := by
    have h := congrArg Matrix.conjTranspose hPQ
    simpa only [Matrix.conjTranspose_mul, hP.1, hQ.1] using h
  apply Matrix.le_iff.mpr
  have hD : IsProj (P - Q) := ⟨by simp only [Matrix.conjTranspose_sub, hP.1, hQ.1], by
    simp only [Matrix.mul_sub, Matrix.sub_mul, hP.2, hQ.2, hPQ, hQP]
    abel⟩
  exact hD.posSemidef

omit [DecidableEq h] in
theorem orthogonal_pieces (Z : A) (hZ : IsProj (Zᴴ * Z))
    (E : j → K) (hE : Partition E) (hR : ∀ i, E i * (Z * Zᴴ) = (Z * Zᴴ) * E i)
    (J : j → Matrix h k ℂ) (hJ : ∀ i, (J i)ᴴ * J i = E i)
    (q : j → H) (hq : ∀ i, IsProj (q i)) (hqJ : ∀ i, q i * J i = J i) :
    ∃ V : j → H,
      (∀ i, V i = J i * Z) ∧
      (∀ i, IsProj ((V i)ᴴ * V i) ∧ IsProj (V i * (V i)ᴴ) ∧ V i * (V i)ᴴ ≤ q i) ∧
      (∀ i l, i ≠ l → ((V i)ᴴ * V i) * ((V l)ᴴ * V l) = 0) ∧
      (∑ i, (V i)ᴴ * V i) = Zᴴ * Z := by
  let V (i : j) : H := J i * Z
  let P (i : j) : H := (V i)ᴴ * V i
  let Q (i : j) : H := V i * (V i)ᴴ
  let R : K := Z * Zᴴ
  have hRZ : R * Z = Z := by
    unfold R
    rw [Matrix.mul_assoc, mul_source_rect _ Z hZ rfl]
  have hP (i : j) : P i = Zᴴ * E i * Z := by
    unfold P V
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc Zᴴ, ← Matrix.mul_assoc (J i)ᴴ, hJ]
    simp only [Matrix.mul_assoc]
  have hProd (i l : j) : P i * P l = Zᴴ * (E i * E l) * Z := by
    rw [hP, hP]
    calc
      _ = Zᴴ * (E i * R) * E l * Z := by unfold R; simp only [Matrix.mul_assoc]
      _ = Zᴴ * (R * E i) * E l * Z := by rw [hR]
      _ = Zᴴ * R * ((E i * E l) * Z) := by simp only [Matrix.mul_assoc]
      _ = _ := by
        have ha := congrArg Matrix.conjTranspose hRZ
        have hRH : Rᴴ = R := (Matrix.posSemidef_self_mul_conjTranspose Z).isHermitian.eq
        rw [Matrix.conjTranspose_mul, hRH] at ha
        rw [ha]
        simp only [Matrix.mul_assoc]
  have hPr (i : j) : IsProj (P i) := by
    refine ⟨(Matrix.posSemidef_conjTranspose_mul_self (V i)).isHermitian.eq, ?_⟩
    rw [hProd, hE.idem, ← hP]
  have hQr (i : j) : IsProj (Q i) := range_of_source (P i) (V i) rfl (hPr i).2
  have hqQ (i : j) : q i * Q i = Q i := by
    unfold Q V
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hqJ]
  refine ⟨V, fun i => rfl,
    fun i => ⟨hPr i, hQr i, subprojection_le _ _ (hq i) (hQr i) (hqQ i)⟩, ?_, ?_⟩
  · intro i l hil
    change P i * P l = 0
    rw [hProd, hE.orthogonal i l hil, Matrix.mul_zero, Matrix.zero_mul]
  · change (∑ i, P i) = _
    simp only [hP, ← Matrix.sum_mul, ← Matrix.mul_sum, hE.complete, Matrix.mul_one]

end Papers.LowTotalDegree.BCSHalting.ALTOrthogonalPieces
