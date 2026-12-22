module

public import Papers.LowTotalDegree.BCSHalting.ALTStretchChoice
public import Papers.LowTotalDegree.BCSHalting.ALTPartitionRound
import Mathlib.Tactic

/-! The two complementary corners used to apply the square stretch
calculus to a rectangular partial isometry. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTStretchRectBlocks

open Matrix ALTPartitionStretch ALTTraceCoverage ALTStretchTrace ALTStretchProjection
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

variable {h k j : Type} [Fintype h] [DecidableEq h] [Fintype k] [DecidableEq k] [Fintype j]

local notation "S" => Matrix (h ⊕ k) (h ⊕ k) ℂ
local notation "H" => Matrix h h ℂ
local notation "K" => Matrix k k ℂ
local notation "A" => Matrix k h ℂ

def embed (X : A) : S := Matrix.fromBlocks 0 0 X 0

def blockLeft (X : H) : S := Matrix.fromBlocks X 0 0 0

def blockRight (X : K) : S := Matrix.fromBlocks 0 0 0 X

omit [Fintype h] [DecidableEq h] [Fintype k] [DecidableEq k] in
theorem embed_add (X Y : A) : embed (X + Y) = embed X + embed Y := by
  rw [embed, embed, embed, Matrix.fromBlocks_add]
  simp

omit [Fintype h] [DecidableEq h] [Fintype k] [DecidableEq k] in
theorem embed_sub (X Y : A) : embed (X - Y) = embed X - embed Y := by
  ext (i | i) (l | l) <;> simp [embed, Matrix.sub_apply]

omit [DecidableEq h] [DecidableEq k] in
theorem embed_source (X : A) : (embed X)ᴴ * embed X = blockLeft (Xᴴ * X) := by
  simp [embed, blockLeft, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]

omit [DecidableEq h] [DecidableEq k] in
theorem embed_range (X : A) : embed X * (embed X)ᴴ = blockRight (X * Xᴴ) := by
  simp [embed, blockRight, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]

omit [DecidableEq h] [DecidableEq k] in
theorem blockLeft_proj (P : H) (hP : Round.IsProj P) : Round.IsProj (blockLeft (k := k) P) := by
  classical
  refine ⟨?_, ?_⟩
  · simp [blockLeft, Matrix.fromBlocks_conjTranspose, hP.1]
  · simp [blockLeft, Matrix.fromBlocks_multiply, hP.2]

def paddedPartition (E : j → K) : Unit ⊕ j → S
  | Sum.inl _ => blockLeft 1
  | Sum.inr i => blockRight (E i)

theorem paddedPartition_isPartition (E : j → K) (hE : Partition E) :
    Partition (paddedPartition (h := h) E) := by
  constructor
  · intro i
    cases i with
    | inl a => simp [paddedPartition, blockLeft, Matrix.fromBlocks_conjTranspose]
    | inr a => simp [paddedPartition, blockRight, Matrix.fromBlocks_conjTranspose, hE.hermitian a]
  · intro i
    cases i with
    | inl a => simp [paddedPartition, blockLeft, Matrix.fromBlocks_multiply]
    | inr a => simp [paddedPartition, blockRight, Matrix.fromBlocks_multiply, hE.idem a]
  · intro i l hil
    cases i <;> cases l <;> simp only [paddedPartition]
    · exact (hil (congrArg Sum.inl (Subsingleton.elim _ _))).elim
    · simp [blockLeft, blockRight, Matrix.fromBlocks_multiply]
    · simp [blockLeft, blockRight, Matrix.fromBlocks_multiply]
    · simp [blockRight, Matrix.fromBlocks_multiply, hE.orthogonal _ _
        (fun he => hil (congrArg Sum.inr he))]
  · rw [Fintype.sum_sum_type]
    have h : (∑ i, blockRight (E i)) = blockRight (h := h) (∑ i, E i) := by
      ext (x | x) (y | y) <;> simp [blockRight, Matrix.sum_apply]
    simp only [paddedPartition, Fintype.sum_unique]
    rw [h, hE.complete]
    simp [blockLeft, blockRight, Matrix.fromBlocks_add, Matrix.fromBlocks_one]

omit [DecidableEq h] in
theorem same_corner (X : S) (P : H) (hX : X * blockLeft P = X)
    (hL : blockRight (1 : K) * X = X) :
    ∃ Y : A, X = embed Y := by
  refine ⟨fun i l => X (Sum.inr i) (Sum.inl l), ?_⟩
  have hTop : ∀ i j, X (Sum.inl i) j = 0 := by
    intro i j
    have hh := congrArg (fun M : S => M (Sum.inl i) j) hL
    simpa only [blockRight, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
      eq_comm] using hh
  have hRight : ∀ i j, X i (Sum.inr j) = 0 := by
    intro i j
    have hh := congrArg (fun M : S => M i (Sum.inr j)) hX
    simpa only [blockLeft, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero,
      eq_comm] using hh
  ext (i | i) (l | l)
  · exact hTop i (Sum.inl l)
  · exact hTop i (Sum.inr l)
  · rfl
  · exact hRight (Sum.inr i) l

theorem embed_hs (X : A) : ‖embed X‖ = ‖X‖ := by
  simp only [Matrix.frobenius_norm_def, Fintype.sum_sum_type, embed,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, norm_zero, Real.zero_rpow two_ne_zero,
    Finset.sum_const_zero, add_zero, zero_add]

def diagonalUnitary (U : unitary H) (V : unitary K) : unitary S := by
  refine ⟨Matrix.fromBlocks (U : H) 0 0 (V : K), Matrix.mem_unitaryGroup_iff'.mpr ?_⟩
  change (Matrix.fromBlocks (U : H) 0 0 (V : K))ᴴ *
    Matrix.fromBlocks (U : H) 0 0 (V : K) = 1
  simp [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one,
    show (U : H)ᴴ * (U : H) = 1 from Unitary.coe_star_mul_self U,
    show (V : K)ᴴ * (V : K) = 1 from Unitary.coe_star_mul_self V]

theorem diag_mul_embed (U : unitary H) (V : unitary K) (X : A) :
    (diagonalUnitary U V : S) * embed X = embed ((V : K) * X) := by
  simp [diagonalUnitary, embed, Matrix.fromBlocks_multiply]

theorem embed_mul_diag (U : unitary H) (V : unitary K) (X : A) :
    embed X * (diagonalUnitary U V : S) = embed (X * (U : H)) := by
  simp [diagonalUnitary, embed, Matrix.fromBlocks_multiply]

omit [DecidableEq k] in
theorem padded_leakage (E : j → K) (Q : K) :
    (∑ i, leakage (paddedPartition (h := h) E i) (blockRight Q)) =
      ∑ i, leakage (E i) Q := by
  rw [Fintype.sum_sum_type]
  simp [leakage, traceR, paddedPartition, blockLeft, blockRight, Matrix.fromBlocks_multiply,
    Matrix.trace, Fintype.sum_sum_type]

end Papers.LowTotalDegree.BCSHalting.ALTStretchRectBlocks
