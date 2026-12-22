module
public import Papers.LowTotalDegree.BCSHalting.ALTClassFrames
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic

/-! Complete the common-rank class frames by one complementary frame.
The resulting unital algebra has precisely the direct sum of class
matrix factors with multiplicities and a full complementary factor. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTClassAlgebra

open Matrix Round Finset ALTClassFrames ALTFullFrameTransport CenterAtomTransport
open ALTCornerGapFrame ALTProjectionThreshold
open scoped BigOperators Matrix.Norms.Frobenius ComplexOrder

variable {d C : Type} [Fintype d] [DecidableEq d] [Fintype C] [DecidableEq C]
variable (n r : C → ℕ)
local notation "M" => Matrix d d ℂ
local notation "I" => ModelIndex n r

abbrev nFull (m : ℕ) : Option C → ℕ
  | none => m
  | some c => n c

abbrev rFull : Option C → ℕ
  | none => 1
  | some c => r c

def complementIndex (m : ℕ) :
    (Σ c, Fin (nFull n m c) × Fin (rFull r c)) ≃ (I ⊕ Fin m) where
  toFun a := match a with
    | ⟨none, j, _⟩ => Sum.inr j
    | ⟨some c, j, k⟩ => Sum.inl ⟨c, j, k⟩
  invFun s := match s with
    | Sum.inl ⟨c, j, k⟩ => ⟨some c, j, k⟩
    | Sum.inr j => ⟨none, j, (0 : Fin 1)⟩
  left_inv a := by
    obtain ⟨_ | c, j, k⟩ := a
    · change (⟨none, j, (0 : Fin 1)⟩ : Σ c, Fin (nFull n m c) × Fin (rFull r c)) = _
      rw [show (0 : Fin 1) = k from Subsingleton.elim _ _]
    · rfl
  right_inv s := by
    obtain ⟨c, j, k⟩ | j := s <;> rfl

theorem frame_proj (W : Matrix d I ℂ) (hg : Wᴴ * W = 1) :
    IsProj (1 - W * Wᴴ) := complement_projection (W * Wᴴ)
      (isProj_of_isometry hg).1 (isProj_of_isometry hg).2

theorem complement_orthogonal {m : ℕ} (W : Matrix d I ℂ) (J : Matrix d (Fin m) ℂ)
    (hg : Wᴴ * W = 1) (hJ : Jᴴ * J = 1) (hJc : J * Jᴴ = 1 - W * Wᴴ) :
    Wᴴ * J = 0 := by
  have hP : (1 - W * Wᴴ) * J = J := by
    rw [← hJc, Matrix.mul_assoc, hJ, Matrix.mul_one]
  have hw : Wᴴ * (1 - W * Wᴴ) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hg, Matrix.one_mul, sub_self]
  calc
    _ = Wᴴ * ((1 - W * Wᴴ) * J) := by rw [hP]
    _ = _ := by rw [← Matrix.mul_assoc, hw, Matrix.zero_mul]

theorem full_gram {m : ℕ} (W : Matrix d I ℂ) (J : Matrix d (Fin m) ℂ)
    (hg : Wᴴ * W = 1) (hJ : Jᴴ * J = 1) (hJc : J * Jᴴ = 1 - W * Wᴴ) :
    (fromCols W J)ᴴ * fromCols W J = 1 := by
  have h0 := complement_orthogonal n r W J hg hJ hJc
  have h0' : Jᴴ * W = 0 := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_zero] using
      congrArg Matrix.conjTranspose h0
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols, hg, h0, h0', hJ]
  exact fromBlocks_one

omit [Fintype d] [DecidableEq C] in
theorem full_cogram {m : ℕ} (W : Matrix d I ℂ) (J : Matrix d (Fin m) ℂ)
    (hJc : J * Jᴴ = 1 - W * Wᴴ) :
    fromCols W J * (fromCols W J)ᴴ = 1 := by
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows, hJc]
  abel

local notation "MC" m => Matrix (Σ c, Fin (nFull n m c) × Fin (rFull r c))
  (Σ c, Fin (nFull n m c) × Fin (rFull r c)) ℂ

def transport {m : ℕ} (W : Matrix d I ℂ) (J : Matrix d (Fin m) ℂ)
    (hg : Wᴴ * W = 1) (hJ : Jᴴ * J = 1) (hJc : J * Jᴴ = 1 - W * Wᴴ) : (MC m) ≃⋆ₐ[ℂ] M :=
  (starReindex (complementIndex n r m)).trans
    (changeFrame (fromCols W J) (full_gram n r W J hg hJ hJc) (full_cogram n r W J hJc))

theorem exists_frame_and_transport (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ)
    (hg : Gram n r V) :
    ∃ (m : ℕ) (J : Matrix d (Fin m) ℂ) (T : (MC m) ≃⋆ₐ[ℂ] M),
      Jᴴ * J = 1 ∧ J * Jᴴ = 1 - support n r V ∧
        ∀ X, T X = fromCols (frame n r V) J *
          (starReindex (complementIndex n r m) X) * (fromCols (frame n r V) J)ᴴ := by
  let W := frame n r V
  have hW := frame_gram n r V hg
  obtain ⟨J, hJ, hJc⟩ := exists_rank_frame (1 - W * Wᴴ) (frame_proj n r W hW)
  refine ⟨_, J, transport n r W J hW hJ hJc, hJ, ?_, fun _ => rfl⟩
  simpa only [W, frame_cogram] using hJc

end Papers.LowTotalDegree.BCSHalting.ALTClassAlgebra
