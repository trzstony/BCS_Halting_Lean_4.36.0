module
public import Papers.LowTotalDegree.BCSHalting.ALTClassAlgebra
public import Papers.LowTotalDegree.BCSHalting.ALTClassTransportFormula
import Mathlib.Tactic

/-! Identify the diagonal complement and each physical matrix unit in
the unital rank algebra built from the reconstructed frames. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTClassAlgebraFormula

open Matrix Finset ALTClassFrames ALTClassAlgebra ALTFullFrameTransport CenterAtomTransport
open ALTClassTransportFormula CenterRankClassAlgebra CenterBlockRealTwirl CenterBlockTwirl
open scoped BigOperators Kronecker

variable {d C : Type} [Fintype d] [DecidableEq d] [Fintype C] [DecidableEq C]
variable (n r : C → ℕ) (m : ℕ)
local notation "M" => Matrix d d ℂ
local notation "I" => ModelIndex n r
local notation "B" c => Matrix (Fin (nFull n m c)) (Fin (nFull n m c)) ℂ

omit [Fintype d] [DecidableEq d] in
theorem reindex_embed (X : ∀ c, B c) :
    starReindex (complementIndex n r m) (embed (nFull n m) (rFull r) X) =
      fromBlocks (embed n r (fun c => X (some c))) 0 0 (X none) := by
  ext a b
  cases a with
  | inl a =>
    obtain ⟨i, p, q⟩ := a
    cases b with
    | inl b =>
      obtain ⟨j, u, v⟩ := b
      change embed (nFull n m) (rFull r) X
        ⟨some i, p, q⟩ ⟨some j, u, v⟩ = embed n r (fun c => X (some c)) ⟨i, p, q⟩ ⟨j, u, v⟩
      by_cases e : i = j
      · subst j
        simp only [embed_apply, blockDiagonal'_apply_eq]
      · have hs : (some i : Option C) ≠ some j := fun he => e (Option.some.inj he)
        rw [embed_apply, embed_apply, blockDiagonal'_apply_ne _ _ _ hs,
          blockDiagonal'_apply_ne _ _ _ e]
    | inr b =>
      change embed (nFull n m) (rFull r) X ⟨some i, p, q⟩ ⟨none, b, (0 : Fin 1)⟩ = 0
      have h : (some i : Option C) ≠ none := by simp
      rw [embed_apply, blockDiagonal'_apply_ne _ _ _ h]
  | inr a =>
    cases b with
    | inl b =>
      obtain ⟨i, p, q⟩ := b
      change embed (nFull n m) (rFull r) X ⟨none, a, (0 : Fin 1)⟩ ⟨some i, p, q⟩ = 0
      have h : (none : Option C) ≠ some i := by simp
      rw [embed_apply, blockDiagonal'_apply_ne _ _ _ h]
    | inr b =>
      change embed (nFull n m) (rFull r) X ⟨none, a, (0 : Fin 1)⟩ ⟨none, b, (0 : Fin 1)⟩ =
        X none a b
      rw [embed_apply, blockDiagonal'_apply_eq]
      change X none a b * (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = _
      rw [one_apply_eq, mul_one]

theorem transport_formula (W : Matrix d I ℂ) (J : Matrix d (Fin m) ℂ)
    (hg : Wᴴ * W = 1) (hJ : Jᴴ * J = 1) (hJc : J * Jᴴ = 1 - W * Wᴴ)
    (X : ∀ c, B c) :
    transport n r W J hg hJ hJc (embed (nFull n m) (rFull r) X) =
      W * embed n r (fun c => X (some c)) * Wᴴ + J * X none * Jᴴ := by
  change fromCols W J * (starReindex (complementIndex n r m) (embed (nFull n m) (rFull r) X)) *
    (fromCols W J)ᴴ = _
  rw [reindex_embed, fromCols_mul_fromBlocks, conjTranspose_fromCols_eq_fromRows_conjTranspose]
  simp only [Matrix.mul_zero, add_zero, zero_add, fromCols_mul_fromRows]

theorem full_model_iff
    (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ) (J : Matrix d (Fin m) ℂ)
    (hg : Gram n r V) (hJ : Jᴴ * J = 1) (hJc : J * Jᴴ = 1 - support n r V) (Y : M) :
    Y ∈ rankAlgebra (nFull n m) (rFull r)
      (transport n r (frame n r V) J (frame_gram n r V hg) hJ
        ((frame_cogram n r V).symm ▸ hJc)) ↔
      ∃ X : ∀ c, B c, (∑ c, ∑ i, ∑ j, X (some c) i j • units n r V c i j) +
        J * X none * Jᴴ = Y := by
  have hc : J * Jᴴ = 1 - frame n r V * (frame n r V)ᴴ := by rwa [frame_cogram]
  rw [in_rankAlgebra]
  simp only [transported, transport_formula n r m (frame n r V) J (frame_gram n r V hg) hJ hc,
    physical_units_formula]

end Papers.LowTotalDegree.BCSHalting.ALTClassAlgebraFormula
