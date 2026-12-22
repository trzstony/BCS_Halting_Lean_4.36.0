module
public import Papers.LowTotalDegree.BCSHalting.EJKassabovTransposeEquiv
public import Papers.LowTotalDegree.BCSHalting.EJKassabovMatrixRankLifts
import Mathlib.Tactic

/-! The transposition/reversal intertwines every monomial cutoff
and the fixed spaces of full rectangular translations. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.EJKassabovFlipFixed
open Matrix Finset EJKassabovTransposeEquiv EJKassabovWordReversal
open EJKassabovRectangularAction EJKassabovMonomials EJKassabovCutoffLimit
open EJKassabovMatrixRankLifts HilbertSubgroupProjection

variable {I J X : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem cutoff_map (N : ℕ) :
    (cutoff (I := I) (J := J) (X := X) N).map flip.toMonoidHom =
      cutoff (I := J) (J := I) (X := X) N := by
  unfold cutoff
  rw [MonoidHom.map_closure]
  congr 1
  ext g
  constructor
  · rintro ⟨_, ⟨i, j, w, hw, rfl⟩, rfl⟩
    refine ⟨j, i, w.reverse, by simpa only [List.length_reverse] using hw, ?_⟩
    rw [MulEquiv.coe_toMonoidHom, flip_upper_single, reverseWord_monomial]
  · rintro ⟨i, j, w, hw, rfl⟩
    refine ⟨upper (Matrix.single j i (monomial w.reverse)), ?_, ?_⟩
    · exact ⟨j, i, w.reverse, by simpa only [List.length_reverse] using hw, rfl⟩
    · rw [MulEquiv.coe_toMonoidHom, flip_upper_single, reverseWord_monomial, List.reverse_reverse]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem fixed_flip_iff (U : EL J I X →* H ≃ₗᵢ[ℝ] H) (v : H) :
    v ∈ fixed (U.comp flip.toMonoidHom) allTranslations ↔
      v ∈ fixed U allTranslations := by
  constructor
  · intro h g hg
    obtain ⟨B, rfl⟩ := hg
    change U (upper B.toAdd) v = v
    rw [Matrix.matrix_eq_sum_single B.toAdd]
    apply upper_sum_fixed
    intro i _
    apply upper_sum_fixed
    intro j _
    let a := reverseWord (B.toAdd i j)
    have hx := h (upper (Matrix.single j i a)) ⟨Multiplicative.ofAdd (Matrix.single j i a), rfl⟩
    change U (flip (upper (Matrix.single j i a))) v = v at hx
    rw [flip_upper_single, show reverseWord a = B.toAdd i j from reverseWord_involutive _] at hx
    exact hx
  · intro h g hg
    obtain ⟨B, rfl⟩ := hg
    change (U.comp flip.toMonoidHom) (upper B.toAdd) v = v
    rw [Matrix.matrix_eq_sum_single B.toAdd]
    apply upper_sum_fixed
    intro i _
    apply upper_sum_fixed
    intro j _
    change U (flip (upper (Matrix.single i j (B.toAdd i j)))) v = v
    rw [flip_upper_single]
    exact h _ ⟨Multiplicative.ofAdd (Matrix.single j i (reverseWord (B.toAdd i j))), rfl⟩

theorem fixed_flip (U : EL J I X →* H ≃ₗᵢ[ℝ] H) :
    fixed (U.comp flip.toMonoidHom) allTranslations = fixed U allTranslations := by
  ext v
  exact fixed_flip_iff U v

end Papers.LowTotalDegree.BCSHalting.EJKassabovFlipFixed
