module

public import Papers.LowTotalDegree.BCSHalting.BaseRoundedWords
import Mathlib.Tactic

/-! Word-occurrence bounds for one common spectral cut. The previous exact
sign compression is reused, but the word telescope sums the errors at the
occurrences rather than replacing them by a global maximum. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSSignedRounding

open Matrix Finset Unitary Papers.LowTotalDegree.Dilation
open BaseRestrictionGap HaltingConjugacyWords BaseSchmidtMismatch BaseWeightedRelators
open BaseCutIsometry BaseSpectralCutEstimate SlofstraSixRows
open scoped BigOperators ComplexOrder Matrix.Norms.Frobenius

variable {V n k : Type} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]

def deviation (X : V → U n) (Z : V → U k) (E : Matrix n k ℂ) (j : V) : ℝ :=
  ‖hs ((X j : Matrix n n ℂ) * E - E * (Z j : Matrix k k ℂ))‖

theorem word_embedding_le (X : V → U n) (Z : V → U k) (E : Matrix n k ℂ)
    (w : List V) :
    ‖hs (((eval X w : U n) : Matrix n n ℂ) * E -
      E * ((eval Z w : U k) : Matrix k k ℂ))‖ ≤ (w.map (deviation X Z E)).sum := by
  induction w with
  | nil => simp [hs, Pi.zero_def]
  | cons j w ih =>
    rw [eval_cons, eval_cons, Submonoid.coe_mul, Submonoid.coe_mul]
    apply (Papers.LowTotalDegree.Dilation.telescope (coe_star_mul_self (X j))
      (coe_mul_star_self (eval Z w))).trans
    simpa only [List.map_cons, List.sum_cons, deviation, add_comm] using
      add_le_add_left ih (deviation X Z E j)

private theorem norm_embed_right (S : Finset n) (A : Matrix n n ℂ) :
    ‖hs (A * embed S)‖ = ‖A * cut S‖ := by
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
  rw [← hs_sq_eq_frob_sq, ← embed_range, ← Matrix.mul_assoc, hs_mul_adjoint_isometry_sq _
    (embed_isometry S)]

private theorem sq_sum_list (xs : List ℝ) :
    xs.sum ^ 2 ≤ (xs.length : ℝ) * (xs.map fun x => x ^ 2).sum := by
  let f : Fin xs.length → ℝ := xs.get
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin xs.length))
    (fun _ => (1 : ℝ)) f
  have hxs : List.ofFn f = xs := List.ofFn_get xs
  have hsq : List.ofFn (fun i => f i ^ 2) = xs.map (fun x => x ^ 2) := by
    calc
      _ = (List.ofFn f).map (fun x => x ^ 2) := by
        rw [List.map_ofFn]
        rfl
      _ = _ := congrArg (List.map fun x : ℝ => x ^ 2) hxs
  have hxsum := congrArg List.sum hxs
  have hsqsum := congrArg List.sum hsq
  rw [List.sum_ofFn] at hxsum hsqsum
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, hxsum, hsqsum] using h

/-- A signed relator in the cropped Hilbert space has squared normalized
defect bounded by the sum of the original relator error and the rounding
errors at its actual letter occurrences, times the number of summands. -/
theorem signed_word_error (S : Finset n) (hS : S.Nonempty)
    (X : V → U n) (Z : V → U S) (w : List V) (b : Bool) :
    hsDistance (eval Z w * signedUnitary S b) 1 ^ 2 * (S.card : ℝ) ≤
      ((w.length + 1 : ℕ) : ℝ) *
        (‖(((eval X w * signedUnitary n b : U n) : Matrix n n ℂ) - 1) * cut S‖ ^ 2 +
          (w.map fun j => deviation X Z (embed S) j ^ 2).sum) := by
  let A : Matrix n n ℂ := (eval X w * signedUnitary n b : U n)
  let B : Matrix S S ℂ := (eval Z w * signedUnitary S b : U S)
  let E := embed S
  let errors := ‖(A - 1) * cut S‖ :: w.map (deviation X Z E)
  have hE : Eᴴ * E = 1 := embed_isometry S
  have hCard : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  have hplain := word_embedding_le X Z E w
  have h : ‖hs (A * E - E * B)‖ ≤ (w.map (deviation X Z E)).sum := by
    cases b
    · simpa [A, B, signedUnitary] using hplain
    · have hNeg (W : Matrix n S ℂ) : hs (-W) = -hs W := rfl
      have hh : A * E - E * B = -(((eval X w : U n) : Matrix n n ℂ) * E -
          E * ((eval Z w : U S) : Matrix S S ℂ)) := by
        simp only [A, B, signedUnitary, ↓reduceIte, mul_neg, mul_one, Unitary.coe_neg,
          Matrix.neg_mul, Matrix.mul_neg, sub_neg_eq_add, neg_sub]
        abel
      rwa [hh, hNeg, norm_neg]
  have hSub : E * (B - 1) = (A - 1) * E - (A * E - E * B) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one]
    abel
  have hh : ‖hs (B - 1)‖ ≤ errors.sum := by
    rw [← Papers.LowTotalDegree.Dilation.hs_mul_left hE, hSub, hs_sub]
    have htri := norm_sub_le (hs ((A - 1) * E)) (hs (A * E - E * B))
    have he : ‖hs ((A - 1) * E)‖ = ‖(A - 1) * cut S‖ := norm_embed_right S (A - 1)
    rw [he] at htri
    exact htri.trans (add_le_add_right h _)
  have hsq : ‖hs (B - 1)‖ ^ 2 ≤ errors.sum ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hh)).mpr hh
  have hf : hsDistance (eval Z w * signedUnitary S b) 1 ^ 2 * (S.card : ℝ) = ‖hs (B - 1)‖ ^ 2 := by
    rw [hs_sq_eq_frob_sq]
    change (‖B - 1‖ / Real.sqrt (Fintype.card S : ℝ)) ^ 2 * (S.card : ℝ) = _
    rw [Fintype.card_coe, div_pow, Real.sq_sqrt hCard.le, div_mul_cancel₀ _ hCard.ne']
  rw [hf]
  exact hsq.trans (by simpa only [errors, E, A, List.length_cons, List.length_map,
    List.map_cons, List.map_map, Function.comp_def, List.sum_cons] using sq_sum_list errors)

end Papers.LowTotalDegree.BCSHalting.HaltingLCSSignedRounding
