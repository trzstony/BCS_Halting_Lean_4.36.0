module

public import Papers.LowTotalDegree.BCSHalting.BaseCutSelection
public import Papers.LowTotalDegree.BCSHalting.BaseCutIsometry
public import Papers.LowTotalDegree.BCSHalting.BaseWeightedRelators
import Mathlib.Tactic

/-! Combine one common spectral cut and compressed signs into a
dimension-free approximate tuple. Relator words telescope along the
embedding of the selected subspace. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.BaseRoundedWords

open Matrix Finset Unitary Papers.LowTotalDegree.Dilation
open BaseRestrictionGap HaltingConjugacyWords BaseSchmidtMismatch BaseWeightedRelators
open BaseCutSelection BaseCutIsometry BaseSpectralCutEstimate SlofstraSixRows
open scoped BigOperators ComplexOrder Matrix.Norms.Frobenius

variable {V R n k : Type} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]

private theorem rect_word (X : V → U n) (Z : V → U k) (E : Matrix n k ℂ) (ε : ℝ)
    (h : ∀ j, ‖hs ((X j : Matrix n n ℂ) * E - E * (Z j : Matrix k k ℂ))‖ ≤ ε)
    (w : List V) :
    ‖hs (((eval X w : U n) : Matrix n n ℂ) * E -
      E * ((eval Z w : U k) : Matrix k k ℂ))‖ ≤ w.length * ε := by
  induction w with
  | nil => simp [hs, Pi.zero_def]
  | cons j w ih =>
    rw [eval_cons, eval_cons, Submonoid.coe_mul, Submonoid.coe_mul]
    apply (Dilation.telescope (coe_star_mul_self (X j))
      (coe_mul_star_self (eval Z w))).trans
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact add_le_add ih (h j)

private theorem norm_embed_right (S : Finset n) (A : Matrix n n ℂ) :
    ‖hs (A * embed S)‖ = ‖A * cut S‖ := by
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
  rw [← hs_sq_eq_frob_sq, ← embed_range, ← Matrix.mul_assoc, hs_mul_adjoint_isometry_sq _
    (embed_isometry S)]

private theorem rounded_relator (S : Finset n) (hS : S.Nonempty)
    (X : V → U n) (Z : V → U S) (w : List V) {e L : ℝ} (he : 0 ≤ e)
    (hL : (w.length : ℝ) ≤ L)
    (hRound : ∀ j, ‖hs ((X j : Matrix n n ℂ) * embed S -
      embed S * (Z j : Matrix S S ℂ))‖ ≤ Real.sqrt (e * S.card))
    (hRel : ‖(((eval X w : U n) : Matrix n n ℂ) - 1) * cut S‖ ≤ Real.sqrt (e * S.card)) :
    hsDistance (eval Z w) 1 ≤ (L + 1) * Real.sqrt e := by
  let A : Matrix n n ℂ := (eval X w : U n)
  let B : Matrix S S ℂ := (eval Z w : U S)
  let E := embed S
  have hE : Eᴴ * E = 1 := embed_isometry S
  have hCard : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  have h := rect_word X Z E (Real.sqrt (e * S.card)) hRound w
  have hn : ‖hs ((A - 1) * E)‖ ≤ Real.sqrt (e * S.card) :=
    (norm_embed_right S (A - 1)).trans_le hRel
  have hSub : E * (B - 1) = (A - 1) * E - (A * E - E * B) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one]
    abel
  have hh : ‖hs (B - 1)‖ ≤ (L + 1) * Real.sqrt (e * S.card) := by
    rw [← Dilation.hs_mul_left hE, hSub, hs_sub]
    have htri := norm_sub_le (hs ((A - 1) * E)) (hs (A * E - E * B))
    have hLength := mul_le_mul_of_nonneg_right hL (Real.sqrt_nonneg (e * S.card))
    dsimp only [A, B] at *
    linarith only [htri, h, hLength, hn]
  have hh' : ‖B - 1‖ ≤ (L + 1) * Real.sqrt (e * S.card) := by
    have heq : ‖hs (B - 1)‖ = ‖B - 1‖ :=
      (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (hs_sq_eq_frob_sq _)
    rwa [heq] at hh
  change ‖B - 1‖ / Real.sqrt (Fintype.card S : ℝ) ≤ _
  rw [Fintype.card_coe, div_le_iff₀ (Real.sqrt_pos.2 hCard)]
  simpa only [Real.sqrt_mul he, mul_assoc] using hh'

private theorem rounded_signed_relator (S : Finset n) (hS : S.Nonempty)
    (X : V → U n) (Z : V → U S) (w : List V) (b : Bool) {e L : ℝ} (he : 0 ≤ e)
    (hL : (w.length : ℝ) ≤ L)
    (hRound : ∀ j, ‖hs ((X j : Matrix n n ℂ) * embed S -
      embed S * (Z j : Matrix S S ℂ))‖ ≤ Real.sqrt (e * S.card))
    (hRel : ‖(((eval X w * signedUnitary n b : U n) : Matrix n n ℂ) - 1) * cut S‖ ≤
      Real.sqrt (e * S.card)) :
    hsDistance (eval Z w * signedUnitary S b) 1 ≤ (L + 1) * Real.sqrt e := by
  let A : Matrix n n ℂ := (eval X w * signedUnitary n b : U n)
  let B : Matrix S S ℂ := (eval Z w * signedUnitary S b : U S)
  let E := embed S
  have hE : Eᴴ * E = 1 := embed_isometry S
  have hCard : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  have hplain := rect_word X Z E (Real.sqrt (e * S.card)) hRound w
  have h : ‖hs (A * E - E * B)‖ ≤ w.length * Real.sqrt (e * S.card) := by
    cases b
    · simpa [A, B, signedUnitary] using hplain
    · have hNeg (W : Matrix n S ℂ) : hs (-W) = -hs W := rfl
      have hh : A * E - E * B = -(((eval X w : U n) : Matrix n n ℂ) * E -
          E * ((eval Z w : U S) : Matrix S S ℂ)) := by
        simp only [A, B, signedUnitary, ↓reduceIte, mul_neg, mul_one, Unitary.coe_neg,
          Matrix.neg_mul, Matrix.mul_neg, sub_neg_eq_add, neg_sub]
        abel
      rwa [hh, hNeg, norm_neg]
  have hn : ‖hs ((A - 1) * E)‖ ≤ Real.sqrt (e * S.card) :=
    (norm_embed_right S (A - 1)).trans_le hRel
  have hSub : E * (B - 1) = (A - 1) * E - (A * E - E * B) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one]
    abel
  have hh : ‖hs (B - 1)‖ ≤ (L + 1) * Real.sqrt (e * S.card) := by
    rw [← Dilation.hs_mul_left hE, hSub, hs_sub]
    have htri := norm_sub_le (hs ((A - 1) * E)) (hs (A * E - E * B))
    have hLength := mul_le_mul_of_nonneg_right hL (Real.sqrt_nonneg (e * S.card))
    dsimp only [A, B] at *
    linarith only [htri, h, hLength, hn]
  have hh' : ‖B - 1‖ ≤ (L + 1) * Real.sqrt (e * S.card) := by
    have heq : ‖hs (B - 1)‖ = ‖B - 1‖ :=
      (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (hs_sq_eq_frob_sq _)
    rwa [heq] at hh
  change ‖B - 1‖ / Real.sqrt (Fintype.card S : ℝ) ≤ _
  rw [Fintype.card_coe, div_le_iff₀ (Real.sqrt_pos.2 hCard)]
  simpa only [Real.sqrt_mul he, mul_assoc] using hh'

variable [Fintype V] [Fintype R]

/-- Spectral rounding after the weighted incidence estimates: one common
nonzero support, exact involutions there, and a normalized error bound
for every weighted relator. -/
theorem common_spectral_rounding (X : V → U n) (words : R → List V)
    (hInv : ∀ j, ((X j : Matrix n n ℂ)ᴴ) = (X j : Matrix n n ℂ)) (lam : n → ℝ)
    (hLam : ∀ i, 0 ≤ lam i) (hnorm : ∑ i, lam i ^ 2 = 1) {u L : ℝ}
    (hu : 0 ≤ u) (hL : 0 ≤ L)
    (hComm : ∀ j, ‖(X j : Matrix n n ℂ) * weight lam - weight lam * X j‖ ≤ Real.sqrt 2 * u)
    (hRel : ∀ r, ‖(((eval X (words r) : U n) : Matrix n n ℂ) - 1) * weight lam‖ ≤ L * u)
    (hLen : ∀ r, ((words r).length : ℝ) ≤ L) :
    let e := 3 * (Fintype.card V : ℝ) * u + (Fintype.card R : ℝ) * L ^ 2 * u ^ 2
    ∃ (S : Finset n) (Z : V → U S), S.Nonempty ∧
      (∀ j, Z j * Z j = 1) ∧
      ∀ r, hsDistance (eval Z (words r)) 1 ≤ (L + 1) * Real.sqrt e := by
  dsimp only
  let e := 3 * (Fintype.card V : ℝ) * u + (Fintype.card R : ℝ) * L ^ 2 * u ^ 2
  have he : 0 ≤ e := by dsimp [e]; positivity
  let M (r : R) : Matrix n n ℂ := ((eval X (words r) : U n) : Matrix n n ℂ) - 1
  obtain ⟨S, hS, hEnergy⟩ := exists_common_cut X M lam hLam hnorm hu hL hComm hRel
  have hX₂ (j : V) : (X j : Matrix n n ℂ) * X j = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, hInv j] using coe_star_mul_self (X j)
  have hSign (j : V) := compressed_sign_cut S (X j : Matrix n n ℂ) (hInv j) (hX₂ j)
  choose Z hZ hZ₂ hRound using hSign
  let Y (j : V) : U S := ⟨Z j, Unitary.mem_iff.2 (by
    rw [Matrix.star_eq_conjTranspose, hZ j]; exact ⟨hZ₂ j, hZ₂ j⟩)⟩
  refine ⟨S, Y, hS, fun j => Subtype.ext (hZ₂ j), ?_⟩
  have hf (j : V) : ‖hs ((X j : Matrix n n ℂ) * embed S -
      embed S * (Y j : Matrix S S ℂ))‖ ≤ Real.sqrt (e * S.card) := by
    apply Real.le_sqrt_of_sq_le
    apply (hRound j).trans
    have hh := Finset.single_le_sum (f := fun k : V => ‖(X k : Matrix n n ℂ) *
      cut S - cut S * X k‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)
    exact (le_add_of_le_of_nonneg hh (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans hEnergy
  intro r
  have hg : ‖M r * cut S‖ ≤ Real.sqrt (e * S.card) := by
    apply Real.le_sqrt_of_sq_le
    have hh := Finset.single_le_sum (f := fun s : R => ‖M s * cut S‖ ^ 2)
      (fun s _ => sq_nonneg _) (Finset.mem_univ r)
    exact (le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => sq_nonneg _) hh).trans hEnergy
  exact rounded_relator S hS X Y (words r) he (hLen r) hf hg

/-- Spectral rounding after the weighted incidence estimates: one common
nonzero support, exact involutions there, and a normalized error bound
for every weighted relator. -/
theorem common_signed_spectral_rounding (X : V → U n) (words : R → List V) (sgn : R → Bool)
    (hInv : ∀ j, ((X j : Matrix n n ℂ)ᴴ) = (X j : Matrix n n ℂ)) (lam : n → ℝ)
    (hLam : ∀ i, 0 ≤ lam i) (hnorm : ∑ i, lam i ^ 2 = 1) {u L : ℝ}
    (hu : 0 ≤ u) (hL : 0 ≤ L)
    (hComm : ∀ j, ‖(X j : Matrix n n ℂ) * weight lam - weight lam * X j‖ ≤ Real.sqrt 2 * u)
    (hRel : ∀ r, ‖(((eval X (words r) * signedUnitary n (sgn r) : U n) : Matrix n n ℂ) - 1) *
      weight lam‖ ≤ L * u)
    (hLen : ∀ r, ((words r).length : ℝ) ≤ L) :
    let e := 3 * (Fintype.card V : ℝ) * u + (Fintype.card R : ℝ) * L ^ 2 * u ^ 2
    ∃ (S : Finset n) (Z : V → U S), S.Nonempty ∧
      (∀ j, Z j * Z j = 1) ∧
      ∀ r, hsDistance (eval Z (words r) * signedUnitary S (sgn r)) 1 ≤ (L + 1) * Real.sqrt e := by
  dsimp only
  let e := 3 * (Fintype.card V : ℝ) * u + (Fintype.card R : ℝ) * L ^ 2 * u ^ 2
  have he : 0 ≤ e := by dsimp [e]; positivity
  let M (r : R) : Matrix n n ℂ :=
    ((eval X (words r) * signedUnitary n (sgn r) : U n) : Matrix n n ℂ) - 1
  obtain ⟨S, hS, hEnergy⟩ := exists_common_cut X M lam hLam hnorm hu hL hComm hRel
  have hX₂ (j : V) : (X j : Matrix n n ℂ) * X j = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, hInv j] using coe_star_mul_self (X j)
  have hSign (j : V) := compressed_sign_cut S (X j : Matrix n n ℂ) (hInv j) (hX₂ j)
  choose Z hZ hZ₂ hRound using hSign
  let Y (j : V) : U S := ⟨Z j, Unitary.mem_iff.2 (by
    rw [Matrix.star_eq_conjTranspose, hZ j]; exact ⟨hZ₂ j, hZ₂ j⟩)⟩
  refine ⟨S, Y, hS, fun j => Subtype.ext (hZ₂ j), ?_⟩
  have hf (j : V) : ‖hs ((X j : Matrix n n ℂ) * embed S -
      embed S * (Y j : Matrix S S ℂ))‖ ≤ Real.sqrt (e * S.card) := by
    apply Real.le_sqrt_of_sq_le
    apply (hRound j).trans
    have hh := Finset.single_le_sum (f := fun k : V => ‖(X k : Matrix n n ℂ) *
      cut S - cut S * X k‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)
    exact (le_add_of_le_of_nonneg hh (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans hEnergy
  intro r
  have hg : ‖M r * cut S‖ ≤ Real.sqrt (e * S.card) := by
    apply Real.le_sqrt_of_sq_le
    have hh := Finset.single_le_sum (f := fun s : R => ‖M s * cut S‖ ^ 2)
      (fun s _ => sq_nonneg _) (Finset.mem_univ r)
    exact (le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => sq_nonneg _) hh).trans hEnergy
  exact rounded_signed_relator S hS X Y (words r) (sgn r) he (hLen r) hf hg

end Papers.LowTotalDegree.BCSHalting.BaseRoundedWords
