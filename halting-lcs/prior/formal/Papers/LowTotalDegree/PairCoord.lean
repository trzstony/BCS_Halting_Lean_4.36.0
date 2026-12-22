module

public import Papers.LowTotalDegree.SpectralScore
public import Papers.LowTotalDegree.ParCalc
import Mathlib.Tactic

/-!
# Coordinates determined by a pair, `(eq:score)`, and the minimax pair (`label-free-final`, §2.1)

Source: revised `label-free-final.tex`, Section 2.1 ("Coordinates determined by the pair",
"The score", `(eq:score)`, "Minimax").

For a pair `x = (Φ, R)` with `C_R ≻ 0`, put `A = C_R^{-1/2} C_Φ C_R^{-1/2}` and diagonalize
`A = U diag(a) U^*`. With `G = C_R^{1/2} U` we have `C_R = G G^*` and `C_Φ = G diag(a) G^*`.
The coordinates are `v_i = √a_i G e_i` and `d_i = 1/a_i` (for `a_i > 0`; atoms with `a_i = 0`
vanish and get `d_i = 1`). Then
* `V V^* = ∑_i |v_i⟩⟨v_i| = C_Φ` (`coordOf_phi`);
* `V D V^* = C_R^{1/2} P_E C_R^{1/2} ⪯ C_R` (`coordOf_le`);
* `V f(D) V^* = C_R^{1/2} h(A) C_R^{1/2}` with `h(t) = t f(1/t)` represents a self-adjoint map,
  because `C_R^{1/2}` and `h(A)` are real functions of operators commuting with the real structure.

## Main results

* `coordOf` — the coordinates `(V, D)` of a pair, as a `Coord`.
* `uPar` — the score `u(x,y) = ℓ(𝓕(x,y))` written with `(eq:score)`:
  `𝓕(x,y) = (I ⊗ W)[(C_Φ ⊗ I) : (C_R ⊗ D'^{-1})](I ⊗ W)^*`, as
  `(1/n) ∑_r ⟨(I⊗W)^*μ^*e_r, [(C_Φ ⊗ I) : (C_R ⊗ D'^{-1})] (I⊗W)^*μ^*e_r⟩`.
* `uPar_eq_sscore` — **`(eq:score)` agrees with the joint functional calculus**:
  `uPar` equals the spectral score `∑ d_i/(d_i+d'_j) ℓ(|v_i⟩⟨v_i| ⊗ |w_j⟩⟨w_j|)`.
* `score_add_score` — **`u(x,y) + u(y,x) = 1`** on the pair domain.
* `score_concaveOn`, `score_uscOn` — `u(·, y)` is concave and upper semicontinuous.
* `exists_minimax_pair` — **Minimax**: on a nonempty compact convex set of pairs there is `x`
  with `u(z, x) ≤ 1/2` for all `z`.
-/

@[expose] public section

namespace Papers.LowTotalDegree.ChoiMap

open Matrix Finset Score
open scoped Kronecker ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

local notation "𝓜" n => Matrix (n × n) (n × n) ℂ

/-! ### Square roots and the matrix `A` -/

/-- `C_R^{1/2}`. -/
noncomputable def sqM (R : 𝓜 n) : 𝓜 n := cfc Real.sqrt R

/-- `C_R^{-1/2}`. -/
noncomputable def isqM (R : 𝓜 n) : 𝓜 n := cfc (fun t => (Real.sqrt t)⁻¹) R

/-- `A = C_R^{-1/2} C_Φ C_R^{-1/2}`. -/
noncomputable def Amat (P R : 𝓜 n) : 𝓜 n := isqM R * P * isqM R

lemma sqM_herm (R : 𝓜 n) : (sqM R).IsHermitian := cfc_predicate _ _

lemma isqM_herm (R : 𝓜 n) : (isqM R).IsHermitian := cfc_predicate _ _

lemma fin_cont {A : 𝓜 n} (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ A) :=
  (Matrix.finite_real_spectrum (A := A)).continuousOn f

section PosDef

variable {R : 𝓜 n} (hR : R.PosDef)
include hR

lemma spec_pos : ∀ t ∈ spectrum ℝ R, 0 < t := by
  intro t ht
  rw [hR.isHermitian.spectrum_real_eq_range_eigenvalues] at ht
  obtain ⟨i, rfl⟩ := ht
  exact hR.eigenvalues_pos i

lemma sqM_mul_sqM : sqM R * sqM R = R := by
  have hsa : IsSelfAdjoint R := hR.isHermitian
  have h1 := cfc_mul Real.sqrt Real.sqrt R (fin_cont _) (fin_cont _)
  have h2 : cfc (fun t => Real.sqrt t * Real.sqrt t) R = cfc (fun t : ℝ => t) R :=
    cfc_congr fun t ht => Real.mul_self_sqrt (spec_pos hR t ht).le
  unfold sqM
  rw [← h1, h2, cfc_id' ℝ R]

lemma sqM_mul_isqM : sqM R * isqM R = 1 := by
  have hsa : IsSelfAdjoint R := hR.isHermitian
  have h1 := cfc_mul Real.sqrt (fun t => (Real.sqrt t)⁻¹) R (fin_cont _) (fin_cont _)
  have h2 : cfc (fun t => Real.sqrt t * (Real.sqrt t)⁻¹) R = cfc (fun _ : ℝ => (1 : ℝ)) R :=
    cfc_congr fun t ht => mul_inv_cancel₀ (Real.sqrt_pos.mpr (spec_pos hR t ht)).ne'
  unfold sqM isqM
  rw [← h1, h2, cfc_const_one ℝ R]

lemma isqM_mul_sqM : isqM R * sqM R = 1 := by
  have hsa : IsSelfAdjoint R := hR.isHermitian
  have h1 := cfc_mul (fun t => (Real.sqrt t)⁻¹) Real.sqrt R (fin_cont _) (fin_cont _)
  have h2 : cfc (fun t => (Real.sqrt t)⁻¹ * Real.sqrt t) R = cfc (fun _ : ℝ => (1 : ℝ)) R :=
    cfc_congr fun t ht => inv_mul_cancel₀ (Real.sqrt_pos.mpr (spec_pos hR t ht)).ne'
  unfold sqM isqM
  rw [← h1, h2, cfc_const_one ℝ R]

end PosDef

lemma Amat_posSemidef {P : 𝓜 n} (hP : P.PosSemidef) (R : 𝓜 n) : (Amat P R).PosSemidef := by
  have := hP.mul_mul_conjTranspose_same (isqM R)
  rwa [(isqM_herm R).eq] at this

omit [DecidableEq n] in
lemma isSA_mul {C D : 𝓜 n} (hC : IsSA C) (hD : IsSA D) : IsSA (C * D) := by
  unfold IsSA at *; rw [conjSwap_mul, hC, hD]

/-! ### The spectral decomposition of `A` -/

/-- The hypotheses on a pair `x = (Φ, R)` used for its coordinates. -/
structure PairHyp (P R : 𝓜 n) : Prop where
  psd : P.PosSemidef
  saP : IsSA P
  pd : R.PosDef
  saR : IsSA R


section Spectral

variable {P R : 𝓜 n} (hP : PairHyp P R)

/-- The unitary `U` diagonalizing `A`. -/
noncomputable def Umat : 𝓜 n := ((Amat_posSemidef hP.psd R).isHermitian.eigenvectorUnitary : 𝓜 n)

/-- The eigenvalues `a_i ≥ 0` of `A`. -/
noncomputable def aval : n × n → ℝ := (Amat_posSemidef hP.psd R).isHermitian.eigenvalues

lemma aval_nonneg (i : n × n) : 0 ≤ aval hP i := (Amat_posSemidef hP.psd R).eigenvalues_nonneg i

lemma Umat_mul_star : Umat hP * (Umat hP)ᴴ = 1 := by
  unfold Umat
  rw [← star_eq_conjTranspose]
  exact Unitary.coe_mul_star_self _

lemma star_mul_Umat : (Umat hP)ᴴ * Umat hP = 1 := by
  unfold Umat
  rw [← star_eq_conjTranspose]
  exact Unitary.coe_star_mul_self _

/-- `h(A) = U diag(h(a)) U^*`. -/
lemma cfc_Amat (h : ℝ → ℝ) :
    cfc h (Amat P R) = Umat hP * diagonal (fun i => ((h (aval hP i) : ℝ) : ℂ)) *
      (Umat hP)ᴴ := by
  rw [(Amat_posSemidef hP.psd R).isHermitian.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rfl

lemma Amat_eq : Amat P R = Umat hP * diagonal (fun i => ((aval hP i : ℝ) : ℂ)) *
      (Umat hP)ᴴ := by
  have := (Amat_posSemidef hP.psd R).isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at this
  exact this

/-- `G = C_R^{1/2} U`. -/
noncomputable def Gmat : 𝓜 n := sqM R * Umat hP

/-- `G^{-1} = U^* C_R^{-1/2}`. -/
noncomputable def Ginv : 𝓜 n := (Umat hP)ᴴ * isqM R

variable {hP}

lemma Ginv_mul_Gmat (hR : R.PosDef) : Ginv hP * Gmat hP = 1 := by
  unfold Ginv Gmat
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (isqM R), isqM_mul_sqM hR, Matrix.one_mul,
    star_mul_Umat]

lemma Gmat_mul_Ginv (hR : R.PosDef) : Gmat hP * Ginv hP = 1 := by
  unfold Ginv Gmat
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Umat hP), Umat_mul_star, Matrix.one_mul,
    sqM_mul_isqM hR]

lemma Gmat_conjTranspose : (Gmat hP)ᴴ = (Umat hP)ᴴ * sqM R := by
  unfold Gmat; rw [conjTranspose_mul, (sqM_herm R).eq]

/-- `C_R = G G^*`. -/
lemma R_eq_G (hR : R.PosDef) : R = Gmat hP * (Gmat hP)ᴴ := by
  rw [Gmat_conjTranspose]
  unfold Gmat
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Umat hP), Umat_mul_star, Matrix.one_mul,
    sqM_mul_sqM hR]

/-- `C_R^{1/2} h(A) C_R^{1/2} = G diag(h(a)) G^*`. -/
lemma sq_cfc_sq (h : ℝ → ℝ) :
    sqM R * cfc h (Amat P R) * sqM R =
      Gmat hP * diagonal (fun i => ((h (aval hP i) : ℝ) : ℂ)) * (Gmat hP)ᴴ := by
  rw [cfc_Amat hP, Gmat_conjTranspose]
  unfold Gmat
  simp only [Matrix.mul_assoc]

/-- `C_Φ = G diag(a) G^*`. -/
lemma P_eq_G (hR : R.PosDef) :
    P = Gmat hP * diagonal (fun i => ((aval hP i : ℝ) : ℂ)) * (Gmat hP)ᴴ := by
  have h1 : sqM R * Amat P R * sqM R = P := by
    unfold Amat
    calc sqM R * (isqM R * P * isqM R) * sqM R = (sqM R * isqM R) * P * (isqM R * sqM R) := by
          simp only [Matrix.mul_assoc]
      _ = P := by rw [sqM_mul_isqM hR, isqM_mul_sqM hR, Matrix.one_mul, Matrix.mul_one]
  conv_lhs => rw [← h1]
  rw [Amat_eq hP, Gmat_conjTranspose]
  unfold Gmat
  simp only [Matrix.mul_assoc]

end Spectral

/-! ### `∑_i c_i |G e_i⟩⟨G e_i| = G diag(c) G^*` -/

omit [DecidableEq n] [Fintype n] in
lemma sum_vecMulVec_col {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix (n × n) ι ℂ)
    (c : ι → ℂ) :
    ∑ i, c i • vecMulVec (G *ᵥ Pi.single i 1) (star (G *ᵥ Pi.single i 1)) =
      G * diagonal c * Gᴴ := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, mulVec_single_one, col_apply,
    Pi.star_apply, smul_eq_mul, Matrix.mul_apply, diagonal_apply, conjTranspose_apply, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact sum_congr rfl fun i _ => by ring

/-! ### The coordinates of a pair -/

/-- `d_i = 1/a_i` for `a_i > 0`, and `1` on the kernel of `A`. -/
noncomputable def dfun (t : ℝ) : ℝ := if 0 < t then t⁻¹ else 1

lemma dfun_pos (t : ℝ) : 0 < dfun t := by
  unfold dfun; split_ifs with h
  · exact inv_pos.mpr h
  · exact one_pos

lemma dfun_mul {t : ℝ} (ht : 0 ≤ t) : dfun t * t = if 0 < t then 1 else 0 := by
  unfold dfun
  split_ifs with h
  · exact inv_mul_cancel₀ h.ne'
  · rw [le_antisymm (not_lt.mp h) ht, mul_zero]

variable {P R : 𝓜 n}

/-- The vectors `G e_i`. -/
noncomputable def gcol (hP : PairHyp P R) (i : n × n) : n × n → ℂ :=
  Gmat hP *ᵥ Pi.single i 1

lemma sa_fcalc (h : PairHyp P R) (f : ℝ → ℝ) :
    IsSA (∑ i, ((f (dfun (aval h i)) : ℝ) : ℂ) •
      vecMulVec ((Real.sqrt (aval h i) : ℂ) • gcol h i)
        (star ((Real.sqrt (aval h i) : ℂ) • gcol h i))) := by
  have key : (∑ i, ((f (dfun (aval h i)) : ℝ) : ℂ) •
      vecMulVec ((Real.sqrt (aval h i) : ℂ) • gcol h i)
        (star ((Real.sqrt (aval h i) : ℂ) • gcol h i))) =
      sqM R * cfc (fun t => f (dfun t) * t) (Amat P R) * sqM R := by
    rw [sq_cfc_sq (hP := h), ← sum_vecMulVec_col]
    refine sum_congr rfl fun i _ => ?_
    unfold gcol
    rw [star_smul, vecMulVec_smul, smul_vecMulVec, smul_smul, smul_smul]
    congr 1
    have ha := aval_nonneg h i
    simp only [RCLike.star_def, Complex.conj_ofReal]
    rw [mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt ha]
    push_cast; ring
  rw [key]
  have hsq : IsSA (sqM R) := isSA_cfc h.pd.isHermitian h.saR _
  have hA : IsSA (Amat P R) := isSA_mul (isSA_mul (isSA_cfc h.pd.isHermitian h.saR _) h.saP)
    (isSA_cfc h.pd.isHermitian h.saR _)
  exact isSA_mul (isSA_mul hsq (isSA_cfc (Amat_posSemidef h.psd R).isHermitian hA _)) hsq

/-- **The coordinates `(V, D)` of a pair**, in an eigenbasis of `D`. -/
noncomputable def coordOf (h : PairHyp P R) : Coord n (n × n) where
  v i := (Real.sqrt (aval h i) : ℂ) • gcol h i
  d i := dfun (aval h i)
  d_pos _ := dfun_pos _
  sa f := sa_fcalc h f

lemma coordOf_atom (h : PairHyp P R) (i : n × n) :
    (coordOf h).atom i =
      ((aval h i : ℝ) : ℂ) • vecMulVec (gcol h i)
        (star (gcol h i)) := by
  simp only [Coord.atom, coordOf]
  rw [star_smul, vecMulVec_smul, smul_vecMulVec, smul_smul]
  congr 1
  simp only [RCLike.star_def, Complex.conj_ofReal]
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (aval_nonneg h i)]

/-- **`V V^* = C_Φ`.** -/
theorem coordOf_phi (h : PairHyp P R) : (coordOf h).phi = P := by
  unfold Coord.phi
  simp_rw [coordOf_atom]
  unfold gcol
  rw [sum_vecMulVec_col, ← P_eq_G h.pd]

/-- **`V D V^* ⪯ C_R`.** -/
theorem coordOf_le (h : PairHyp P R) :
    (R - ∑ i, (((coordOf h).d i : ℝ) : ℂ) • (coordOf h).atom i).PosSemidef := by
  have hsum : ∑ i, (((coordOf h).d i : ℝ) : ℂ) • (coordOf h).atom i =
      Gmat h * diagonal (fun i => (((if 0 < aval h i then 1 else 0 : ℝ)) : ℂ)) *
        (Gmat h)ᴴ := by
    rw [← sum_vecMulVec_col]
    refine sum_congr rfl fun i _ => ?_
    rw [coordOf_atom, smul_smul, ← Complex.ofReal_mul]
    simp only [coordOf]
    rw [dfun_mul (aval_nonneg h i)]
    rfl
  rw [hsum]
  have hRG : R - Gmat h * diagonal (fun i => (((if 0 < aval h i then 1 else 0 : ℝ)) : ℂ)) *
      (Gmat h)ᴴ = Gmat h * (Gmat h)ᴴ - Gmat h * diagonal (fun i =>
        (((if 0 < aval h i then 1 else 0 : ℝ)) : ℂ)) * (Gmat h)ᴴ := by
    congr 1; exact R_eq_G h.pd
  rw [hRG]
  have : Gmat h * (Gmat h)ᴴ - Gmat h * diagonal (fun i =>
      (((if 0 < aval h i then 1 else 0 : ℝ)) : ℂ)) * (Gmat h)ᴴ =
      Gmat h * diagonal (fun i =>
        (((if 0 < aval h i then 0 else 1 : ℝ)) : ℂ)) * (Gmat h)ᴴ := by
    have hd : (1 : 𝓜 n) - diagonal (fun i => (((if 0 < aval h i then 1 else 0 : ℝ)) : ℂ)) =
        diagonal (fun i => (((if 0 < aval h i then 0 else 1 : ℝ)) : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [diagonal_apply_eq]
        by_cases hp : 0 < aval h i <;> simp [hp]
      · simp [hij]
    rw [← hd, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
  rw [this]
  refine PosSemidef.mul_mul_conjTranspose_same ?_ _
  refine posSemidef_diagonal_iff.mpr fun i => ?_
  split_ifs <;> simp

/-! ### `(eq:score)` -/

section EqScore

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- `W : E' → 𝓗` as a matrix. -/
def Wmat (y : Coord n κ) : Matrix (n × n) κ ℂ := Matrix.of fun h j => y.v j h

/-- The test vectors `(I ⊗ W)^* μ^* e_r`. -/
def testVec (y : Coord n κ) (r : n × n) : (n × n) × κ → ℂ :=
  ((1 : 𝓜 n) ⊗ₖ Wmat y)ᴴ *ᵥ (muRevᴴ *ᵥ Pi.single r 1)

/-- `D'^{-1}`. -/
noncomputable def dinv (y : Coord n κ) : Matrix κ κ ℂ :=
  diagonal fun j => (((y.d j)⁻¹ : ℝ) : ℂ)

/-- **The score through `(eq:score)`.** `u(x,y) = ℓ(𝓕(x,y))` with
`𝓕(x,y) = (I ⊗ W)[(C_Φ ⊗ I) : (C_R ⊗ D'^{-1})](I ⊗ W)^*` and
`ℓ(H) = (1/n) ∑_r ⟨μ^* e_r, H μ^* e_r⟩`. -/
noncomputable def uPar (P R : 𝓜 n) (y : Coord n κ) : ℝ :=
  ∑ r, (1 / (Fintype.card n : ℝ)) *
    par (P ⊗ₖ (1 : Matrix κ κ ℂ)) (R ⊗ₖ dinv y) (testVec y r)

/-- The product vector `u ⊗ w`. -/
def kvec (u : n × n → ℂ) (w : n × n → ℂ) : (n × n) × (n × n) → ℂ := fun x => u x.1 * w x.2

omit [DecidableEq n] [Fintype n] in
lemma kron_vecMulVec (u w : n × n → ℂ) :
    vecMulVec u (star u) ⊗ₖ vecMulVec w (star w) = vecMulVec (kvec u w) (star (kvec u w)) := by
  ext x y
  simp only [kroneckerMap_apply, vecMulVec_apply, kvec, Pi.star_apply, star_mul']
  ring

omit [DecidableEq n] in
lemma qf_vecMulVec {ι : Type*} [Fintype ι] (u z : ι → ℂ) :
    qf (vecMulVec u (star u)) z = Complex.normSq (star u ⬝ᵥ z) := by
  unfold qf
  have h1 : vecMulVec u (star u) *ᵥ z = (star u ⬝ᵥ z) • u := by
    ext i
    simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
      ]
    exact sum_congr rfl fun _ _ => by ring
  have h2 : star z ⬝ᵥ u = star (star u ⬝ᵥ z) := by
    rw [← star_dotProduct_star, star_star, dotProduct_comm]
  rw [h1, dotProduct_smul, h2, smul_eq_mul, RCLike.star_def, Complex.mul_conj,
    Complex.ofReal_re]

/-- `(G ⊗ 1)^*(1 ⊗ W)^* μ^* e_r` in coordinates: the pairing with `G e_i ⊗ w_j`. -/
lemma testVec_coord (h : PairHyp P R) (y : Coord n κ) (r : n × n) (i : n × n) (j : κ) :
    ((Gmat h ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ *ᵥ testVec y r) (i, j) =
      star (kvec (gcol h i) (y.v j)) ⬝ᵥ (muRevᴴ *ᵥ Pi.single r 1) := by
  unfold testVec
  rw [mulVec_mulVec, ← conjTranspose_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  simp only [mulVec, dotProduct, conjTranspose_apply, kroneckerMap_apply, kvec, gcol, Wmat,
    Pi.star_apply, star_mul', mulVec_single_one, col_apply, of_apply]

/-- The coefficient identity `a (1/d')/(a + 1/d') = (d/(d + d')) a` for `d = dfun a`. -/
lemma coeff_eq {a d' : ℝ} (ha : 0 ≤ a) (hd : 0 < d') :
    a * d'⁻¹ / (a + d'⁻¹) = dfun a / (dfun a + d') * a := by
  unfold dfun
  split_ifs with h
  · field_simp; ring
  · rw [le_antisymm (not_lt.mp h) ha]; simp

/-- **`(eq:score)` agrees with the joint functional calculus.** -/
theorem uPar_eq_sscore (h : PairHyp P R) (y : Coord n κ) :
    uPar P R y = (coordOf h).sscore y := by
  set K : Matrix ((n × n) × κ) ((n × n) × κ) ℂ := Gmat h ⊗ₖ (1 : Matrix κ κ ℂ)
  set Ki : Matrix ((n × n) × κ) ((n × n) × κ) ℂ := Ginv h ⊗ₖ (1 : Matrix κ κ ℂ)
  have hK1 : Ki * K = 1 := by
    simp only [Ki, K]
    rw [← mul_kronecker_mul, Ginv_mul_Gmat h.pd, Matrix.one_mul, one_kronecker_one]
  have hK2 : K * Ki = 1 := by
    simp only [Ki, K]
    rw [← mul_kronecker_mul, Gmat_mul_Ginv h.pd, Matrix.one_mul, one_kronecker_one]
  have eP : P ⊗ₖ (1 : Matrix κ κ ℂ) =
      K * diagonal (fun x : (n × n) × κ => ((aval h x.1 : ℝ) : ℂ)) * Kᴴ := by
    have hd : diagonal (fun x : (n × n) × κ => ((aval h x.1 : ℝ) : ℂ)) =
        diagonal (fun i => ((aval h i : ℝ) : ℂ)) ⊗ₖ (1 : Matrix κ κ ℂ) := by
      rw [← diagonal_one, diagonal_kronecker_diagonal]; simp
    simp only [K]
    rw [hd, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.mul_one, Matrix.mul_one, ← P_eq_G h.pd]
  have eR : R ⊗ₖ dinv y =
      K * diagonal (fun x : (n × n) × κ => (((y.d x.2)⁻¹ : ℝ) : ℂ)) * Kᴴ := by
    have hd : diagonal (fun x : (n × n) × κ => (((y.d x.2)⁻¹ : ℝ) : ℂ)) =
        (1 : 𝓜 n) ⊗ₖ dinv y := by
      unfold dinv
      rw [← diagonal_one, diagonal_kronecker_diagonal]; simp
    simp only [K]
    rw [hd, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.mul_one, Matrix.mul_one, Matrix.one_mul, ← R_eq_G h.pd]
  unfold uPar Coord.sscore
  simp_rw [eP, eR, par_congr K Ki _ _ hK1 hK2]
  have hpar : ∀ r, par (diagonal fun x : (n × n) × κ => ((aval h x.1 : ℝ) : ℂ))
      (diagonal fun x : (n × n) × κ => (((y.d x.2)⁻¹ : ℝ) : ℂ)) (Kᴴ *ᵥ testVec y r) =
      ∑ i, ∑ j, (coordOf h).d i / ((coordOf h).d i + y.d j) * aval h i *
        Complex.normSq (star (kvec (gcol h i) (y.v j)) ⬝ᵥ (muRevᴴ *ᵥ Pi.single r 1)) := by
    intro r
    rw [par_diagonal (fun x : (n × n) × κ => aval h x.1) (fun x : (n × n) × κ => (y.d x.2)⁻¹)
      (fun x => aval_nonneg h x.1) (fun x => inv_pos.mpr (y.d_pos x.2)), Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [testVec_coord, coeff_eq (aval_nonneg h i) (y.d_pos j)]
    rfl
  have hell : ∀ i j, ell ((coordOf h).atom i ⊗ₖ y.atom j) = ∑ r, 1 / (Fintype.card n : ℝ) *
      (aval h i * Complex.normSq (star (kvec (gcol h i) (y.v j)) ⬝ᵥ
        (muRevᴴ *ᵥ Pi.single r 1))) := by
    intro i j
    rw [ell_eq_sum_qf, coordOf_atom, smul_kronecker, Coord.atom, kron_vecMulVec]
    refine sum_congr rfl fun r _ => ?_
    rw [qf_smul, qf_vecMulVec]
  simp_rw [hpar, hell, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  refine sum_congr rfl fun r _ => ?_
  ring

end EqScore

/-! ### The concrete score on pairs, and minimax -/

section Minimax

/-- A pair `x = (C_Φ, C_R)` of the domain: `Φ` CP, self-adjoint and unital, `C_R ≻ 0` and `R`
self-adjoint. -/
def Valid (x : (𝓜 n) × (𝓜 n)) : Prop := PairHyp x.1 x.2 ∧ ofChoi x.1 1 = 1

open Classical in
/-- **The score** `u(z, x) = ℓ(𝓕(z, x))`, computed by `(eq:score)` from the raw pair `z` and the
coordinates of `x`. -/
noncomputable def score (z x : (𝓜 n) × (𝓜 n)) : ℝ :=
  if h : PairHyp x.1 x.2 then uPar z.1 z.2 (coordOf h) else 0

lemma score_eq {z x : (𝓜 n) × (𝓜 n)} (hz : PairHyp z.1 z.2) (hx : PairHyp x.1 x.2) :
    score z x = (coordOf hz).sscore (coordOf hx) := by
  simp only [score, hx, ↓reduceDIte]
  exact uPar_eq_sscore hz _

/-- **`u(x,y) + u(y,x) = 1`** on valid pairs. -/
theorem score_add_score [Nonempty n] {x y : (𝓜 n) × (𝓜 n)} (hx : Valid x) (hy : Valid y) :
    score x y + score y x = 1 := by
  rw [score_eq hx.1 hy.1, score_eq hy.1 hx.1]
  refine Coord.sscore_add_sscore _ _ ?_ ?_
  · rw [coordOf_phi]; exact hx.2
  · rw [coordOf_phi]; exact hy.2

lemma dinv_posSemidef {κ : Type*} [Fintype κ] [DecidableEq κ] (y : Coord n κ) :
    (dinv y).PosSemidef :=
  posSemidef_diagonal_iff.mpr fun j => by
    have := y.d_pos j
    exact_mod_cast (inv_pos.mpr this).le

lemma score_eq_sum {x : (𝓜 n) × (𝓜 n)} (hx : PairHyp x.1 x.2) (z : (𝓜 n) × (𝓜 n)) :
    score z x = ∑ r, (1 / (Fintype.card n : ℝ)) *
      par (z.1 ⊗ₖ (1 : Matrix (n × n) (n × n) ℂ)) (z.2 ⊗ₖ dinv (coordOf hx))
        (testVec (coordOf hx) r) := by
  simp only [score, hx, ↓reduceDIte]
  rfl

omit [Fintype n] [DecidableEq n] in
lemma kron_real_smul {κ : Type*} (a : ℝ) (M : 𝓜 n) (B : Matrix κ κ ℂ) :
    (a • M) ⊗ₖ B = (a : ℂ) • (M ⊗ₖ B) := by
  ext x y; simp [kroneckerMap_apply, mul_assoc]

/-- **Concavity of `u(·, x)`.** -/
theorem score_concaveOn {X : Set ((𝓜 n) × (𝓜 n))} (hconv : Convex ℝ X) (hX : ∀ z ∈ X, Valid z)
    {x : (𝓜 n) × (𝓜 n)} (hx : PairHyp x.1 x.2) : ConcaveOn ℝ X (fun z => score z x) := by
  have hA : IsAffineOn X fun z : (𝓜 n) × (𝓜 n) => z.1 ⊗ₖ (1 : Matrix (n × n) (n × n) ℂ) := by
    intro p _ q _ a b _ _ _
    simp only [Prod.fst_add, Prod.smul_fst, add_kronecker, kron_real_smul]
  have hB : IsAffineOn X fun z : (𝓜 n) × (𝓜 n) => z.2 ⊗ₖ dinv (coordOf hx) := by
    intro p _ q _ a b _ _ _
    simp only [Prod.snd_add, Prod.smul_snd, add_kronecker, kron_real_smul]
  have := score_concave hconv hA hB
    (fun z hz => (hX z hz).1.psd.kronecker PosSemidef.one)
    (fun z hz => (hX z hz).1.pd.posSemidef.kronecker (dinv_posSemidef _))
    (fun _ => 1 / (Fintype.card n : ℝ)) (fun _ => by positivity) (testVec (coordOf hx))
  exact this.congr fun z _ => (score_eq_sum hx z).symm

omit [Fintype n] [DecidableEq n] in
lemma continuous_kron_left {κ : Type*} (B : Matrix κ κ ℂ) (f : (𝓜 n) × (𝓜 n) → 𝓜 n)
    (hf : Continuous f) : Continuous fun z => f z ⊗ₖ B := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [kroneckerMap_apply]
  exact (((continuous_apply b.1).comp (continuous_apply a.1)).comp hf).mul continuous_const

/-- **Upper semicontinuity of `u(·, x)`.** -/
theorem score_uscOn {X : Set ((𝓜 n) × (𝓜 n))} (hX : ∀ z ∈ X, Valid z) {x : (𝓜 n) × (𝓜 n)}
    (hx : PairHyp x.1 x.2) : UpperSemicontinuousOn (fun z => score z x) X := by
  have := score_usc (X := X) (continuous_kron_left 1 _ continuous_fst)
    (continuous_kron_left (dinv (coordOf hx)) _ continuous_snd)
    (fun z hz => (hX z hz).1.psd.kronecker PosSemidef.one)
    (fun z hz => (hX z hz).1.pd.posSemidef.kronecker (dinv_posSemidef _))
    (fun _ => 1 / (Fintype.card n : ℝ)) (fun _ => by positivity) (testVec (coordOf hx))
  have heq : (fun z => score z x) = fun z => ∑ r, (1 / (Fintype.card n : ℝ)) *
      par (z.1 ⊗ₖ (1 : Matrix (n × n) (n × n) ℂ)) (z.2 ⊗ₖ dinv (coordOf hx))
        (testVec (coordOf hx) r) := funext (score_eq_sum hx)
  rw [heq]
  exact this

/-- **Minimax (Section 2.1).** On a nonempty compact convex set of valid pairs there is a pair
`x` with `u(z, x) ≤ 1/2` for every `z`. -/
theorem exists_minimax_pair [Nonempty n] {X : Set ((𝓜 n) × (𝓜 n))} (hne : X.Nonempty)
    (hconv : Convex ℝ X) (hcomp : IsCompact X) (hX : ∀ z ∈ X, Valid z) :
    ∃ x ∈ X, ∀ z ∈ X, score z x ≤ 1 / 2 :=
  minimax_of_antisymm hne hconv hcomp score
    (fun x hx y hy => score_add_score (hX x hx) (hX y hy))
    (fun x hx => score_uscOn hX (hX x hx).1)
    (fun x hx => score_concaveOn hconv hX (hX x hx).1)

end Minimax

end Papers.LowTotalDegree.ChoiMap
