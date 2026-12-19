module

public import Papers.LowTotalDegree.GameBridge
public import Papers.LowTotalDegree.Dilation
public import Papers.LowTotalDegree.Round
import Mathlib.Tactic

/-!
# Matrix coordinates for a pure bipartite strategy

Vectorizing a rectangular coefficient matrix sends local operators to left and transposed right
multiplication. The bridge retains the original local spaces and the original outcome labels.
-/

@[expose] public section

namespace Papers.LowTotalDegree.StrategyMatrix

open Matrix Finset Cslib.Quantum Cslib.PCP
open Papers.LowTotalDegree.Dilation
open scoped Kronecker MatrixOrder ComplexOrder

variable {ι κ A B : Type} [Fintype ι] [Fintype κ]

/-- Coefficients of a bipartite state in the original local bases. -/
noncomputable def coeff (ψ : EuclideanSpace ℂ (ι × κ)) : Matrix ι κ ℂ :=
  Matrix.of fun i j => ψ.ofLp (i,j)

omit [Fintype ι] [Fintype κ] in
@[simp] theorem coeff_apply (ψ : EuclideanSpace ℂ (ι × κ)) (i : ι) (j : κ) :
    coeff ψ i j = ψ.ofLp (i,j) := rfl

@[simp] theorem hs_coeff (ψ : EuclideanSpace ℂ (ι × κ)) : hs (coeff ψ) = ψ := rfl

@[simp] theorem coeff_hs (Z : Matrix ι κ ℂ) : coeff (hs Z) = Z := rfl

/-- The tensor product acts as left and transposed right multiplication on coefficients. -/
theorem kronecker_mulVec_coeff (Z : Matrix ι κ ℂ) (M : Matrix ι ι ℂ) (N : Matrix κ κ ℂ)
    (i : ι) (j : κ) :
    ((M ⊗ₖ N) *ᵥ (hs Z).ofLp) (i,j) = (M * Z * Nᵀ) i j := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply, hs,
    WithLp.ofLp_toLp, Matrix.mul_apply, transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- Vector inner products are the Hilbert–Schmidt trace pairing. -/
theorem trace_conjTranspose_mul_eq_dot (Z W : Matrix ι κ ℂ) :
    (Zᴴ * W).trace = star (hs Z).ofLp ⬝ᵥ (hs W).ofLp := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct,
    Fintype.sum_prod_type, Pi.star_apply, hs, WithLp.ofLp_toLp]
  rw [Finset.sum_comm]

section Probabilities

variable [DecidableEq ι] [DecidableEq κ] [Fintype A] [Fintype B]

/-- The cslib outcome probability as a rectangular coefficient-matrix trace. -/
theorem prob_trace (ψ : EuclideanSpace ℂ (ι × κ)) (M : POVM A ι) (N : POVM B κ)
    (a : A) (b : B) :
    (M.kronecker N).prob ψ (a,b) =
      ((coeff ψ)ᴴ * (M.effect a * coeff ψ * (N.effect b)ᵀ)).trace.re := by
  rw [trace_conjTranspose_mul_eq_dot]
  unfold POVM.prob
  rw [hs_coeff]
  congr 2
  ext ⟨i,j⟩
  exact kronecker_mulVec_coeff (coeff ψ) (M.effect a) (N.effect b) i j

open scoped Classical in
/-- A test event is the sum of its matrix probabilities, without any change to the labels. -/
theorem pr_trace (ψ : EuclideanSpace ℂ (ι × κ)) (M : POVM A ι) (N : POVM B κ)
    (bad : A → B → Prop) :
    EndToEnd.pr ψ M N bad =
      ∑ a, ∑ b, if bad a b then
        ((coeff ψ)ᴴ * (M.effect a * coeff ψ * (N.effect b)ᵀ)).trace.re else 0 := by
  classical
  simp only [EndToEnd.pr, prob_trace]

/-- On a pair of projective effects the probability is a squared Hilbert–Schmidt norm. -/
theorem prob_hs_sq (ψ : EuclideanSpace ℂ (ι × κ)) (M : POVM A ι) (N : POVM B κ)
    (a : A) (b : B) (ha : M.effect a * M.effect a = M.effect a)
    (hb : N.effect b * N.effect b = N.effect b) :
    (M.kronecker N).prob ψ (a,b) =
      ‖hs (M.effect a * coeff ψ * (N.effect b)ᵀ)‖ ^ 2 := by
  let Z := coeff ψ
  let E := M.effect a
  let F := (N.effect b)ᵀ
  have hE : Eᴴ = E := (M.posSemidef a).isHermitian.eq
  have hF : Fᴴ = F := (N.posSemidef b).transpose.isHermitian.eq
  have hF2 : F * F = F := by
    dsimp [F]
    rw [← Matrix.transpose_mul, hb]
  rw [prob_trace, hs_norm_sq]
  change (Zᴴ * (E * Z * F)).trace.re = ((E * Z * F)ᴴ * (E * Z * F)).trace.re
  have hprod : (E * Z * F)ᴴ * (E * Z * F) = F * (Zᴴ * (E * Z)) * F := by
    simp only [conjTranspose_mul, hE, hF, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc E E, ha]
  rw [hprod, Matrix.mul_assoc (F : Matrix κ κ ℂ), trace_mul_comm F,
    Matrix.mul_assoc (Zᴴ * (E * Z)), hF2,
    ← Matrix.mul_assoc Zᴴ]

end Probabilities

section Embeddings

variable {n : Type} [Fintype n] [DecidableEq n] [DecidableEq ι] [DecidableEq κ]

/-- Inclusion of a finite coordinate system into a larger coordinate system. -/
def basisEmbed (e : ι → n) : Matrix n ι ℂ := Matrix.of fun i j => if i = e j then 1 else 0

omit [Fintype ι] in
lemma basisEmbed_isometry {e : ι → n} (he : Function.Injective e) :
    (basisEmbed e)ᴴ * basisEmbed e = 1 := by
  classical
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e i)]
  · simp [basisEmbed, conjTranspose_apply, Matrix.one_apply, he.eq_iff]
  · intro k _ hk
    simp [basisEmbed, Matrix.conjTranspose_apply, hk]
  · simp

omit [DecidableEq n] in
/-- Extending both coordinates by isometries preserves the full Schmidt weight. -/
lemma hs_isometric {m : Type} [Fintype m] (U : Matrix n ι ℂ) (V : Matrix m κ ℂ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (Z : Matrix ι κ ℂ) :
    ‖hs (U * Z * Vᴴ)‖ ^ 2 = ‖hs Z‖ ^ 2 := by
  rw [Matrix.mul_assoc, hs_mul_left hU, hs_norm_sq, hs_norm_sq,
    conjTranspose_mul, conjTranspose_conjTranspose,
    show V * Zᴴ * (Z * Vᴴ) = V * (Zᴴ * Z * Vᴴ) by simp only [Matrix.mul_assoc],
    trace_mul_comm, Matrix.mul_assoc, hV, Matrix.mul_one]

/-- A rectangular pure vector has PSD coefficients after zero padding and a left polar
rotation. Both input systems remain available as isometric subspaces. -/
theorem exists_positive_coeff (Z : Matrix ι κ ℂ) :
    ∃ (X : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) (U : Matrix (ι ⊕ κ) ι ℂ)
      (V : Matrix (ι ⊕ κ) κ ℂ),
      X.PosSemidef ∧ Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧ X = U * Z * Vᴴ := by
  let J : Matrix (ι ⊕ κ) ι ℂ := basisEmbed Sum.inl
  let K : Matrix (ι ⊕ κ) κ ℂ := basisEmbed Sum.inr
  have hJ : Jᴴ * J = 1 := basisEmbed_isometry Sum.inl_injective
  have hK : Kᴴ * K = 1 := basisEmbed_isometry Sum.inr_injective
  obtain ⟨L, hL, hp⟩ := Matrix.exists_unitary_mul_abs_eq (J * Z * Kᴴ)
  have hL₁ : Lᴴ * L = 1 := mem_unitaryGroup_iff'.mp hL
  have hL₂ : L * Lᴴ = 1 := mem_unitaryGroup_iff.mp hL
  refine ⟨CFC.abs (J * Z * Kᴴ), Lᴴ * J, K, (CFC.abs_nonneg _).posSemidef, ?_, hK, ?_⟩
  · rw [conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc, ← Matrix.mul_assoc L Lᴴ, hL₂, Matrix.one_mul, hJ]
  · calc CFC.abs (J * Z * Kᴴ) = Lᴴ * (L * CFC.abs (J * Z * Kᴴ)) := by
          rw [← Matrix.mul_assoc, hL₁, Matrix.one_mul]
      _ = (Lᴴ * J) * Z * Kᴴ := by rw [hp]; simp only [Matrix.mul_assoc]

/-- Compress a POVM along an isometric inclusion. -/
def compressPOVM [Fintype A] (U : Matrix n ι ℂ) (hU : Uᴴ * U = 1) (E : POVM A n) :
    POVM A ι where
  effect a := Uᴴ * E.effect a * U
  posSemidef a := (E.posSemidef a).conjTranspose_mul_mul_same U
  sum_effect := by
    calc ∑ a, Uᴴ * E.effect a * U = Uᴴ * (∑ a, E.effect a) * U := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
      _ = 1 := by rw [E.sum_effect, Matrix.mul_one, hU]

omit [DecidableEq ι] [DecidableEq n] in
lemma compress_mul (U : Matrix n ι ℂ) (M : Matrix ι ι ℂ) (D : Matrix n n ℂ) :
    Uᴴ * (U * M * Uᴴ + D) * U =
      (Uᴴ * U) * M * (Uᴴ * U) + Uᴴ * D * U := by
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

/-- Extend an input POVM by a fixed outcome on the orthogonal complement. -/
def extendPOVM [Fintype A] [DecidableEq A] (U : Matrix n ι ℂ) (hU : Uᴴ * U = 1)
    (M : POVM A ι) (a₀ : A) : POVM A n where
  effect a := U * M.effect a * Uᴴ + if a = a₀ then 1 - U * Uᴴ else 0
  posSemidef a := ((M.posSemidef a).mul_mul_conjTranspose_same U).add (by
    split_ifs
    · exact (Round.isProj_of_isometry hU).one_sub.posSemidef
    · exact PosSemidef.zero)
  sum_effect := by
    rw [Finset.sum_add_distrib, ← Matrix.sum_mul, ← Matrix.mul_sum, M.sum_effect, Matrix.mul_one]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    abel

@[simp] theorem compress_extend [Fintype A] [DecidableEq A] (U : Matrix n ι ℂ) (hU : Uᴴ * U = 1)
    (M : POVM A ι) (a₀ : A) : compressPOVM U hU (extendPOVM U hU M a₀) = M := by
  apply POVM.ext
  intro a
  change Uᴴ * (U * M.effect a * Uᴴ + (if a = a₀ then 1 - U * Uᴴ else 0)) * U = M.effect a
  rw [compress_mul, hU, Matrix.one_mul, Matrix.mul_one]
  split_ifs
  · rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul,
      sub_self, Matrix.zero_mul, add_zero]
  · rw [Matrix.mul_zero, Matrix.zero_mul, add_zero]

/-- In matrix conventions Bob's physical operators are transposed. -/
def transposePOVM [Fintype A] (M : POVM A ι) : POVM A ι where
  effect a := (M.effect a)ᵀ
  posSemidef a := (M.posSemidef a).transpose
  sum_effect := by rw [← Matrix.transpose_sum, M.sum_effect, Matrix.transpose_one]

omit [DecidableEq n] [DecidableEq ι] [DecidableEq κ] in
/-- Matrix probabilities are invariant under local isometric lifts, with the right-hand
operator in the transposed convention. This also holds for arbitrary effects chosen on the
enlargements: only their compressions matter. -/
theorem trace_isometric {m : Type} [Fintype m]
    (Z : Matrix ι κ ℂ) (U : Matrix n ι ℂ) (V : Matrix m κ ℂ)
    (E : Matrix n n ℂ) (F : Matrix m m ℂ) :
    ((U * Z * Vᴴ)ᴴ * (E * (U * Z * Vᴴ) * F)).trace =
      (Zᴴ * ((Uᴴ * E * U) * Z * (Vᴴ * F * V))).trace := by
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_assoc V, trace_mul_comm V]
  simp only [Matrix.mul_assoc]

/-- Isometric lifts preserve joint events if the local measurements are compressed. The
right old and new physical measurements are recovered by transposing their matrix effects. -/
theorem pr_isometric {m : Type} [Fintype m] [DecidableEq m] [Fintype A] [Fintype B]
    (ψ : EuclideanSpace ℂ (ι × κ)) (U : Matrix n ι ℂ) (V : Matrix m κ ℂ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (M : POVM A n) (N : POVM B m)
    (bad : A → B → Prop) :
    EndToEnd.pr (hs (U * coeff ψ * Vᴴ)) M (transposePOVM N) bad =
      EndToEnd.pr ψ (compressPOVM U hU M) (transposePOVM (compressPOVM V hV N)) bad := by
  classical
  unfold EndToEnd.pr
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · rw [prob_trace, prob_trace, coeff_hs]
    change ((U * coeff ψ * Vᴴ)ᴴ * (M.effect a * (U * coeff ψ * Vᴴ) * (N.effect b)ᵀᵀ)).trace.re =
      ((coeff ψ)ᴴ * ((Uᴴ * M.effect a * U) * coeff ψ *
        (Vᴴ * N.effect b * V)ᵀᵀ)).trace.re
    rw [Matrix.transpose_transpose, Matrix.transpose_transpose, trace_isometric]
  · rfl

end Embeddings

section PositiveModel

variable [DecidableEq ι] [DecidableEq κ]

/-- Positive square coordinates for the shared state, retaining the original local spaces.
Bob's embedding acts on the transposed matrix convention. -/
structure PositiveModel (ψ : EuclideanSpace ℂ (ι × κ)) where
  X : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ
  U : Matrix (ι ⊕ κ) ι ℂ
  V : Matrix (ι ⊕ κ) κ ℂ
  pos : X.PosSemidef
  Uiso : Uᴴ * U = 1
  Viso : Vᴴ * V = 1
  coeff_eq : X = U * coeff ψ * Vᴴ

/-- Passing to positive square coefficients does not require any rank hypothesis. -/
noncomputable def positiveModel (ψ : EuclideanSpace ℂ (ι × κ)) : PositiveModel ψ :=
  let h := exists_positive_coeff (coeff ψ)
  ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
    h.choose_spec.choose_spec.choose_spec.1,
    h.choose_spec.choose_spec.choose_spec.2.1, h.choose_spec.choose_spec.choose_spec.2.2.1,
    h.choose_spec.choose_spec.choose_spec.2.2.2⟩

namespace PositiveModel

variable {ψ : EuclideanSpace ℂ (ι × κ)} (S : PositiveModel ψ)

lemma trace_sq : (S.X * S.X).trace.re = ‖ψ‖ ^ 2 := by
  have htr := hs_norm_sq S.X
  rw [S.pos.isHermitian.eq] at htr
  rw [← htr]
  rw [S.coeff_eq, hs_isometric S.U S.V S.Uiso S.Viso, hs_coeff]

lemma trace_sq_one (hψ : ‖ψ‖ = 1) : (S.X * S.X).trace = 1 := by
  have h := S.trace_sq
  rw [hψ, one_pow] at h
  have hp : (S.X * S.X).PosSemidef := by
    simpa only [S.pos.isHermitian.eq] using posSemidef_conjTranspose_mul_self S.X
  refine Complex.ext (by simpa using h) ?_
  simpa only [Complex.one_im] using (Complex.nonneg_iff.mp hp.trace_nonneg).2.symm

variable [Fintype A] [Fintype B]

/-- Any lifted effects give exactly the original probabilities of their compressed effects.
The right POVM is transposed when it is mapped back to the physical space. -/
theorem prob_compress (M : POVM A (ι ⊕ κ)) (N : POVM B (ι ⊕ κ)) (a : A) (b : B) :
    ((compressPOVM S.U S.Uiso M).kronecker
      (transposePOVM (compressPOVM S.V S.Viso N))).prob ψ (a,b) =
      (M.effect a * S.X * N.effect b * S.X).trace.re := by
  rw [prob_trace]
  change
    ((coeff ψ)ᴴ * ((S.Uᴴ * M.effect a * S.U) * coeff ψ *
      (S.Vᴴ * N.effect b * S.V)ᵀᵀ)).trace.re = _
  rw [Matrix.transpose_transpose, ← trace_isometric, ← S.coeff_eq,
    S.pos.isHermitian.eq, trace_mul_comm S.X]

/-- In particular, extension of an original strategy preserves each probability. -/
theorem prob_extend [DecidableEq A] [DecidableEq B] (M : POVM A ι) (N : POVM B κ)
    (a₀ a : A) (b₀ b : B) :
    (M.kronecker N).prob ψ (a,b) =
      ((extendPOVM S.U S.Uiso M a₀).effect a * S.X *
        (extendPOVM S.V S.Viso (transposePOVM N) b₀).effect b * S.X).trace.re := by
  rw [← S.prob_compress, compress_extend, compress_extend]
  have hNN : transposePOVM (transposePOVM N) = N :=
    POVM.ext fun b => Matrix.transpose_transpose (N.effect b)
  rw [hNN]

end PositiveModel

/-- Probability of measuring two POVMs on the tracial vector I / √D. -/
theorem prob_maxEntangled [Nonempty ι] [Fintype A] [Fintype B]
    (M : POVM A ι) (N : POVM B ι) (a : A) (b : B) :
    (M.kronecker N).prob
      (hs ((((√(Fintype.card ι : ℝ))⁻¹ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ))) (a,b) =
      (M.effect a * (N.effect b)ᵀ).trace.re / Fintype.card ι := by
  rw [prob_trace, coeff_hs, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, conjTranspose_smul,
    conjTranspose_one, Matrix.smul_mul, Matrix.one_mul, trace_smul, trace_smul,
    Complex.star_def, Complex.conj_ofReal, smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul]
  have hD : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [← mul_assoc, ← pow_two, inv_pow, Real.sq_sqrt hD.le, div_eq_mul_inv, mul_comm]

end PositiveModel

end Papers.LowTotalDegree.StrategyMatrix
