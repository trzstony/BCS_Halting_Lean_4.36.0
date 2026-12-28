import NativeRevisionConsequencesTraceCore
import NativeRevisionConsequencesTraceState

/-! Matrix trilinear comparison, for arbitrary contractions rather than
Hermitian reflections. The affine comparison weights are the original
game weights; Fourier coefficients retain multiplication order. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
namespace HaltingLCS.NativeRevisionConsequencesTrace
open Classical Matrix QuantumParallelRepetition
open Papers.LowTotalDegree.BCSHalting
open NativeRevisionConsequencesTraceCore TraceCharacter
open NativeRevisionConsequencesTraceState
open scoped BigOperators ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator

noncomputable section
variable {F I J X Y N : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
  [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
  [Fintype N] [Nonempty N]
local notation "Mat" => Matrix N N ℂ

private theorem normTrace_mono {A B : Mat} (h : A ≤ B) :
    normTrace A ≤ normTrace B := by
  have hp := Matrix.le_iff.mp h
  have ht := (Complex.nonneg_iff.mp hp.trace_nonneg).1
  simp only [Matrix.trace_sub,Complex.sub_re,sub_nonneg] at ht
  rw [normTrace_apply,normTrace_apply]
  exact div_le_div_of_nonneg_right ht (by positivity)

private theorem coeff_transpose (f : (I → F) → Mat) (a : I→F) :
    (coeff f a)ᵀ = coeff (fun x => (f x)ᵀ) a := by
  simp only [coeff,Matrix.transpose_smul,Matrix.transpose_sum]

private theorem coeff_adj (f : (I → F) → Mat) (a : I→F) :
    (coeff f a)ᴴ = coeff (fun x => (f x)ᴴ) a :=
  star_coeff f a

/-- The normalized single-register Fourier Gram overlap is the positive
part of a bona fide two-register strategy in the affine original game. -/
theorem contraction_fourier_graph_mass
    (G : Game X Y (I → F) (J → F))
    (f : X → Y → (I → F) → (J → F))
    (hG : ∀ x y a b, G.predicate x y a b = true ↔ b = f x y a)
    (D : X → (I → F) → Mat) (V : Y → (J → F) → Mat)
    (hD : ∀ x a, ‖D x a‖ ≤ 1) (hV : ∀ y b, ‖V y b‖ ≤ 1) :
    (∑ x, ∑ y, G.questionWeight x y * ∑ a,
      normTrace (((coeff (D x) a)ᴴ * coeff (D x) a) *
        (coeff (V y) (f x y a) * (coeff (V y) (f x y a))ᴴ))) ≤ entangledValue G := by
  let A (x : X) (a : I → F) : Mat := ((D x a)ᴴ)ᵀ
  let B (y : Y) (b : J → F) : Mat := (V y b)ᴴ
  let ρ : DensityMatrix (N × N) := ⟨maxDensity N,maxDensity_psd,maxDensity_trace⟩
  have hA (x : X) (a : I → F) : star (A x a) * A x a ≤ 1 :=
    Gram_transpose_le _ (contraction_gram _ (hD x a))
  have hB (y : Y) (b : J → F) : star (B y b) * B y b ≤ 1 := by
    simpa only [B,star_eq_conjTranspose,conjTranspose_conjTranspose] using
      contraction_gram_right _ (hV y b)
  have hAA (x : X) (a : I → F) :
      star (coeff (A x) a) * coeff (A x) a =
        (((coeff (D x) a)ᴴ) * coeff (D x) a)ᵀ := by
    have he : coeff (A x) a = ((coeff (D x) a)ᴴ)ᵀ := by
      calc
        coeff (A x) a = (coeff (fun z => (D x z)ᴴ) a)ᵀ :=
          (coeff_transpose (fun z => (D x z)ᴴ) a).symm
        _ = ((coeff (D x) a)ᴴ)ᵀ := by rw [← coeff_adj]
    rw [he,star_eq_conjTranspose,Gram_transpose_eq]
  have hBB (y : Y) (b : J → F) :
      star (coeff (B y) b) * coeff (B y) b =
        coeff (V y) b * (coeff (V y) b)ᴴ := by
    rw [show coeff (B y) b = (coeff (V y) b)ᴴ from (coeff_adj (V y) b).symm,
      star_eq_conjTranspose,conjTranspose_conjTranspose]
  have h := fourier_graph_mass_le_value G ρ f hG A B hA hB
  simp only [hAA,hBB] at h
  refine le_trans ?_ h
  apply le_of_eq
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => congrArg
    (G.questionWeight x y * ·) (Finset.sum_congr rfl fun a _ => ?_)
  rw [show ρ.matrix = maxDensity N from rfl, Matrix.trace_mul_comm, maxDensity_pairTrace]

private theorem adj_fourier_energy (U : (I → F) → Mat) (hU : ∀ a, ‖U a‖ ≤ 1) :
    (∑ a, normTrace (coeff U a * (coeff U a)ᴴ)) ≤ 1 := by
  have h := sum_fourierEffects_le_one (fun a => (U a)ᴴ) (fun a => by
    simpa only [star_eq_conjTranspose,conjTranspose_conjTranspose] using
      contraction_gram_right _ (hU a))
  have hs : (∑ a, coeff U a * (coeff U a)ᴴ) ≤ 1 := by
    simpa only [← coeff_adj,star_eq_conjTranspose,conjTranspose_conjTranspose] using h
  have ht := normTrace_mono hs
  simpa only [map_sum,normTrace_one] using ht

/-- Weighted ordered trilinear Fourier expression has absolute real trace
at most the square root of entangled value. No matrix family is assumed
Hermitian or commuting. -/
theorem real_fourier_trace_bound
    (G : Game X Y (I → F) (J → F))
    (f : X → Y → (I → F) → (J → F))
    (hG : ∀ x y a b, G.predicate x y a b = true ↔ b = f x y a)
    (U D : X → (I → F) → Mat) (V : Y → (J → F) → Mat)
    (hU : ∀ x a, ‖U x a‖ ≤ 1) (hD : ∀ x a, ‖D x a‖ ≤ 1)
    (hV : ∀ y b, ‖V y b‖ ≤ 1) :
    |∑ x, ∑ y, G.questionWeight x y * ∑ a,
      normTrace (coeff (U x) a * (coeff (D x) a * coeff (V y) (f x y a)))| ≤
        √(entangledValue G) := by
  let p (xy : X × Y) := G.questionWeight xy.1 xy.2
  let U' (xy : X × Y) (a : I → F) := (coeff (U xy.1) a)ᴴ
  let V' (xy : X × Y) (a : I → F) := coeff (D xy.1) a * coeff (V xy.2) (f xy.1 xy.2 a)
  have h1 : (∑ xy, p xy * ∑ a, normTrace ((U' xy a)ᴴ * U' xy a)) ≤ 1 := by
    simp only [Fintype.sum_prod_type, p,U',conjTranspose_conjTranspose]
    calc
      _ ≤ ∑ x, ∑ y, G.questionWeight x y * 1 := by
        exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (adj_fourier_energy _ (hU x)) (G.weight_nonneg x y)
      _ = 1 := by simpa only [mul_one] using G.weight_normalized
  have h2 : (∑ xy, p xy * ∑ a, normTrace ((V' xy a)ᴴ * V' xy a)) ≤
      entangledValue G := by
    simp only [Fintype.sum_prod_type,p,V',normTrace_apply,trace_cyclic_gram]
    simpa only [normTrace_apply] using contraction_fourier_graph_mass G f hG D V hD hV
  have h := abs_weighted_normTrace_cauchy p (fun xy => G.weight_nonneg xy.1 xy.2) U' V'
  have hh := h.trans (show _ ≤ √(entangledValue G) by
    simpa only [Real.sqrt_one,one_mul] using
      mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _)
        (by norm_num : (0 : ℝ) ≤ √1))
  simpa only [Fintype.sum_prod_type,p,U',V',conjTranspose_conjTranspose] using hh

/-- Ordered affine Fourier matrix average, with real original question
law and no normalization change. -/
def fourierMatrix
    (G : Game X Y (I → F) (J → F))
    (f : X → Y → (I → F) → (J → F))
    (U D : X → (I → F) → Mat) (V : Y → (J → F) → Mat) : Mat :=
  ∑ x, ∑ y, G.questionWeight x y •
    ∑ a, coeff (U x) a * (coeff (D x) a * coeff (V y) (f x y a))

private theorem coeff_phase (u : ℂ) (U : (I → F) → Mat) (a : I → F) :
    coeff (fun x => u • U x) a = u • coeff U a := by
  simp only [coeff,Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [smul_comm (vectorSign a x) u, smul_comm ((Fintype.card (I → F) : ℝ)⁻¹) u]

private theorem fourierMatrix_phase
    (G : Game X Y (I → F) (J → F))
    (f : X → Y → (I → F) → (J → F))
    (U D : X → (I → F) → Mat) (V : Y → (J → F) → Mat) (u : ℂ) :
    fourierMatrix G f (fun x a => u • U x a) D V = u • fourierMatrix G f U D V := by
  simp only [fourierMatrix,coeff_phase,smul_mul_assoc,Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun a _ => ?_
  rw [smul_comm (G.questionWeight x y) u]

/-- Actual complex normalized trace modulus: phase rotation transfers the
uniform real-part bound to arbitrary complex contracts. -/
theorem complex_fourier_trace_bound
    (G : Game X Y (I → F) (J → F))
    (f : X → Y → (I → F) → (J → F))
    (hG : ∀ x y a b, G.predicate x y a b = true ↔ b = f x y a)
    (U D : X → (I → F) → Mat) (V : Y → (J → F) → Mat)
    (hU : ∀ x a, ‖U x a‖ ≤ 1) (hD : ∀ x a, ‖D x a‖ ≤ 1)
    (hV : ∀ y b, ‖V y b‖ ≤ 1) :
    ‖(fourierMatrix G f U D V).trace / (Fintype.card N : ℂ)‖ ≤
      √(entangledValue G) := by
  apply complex_norm_le_of_phase
  intro u hu
  have hu' (x : X) (a : I → F) : ‖u • U x a‖ ≤ 1 := by
    simpa only [norm_smul,hu,one_mul] using hU x a
  have h := real_fourier_trace_bound G f hG (fun x a => u • U x a) D V hu' hD hV
  have h' : |normTrace (fourierMatrix G f (fun x a => u • U x a) D V)| ≤
      √(entangledValue G) := by
    simpa only [fourierMatrix,map_sum,map_smul,smul_eq_mul] using h
  rw [fourierMatrix_phase,normTrace_apply,Matrix.trace_smul,smul_eq_mul] at h'
  rwa [← mul_div_assoc, Complex.div_natCast_re] 

/-- The literal shifted masks used in the comparison list before rational
ticket duplication: exactly independent uniform masks and affine sign.
This identity needs no commutation of the three factors. -/
theorem comparison_rows_fourier
    (G : Game X Y (I → F) (J → F)) (L : X → Y → Matrix J I F)
    (c : X → Y → J → F)
    (U D : X → (I → F) → Mat) (V : Y → (J → F) → Mat) :
    (∑ x, ∑ y, G.questionWeight x y •
      (((Fintype.card (J → F) : ℝ)⁻¹) • ∑ s,
        vectorSign (c x y) s •
          ((((Fintype.card (I → F) : ℝ)⁻¹) • ∑ a,
             U x a * D x (a + (L x y).transpose.mulVec s)) * V y s))) =
      fourierMatrix G (fun x y a => (L x y).mulVec a + c x y) U D V := by
  unfold fourierMatrix
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  congr 1
  simpa only [one_smul,mul_assoc] using
    comparison_mask_identity (U x) (D x) (V y) (L x y) (c x y) (1:F)

/-- Analytic trilinear gap for the actual affine mask equations at a common
width. This remains separate from the variable-width restriction and the
rational occurrence-list emission bridges. -/
theorem comparison_rows_trace_bound
    (G : Game X Y (I → F) (J → F)) (L : X → Y → Matrix J I F)
    (c : X → Y → J → F)
    (hG : ∀ x y a b, G.predicate x y a b = true ↔ b = (L x y).mulVec a + c x y)
    (U D : X → (I → F) → Mat) (V : Y → (J → F) → Mat)
    (hU : ∀ x a, ‖U x a‖ ≤ 1) (hD : ∀ x a, ‖D x a‖ ≤ 1)
    (hV : ∀ y b, ‖V y b‖ ≤ 1) :
    ‖(∑ x, ∑ y, G.questionWeight x y •
      (((Fintype.card (J → F) : ℝ)⁻¹) • ∑ s,
        vectorSign (c x y) s •
          ((((Fintype.card (I → F) : ℝ)⁻¹) • ∑ a,
             U x a * D x (a + (L x y).transpose.mulVec s)) * V y s))).trace /
        (Fintype.card N : ℂ)‖ ≤ √(entangledValue G) := by
  rw [comparison_rows_fourier]
  exact complex_fourier_trace_bound G _ hG U D V hU hD hV

end
end HaltingLCS.NativeRevisionConsequencesTrace

#print axioms HaltingLCS.NativeRevisionConsequencesTrace.real_fourier_trace_bound

#print axioms HaltingLCS.NativeRevisionConsequencesTrace.comparison_rows_trace_bound
