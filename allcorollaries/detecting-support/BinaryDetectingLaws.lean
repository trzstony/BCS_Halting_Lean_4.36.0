import Papers.LowTotalDegree.BCSHalting.TraceVectorFourier
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic

/-! Halting-LCS §4: finite seed laws for the actual coefficient sampler. -/

noncomputable section

namespace HaltingLCS.DetectingSupport

open Papers.LowTotalDegree.BCSHalting.TraceCharacter
open Finset Polynomial
open scoped BigOperators

/-- A law is represented by the pushforward of the uniform seed.
Repeated seeds giving the same output contribute their full mass. -/
def Detecting {Ω V : Type*} [Fintype Ω] [AddCommGroup V] [Module (ZMod 2) V]
    (p : ℝ) (sample : Ω → V) : Prop :=
  ∀ L : V →ₗ[ZMod 2] ZMod 2, L ≠ 0 →
    p ≤ 𝔼 ω, if L (sample ω) = 1 then (1 : ℝ) else 0

def hit (b : ZMod 2) : ℝ := if b = 1 then 1 else 0

theorem hit_nonneg (b : ZMod 2) : 0 ≤ hit b := by
  unfold hit
  split <;> norm_num

theorem hit_as_sign (b : ZMod 2) : hit b = (1 - bitSign b) / 2 := by
  have hb : b = 0 ∨ b = 1 := by
    fin_cases b <;> first | exact Or.inl rfl | exact Or.inr rfl
  rcases hb with rfl | rfl <;> norm_num [hit, bitSign,
    show (0 : ZMod 2) ≠ 1 by decide, show (1 : ZMod 2) ≠ 0 by decide]

variable {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]

/-- The nondegenerate trace identifies field elements with the full
binary dual. A uniform field seed therefore is a uniform linear functional. -/
def traceDual : F ≃ₗ[ZMod 2] Module.Dual (ZMod 2) F :=
  (Algebra.traceForm (ZMod 2) F).toDual (traceForm_nondegenerate (ZMod 2) F)

theorem traceDual_apply (r x : F) : traceDual r x = Algebra.trace (ZMod 2) F (r * x) := by
  rw [traceDual, LinearMap.BilinForm.toDual_def, Algebra.traceForm_apply]

open Classical in
theorem uniform_trace_hit (x : F) :
    (𝔼 r : F, hit (traceDual r x)) = if x = 0 then 0 else 1 / 2 := by
  classical
  have hs : (𝔼 r : F, sign x r) = if x = 0 then 1 else 0 := by
    rw [Fintype.expect_eq_sum_div_card, sum_sign]
    by_cases h : x = 0
    · simp [h, Fintype.card_ne_zero]
    · simp [h]
  have he (r : F) : hit (traceDual r x) = (1 - sign x r) / 2 := by
    rw [traceDual_apply, mul_comm r x, hit_as_sign]
    rfl
  simp_rw [he]
  rw [← expect_div, expect_sub_distrib, Fintype.expect_const, hs]
  split <;> norm_num

/-- This is precisely the sampled coordinate tuple, with λ indexed
via the trace-dual equivalence. -/
def sampleField (d : ℕ) (z : F × F) : Fin d → ZMod 2 :=
  fun i => traceDual z.2 (z.1 ^ (i : ℕ))

def coordinatePolynomial {d : ℕ} (a : Fin d → ZMod 2) : F[X] :=
  ∑ i : Fin d, monomial (i : ℕ) (algebraMap (ZMod 2) F (a i))

omit [Fintype F] in
theorem coefficient_coordinatePolynomial {d : ℕ} (a : Fin d → ZMod 2) (i : Fin d) :
    (coordinatePolynomial (F := F) a).coeff i = algebraMap (ZMod 2) F (a i) := by
  classical
  simp only [coordinatePolynomial, finsetSum_coeff, coeff_monomial_apply, Fin.val_inj]
  simp

omit [Fintype F] in
theorem coordinatePolynomial_nonzero {d : ℕ} (a : Fin d → ZMod 2) (ha : a ≠ 0) :
    (coordinatePolynomial (F := F) a) ≠ 0 := by
  intro h
  apply ha
  funext i
  have hc := coefficient_coordinatePolynomial (F := F) a i
  rw [h, coeff_zero] at hc
  change a i = 0
  exact (algebraMap (ZMod 2) F).injective (by simpa only [map_zero] using hc.symm)

omit [Fintype F] in
theorem coordinatePolynomial_degree_lt {d : ℕ} (hd : 0 < d) (a : Fin d → ZMod 2) :
    (coordinatePolynomial (F := F) a).natDegree < d := by
  have h : (coordinatePolynomial (F := F) a).natDegree ≤ d - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_monomial_le _).trans (by omega : (i : ℕ) ≤ d - 1)
  omega

/-- Any binary linear functional on coordinates has the specified dot
product with its coefficients in the standard basis. -/
theorem linear_coordinates {d : ℕ} (L : (Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (x : Fin d → ZMod 2) :
    L x = ∑ i, (L (Pi.single i 1)) * x i := by
  classical
  have h : (∑ i, x i • Pi.single i (1 : ZMod 2)) = x := by
    ext j
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  conv_lhs => rw [← h, map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul, smul_eq_mul, mul_comm]

theorem sampleField_polynomial {d : ℕ} (L : (Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (t r : F) :
    L (sampleField d (t,r)) =
      traceDual r ((coordinatePolynomial (F := F) fun i => L (Pi.single i 1)).eval t) := by
  classical
  simp only [linear_coordinates L (sampleField d (t,r)), sampleField,
    coordinatePolynomial, eval_finsetSum, eval_monomial, map_sum]
  apply sum_congr rfl
  intro i _
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

theorem field_sample_detecting (d : ℕ) (hd : 0 < d)
    (hq : 2 * d ≤ Fintype.card F) : Detecting (1/4) (sampleField (F := F) d) := by
  classical
  intro L hL
  let a := fun i => L (Pi.single i 1)
  have ha : a ≠ 0 := by
    intro h
    apply hL
    apply LinearMap.ext
    intro x
    rw [linear_coordinates L x]
    change (∑ i, a i * x i) = 0
    simp [h]
  let P := coordinatePolynomial (F := F) a
  have hP := coordinatePolynomial_nonzero (F := F) a ha
  have hdeg : P.natDegree < d := coordinatePolynomial_degree_lt (F := F) hd a
  have hRoots : (univ.filter fun t => P.eval t = 0).card ≤ P.natDegree :=
    card_le_degree_of_subset_roots fun t ht => (mem_roots hP).2 (mem_filter.mp ht).2
  have hcard : (Fintype.card F) ≤ 2 * (univ.filter fun t : F => P.eval t ≠ 0).card := by
    have hsplit := card_filter_add_card_filter_not (s := (univ : Finset F))
      (fun t => P.eval t = 0)
    have hs : (univ.filter fun t => P.eval t = 0).card +
        (univ.filter fun t => P.eval t ≠ 0).card = Fintype.card F := by
      simpa only [card_univ] using hsplit
    omega
  change (1/4 : ℝ) ≤ 𝔼 z : F × F, hit (L (sampleField d z))
  rw [show (univ : Finset (F × F)) = (univ : Finset F) ×ˢ (univ : Finset F)
    from Finset.univ_product_univ.symm, expect_product]
  simp only [sampleField_polynomial, uniform_trace_hit]
  change (1/4 : ℝ) ≤ 𝔼 t : F, if P.eval t = 0 then 0 else 1 / 2
  have he (t : F) : (if P.eval t = 0 then 0 else (1/2 : ℝ)) =
      if P.eval t ≠ 0 then (1/2 : ℝ) else 0 := by
    by_cases h : P.eval t = 0 <;> simp [h]
  simp only [he]
  rw [Fintype.expect_eq_sum_div_card, ← sum_filter, sum_const, nsmul_eq_mul]
  have hf : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos (α := F)
  apply (le_div_iff₀ hf).2
  have hc : (Fintype.card F : ℝ) ≤ 2 * ((univ.filter fun t : F => P.eval t ≠ 0).card : ℝ) := by
    exact_mod_cast hcard
  linarith

section Product

variable {Ω Ξ A B C : Type*} [Fintype Ω] [Fintype Ξ]
  [AddCommGroup A] [Module (ZMod 2) A] [AddCommGroup B] [Module (ZMod 2) B]
  [AddCommGroup C] [Module (ZMod 2) C]

/-- Detection for the law of the bilinear product of independent
samples. There is no uniform-on-products premise. -/
theorem product_detecting (f : A →ₗ[ZMod 2] B →ₗ[ZMod 2] C)
    (full : ∀ L : C →ₗ[ZMod 2] ZMod 2, L ≠ 0 → ∃ a b, L (f a b) ≠ 0)
    (s : Ω → A) (t : Ξ → B) (p q : ℝ) (hs : Detecting p s) (ht : Detecting q t)
    (hq : 0 ≤ q) : Detecting (p*q) (fun w : Ω × Ξ => f (s w.1) (t w.2)) := by
  classical
  intro L hL
  obtain ⟨a₀,b₀,h₀⟩ := full L hL
  let L₀ := L.comp (f.flip b₀)
  have hL₀ : L₀ ≠ 0 := by
    intro h
    apply h₀
    change L₀ a₀ = 0
    rw [h, LinearMap.zero_apply]
  have h (x : Ω) : q * hit (L₀ (s x)) ≤ 𝔼 y : Ξ, hit (L (f (s x) (t y))) := by
    by_cases hz : L₀ (s x) = 1
    · have hu : L.comp (f (s x)) ≠ 0 := by
        intro he
        have hb := LinearMap.congr_fun he b₀
        change L₀ (s x) = 0 at hb
        rw [hz] at hb
        exact one_ne_zero hb
      simpa only [hit, hz, ite_true, mul_one, LinearMap.comp_apply] using ht (L.comp (f (s x))) hu
    · simp only [hit, hz, ite_false, mul_zero]
      exact expect_nonneg fun y _ => hit_nonneg _
  change p*q ≤ 𝔼 w : Ω × Ξ, hit (L (f (s w.1) (t w.2)))
  rw [show (univ : Finset (Ω × Ξ)) = (univ : Finset Ω) ×ˢ (univ : Finset Ξ)
    from Finset.univ_product_univ.symm, expect_product]
  calc
    p*q ≤ q * (𝔼 x : Ω, hit (L₀ (s x))) := by
      rw [mul_comm p]
      exact mul_le_mul_of_nonneg_left (hs L₀ hL₀) hq
    _ = 𝔼 x : Ω, q * hit (L₀ (s x)) := by rw [mul_expect]
    _ ≤ _ := expect_le_expect fun x _ => h x

end Product

end HaltingLCS.DetectingSupport
