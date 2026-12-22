module

public import Papers.LowTotalDegree.BCSHalting.SharpEnsembleBound
public import Papers.LowTotalDegree.RevisedTensor.RectPartialPrediction
import Mathlib.Tactic

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting

open Matrix Finset RevisedTensor
open scoped ComplexOrder MatrixOrder

variable {Q A N H L S G : Type*} [Fintype Q] [Fintype A] [Fintype N] [Fintype H]
  [Fintype S] [Fintype G] [Nonempty A]

set_option maxHeartbeats 650000 in
-- Transport the Schmidt-compressed costs and all tested moments.
open scoped Classical in
theorem sharp_table_of_frames [Fintype L]
    (law : CommonBlockLaw S Q) (f : S → Q → G → A) (B : S → G → Matrix N N ℂ)
    (hB : ∀ s, Comparison.IsPOVM (B s))
    (hcoll : ∀ s z g k, f s z g ≠ f s z k →
      (∑ x, if f s x g = f s x k then law.joint s z x else 0) ≤
        (∑ x, law.joint s z x) / 2)
    (M : Q → A → Matrix N N ℂ) (N' : Q → A → Matrix H H ℂ)
    (hM : ∀ x, Comparison.IsPOVM (M x)) (hN : ∀ x, Comparison.IsPOVM (N' x))
    (havg : ∀ x a, (∑ s, (law.marginal s x : ℂ) •
        ∑ g ∈ univ.filter (fun g => f s x g = a), B s g) = (law.point x : ℂ) • M x a)
    (V : Matrix N L ℂ) (J : Matrix H L ℂ) (hV : Vᴴ * V = 1) (hJ : Jᴴ * J = 1)
    {X : Matrix L L ℂ} (hX : X.PosDef)
    (ht : ((V * X * Jᴴ)ᴴ * (V * X * Jᴴ)).trace.re = 1) :
    ∃ P : (Q → A) → Matrix H H ℂ, Comparison.IsPOVM P ∧
      1 - (∑ g, rectTableScore law.point M (V * X * Jᴴ) g (P g)) ≤
        (2 : ℝ) ^ 122 * rectPointLoss law.point M (V * X * Jᴴ) N' := by
  let Z := V * X * Jᴴ
  let C (Y : Matrix N N ℂ) := Vᴴ * Y * V
  let M₀ (x : Q) (a : A) := C (M x a)
  let B₀ (s : S) (g : G) := C (B s g)
  let N₀ (x : Q) (a : A) := Jᴴ * N' x a * J
  have hM₀ (x : Q) : Comparison.IsPOVM (M₀ x) := support_compress_povm V hV _ (hM x)
  have hB₀ (s : S) : Comparison.IsPOVM (B₀ s) := support_compress_povm V hV _ (hB s)
  have hN₀ (x : Q) : Comparison.IsPOVM (N₀ x) := support_compress_povm J hJ _ (hN x)
  have havg₀ (x : Q) (a : A) : (∑ s, (law.marginal s x : ℂ) •
      ∑ g ∈ univ.filter (fun g => f s x g = a), B₀ s g) = (law.point x : ℂ) • M₀ x a := by
    simpa only [C, M₀, B₀, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      using congrArg C (havg x a)
  have hm (Y : Matrix N N ℂ) (R : Matrix H H ℂ) :
      (Zᴴ * Y * Z * R).trace = (X * C Y * X * (Jᴴ * R * J)).trace :=
    rectangular_compress_moment V X J hX.isHermitian Y R
  have hid : C 1 = 1 := by rw [show C 1 = Vᴴ * (1 : Matrix N N ℂ) * V from rfl, Matrix.mul_one, hV]
  change (Zᴴ * Z).trace.re = 1 at ht
  have hXtr : (X * X).trace.re = 1 := by
    have h := congrArg Complex.re (hm 1 1)
    simp only [hid, Matrix.mul_one, hJ] at h
    exact h.symm.trans ht
  have heLoss : rectPointLoss law.point M Z N' =
      ∑ x, law.point x * Comparison.dsq X (M₀ x) (N₀ x) := by
    have hcyc (x : Q) (a : A) : (X * C (M x a) * X * N₀ x a).trace =
        (C (M x a) * X * N₀ x a * X).trace := by
      simpa only [← Matrix.mul_assoc] using Matrix.trace_mul_comm X (C (M x a) * X * N₀ x a)
    simp only [rectPointLoss, Comparison.dsq, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      law.point_total, one_mul, hXtr, ht, hm, hcyc, M₀, N₀]
  obtain ⟨T, hT, hbound⟩ :=
    sharp_simultaneous_prediction law f hcoll B₀ hB₀ M₀ hM₀ havg₀ hX.posSemidef
  have hd := blockDefect_le_original_loss law.point law.point_nonneg law.point_total
    hX.posSemidef M₀ N₀ hM₀ hN₀
  rw [← heLoss] at hd
  have hsharp :
      (∑ g, (abstainingCosts law.point M₀ (some g) * T g).trace.re) ≤
        (2 : ℝ) ^ 122 * rectPointLoss law.point M Z N' := by
    refine hbound.trans ((mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq ?_)
    rw [← mul_assoc, ← pow_succ]
  obtain ⟨P, hp, hdec⟩ := realize_ensemble T hT.1
  rw [hT.2, CFC.sqrt_mul_self _ hX.posSemidef.nonneg] at hdec
  let g₀ : Q → A := fun _ => Classical.choice (inferInstance : Nonempty A)
  let P' := extendSupport J P g₀
  have hp' := extendSupport_isPOVM J hJ P hp g₀
  have hscore (g : Q → A) : rectTableScore law.point M Z g (P' g) =
      ∑ x, law.point x * (M₀ x (g x) * T g).trace.re := by
    unfold rectTableScore
    refine sum_congr rfl fun x _ => congrArg ((law.point x) * ·) (congrArg Complex.re ?_)
    rw [hm, extendSupport_compress J hJ P g₀, ← hdec g]
    simpa only [M₀, Matrix.mul_assoc] using
      Matrix.trace_mul_comm X (C (M x (g x)) * X * P g)
  have hcost (g : Q → A) :
      (abstainingCosts law.point M₀ (some g) * T g).trace.re =
        (T g).trace.re - rectTableScore law.point M Z g (P' g) := by
    rw [hscore]
    simp only [abstainingCosts, Matrix.sub_mul, Matrix.one_mul, Matrix.sum_mul, Matrix.smul_mul,
      Matrix.trace_sub, Complex.sub_re, Matrix.trace_sum, Matrix.trace_smul, Complex.re_sum,
      smul_eq_mul, Complex.re_ofReal_mul]
  have htrace : (∑ g, (T g).trace.re) = 1 := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, hT.2, hXtr]
  simp only [hcost, sum_sub_distrib, htrace] at hsharp
  exact ⟨P', hp', hsharp⟩

open scoped Classical in
theorem sharp_rect_linear_table_prediction
    (law : CommonBlockLaw S Q) (f : S → Q → G → A) (B : S → G → Matrix N N ℂ)
    (hB : ∀ s, Comparison.IsPOVM (B s))
    (hcoll : ∀ s z g k, f s z g ≠ f s z k →
      (∑ x, if f s x g = f s x k then law.joint s z x else 0) ≤
        (∑ x, law.joint s z x) / 2)
    (M : Q → A → Matrix N N ℂ) (N' : Q → A → Matrix H H ℂ)
    (hM : ∀ x, Comparison.IsPOVM (M x)) (hN : ∀ x, Comparison.IsPOVM (N' x))
    (havg : ∀ x a, (∑ s, (law.marginal s x : ℂ) •
        ∑ g ∈ univ.filter (fun g => f s x g = a), B s g) = (law.point x : ℂ) • M x a)
    (Z : Matrix N H ℂ) (ht : (Zᴴ * Z).trace.re = 1) :
    ∃ P : (Q → A) → Matrix H H ℂ, Comparison.IsPOVM P ∧
      1 - (∑ g, rectTableScore law.point M Z g (P g)) ≤
        (2 : ℝ) ^ 122 * rectPointLoss law.point M Z N' := by
  have hρ := Matrix.posSemidef_conjTranspose_mul_self Z
  obtain ⟨J, T, hJ, hT, hRep⟩ := positive_support_decomposition hρ
  obtain ⟨V, X, hV, hX, _, hZ⟩ := rectangular_support hJ hT hRep
  let K := {i // 0 < hρ.isHermitian.eigenvalues i}
  let dc : DecidableEq K := fun a b => Classical.propDecidable (a = b)
  have hdc : dc = (fun a b => Subtype.instDecidableEq a b) := Subsingleton.elim _ _
  have hJc : Jᴴ * J = (letI : DecidableEq K := dc; (1 : Matrix K K ℂ)) := by
    rw [hdc]
    exact hJ
  have hVc : Vᴴ * V = (letI : DecidableEq K := dc; (1 : Matrix K K ℂ)) := by
    rw [hdc]
    exact hV
  rw [hZ] at ht ⊢
  exact sharp_table_of_frames law f B hB hcoll M N' hM hN havg V J hVc hJc hX ht

end Papers.LowTotalDegree.BCSHalting
