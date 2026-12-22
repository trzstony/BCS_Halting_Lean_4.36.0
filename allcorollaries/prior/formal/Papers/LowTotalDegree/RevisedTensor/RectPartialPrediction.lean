module

public import Papers.LowTotalDegree.RevisedTensor.PartialPrediction
public import Papers.LowTotalDegree.RevisedTensor.RectangularSupport
import Mathlib.Tactic

/-! The partial predictor on a rectangular coefficient matrix. -/

@[expose] public section
namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset
open scoped ComplexOrder MatrixOrder

variable {Q A N H L S G : Type*} [Fintype Q] [Fintype A] [Fintype N] [Fintype H]
  [Fintype S] [Fintype G] [Nonempty A]

noncomputable def rectTableScore (p : Q → ℝ) (M : Q → A → Matrix N N ℂ)
    (Z : Matrix N H ℂ) (g : Q → A) (P : Matrix H H ℂ) : ℝ :=
  ∑ x, p x * (Zᴴ * M x (g x) * Z * P).trace.re

noncomputable def rectPointLoss (p : Q → ℝ) (M : Q → A → Matrix N N ℂ)
    (Z : Matrix N H ℂ) (P : Q → A → Matrix H H ℂ) : ℝ :=
  (Zᴴ * Z).trace.re - ∑ x, p x * ∑ a, (Zᴴ * M x a * Z * P x a).trace.re

set_option maxHeartbeats 500000 in
-- Transport the actual partial measurement across both support frames.
open scoped Classical in
theorem partial_table_of_frames [Fintype L]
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
    (ht : ((V * X * Jᴴ)ᴴ * (V * X * Jᴴ)).trace.re = 1)
    (hδ : rectPointLoss law.point M (V * X * Jᴴ) N' ≤ (1 / 100000 : ℝ) ^ 8 / 32) :
    ∃ P : Option (Q → A) → Matrix H H ℂ, Comparison.IsPOVM P ∧
      (1 / 100000 : ℝ) ^ 8 / 16 ≤
        ∑ g, ((V * X * Jᴴ)ᴴ * (V * X * Jᴴ) * P (some g)).trace.re ∧
      (3 / 4 : ℝ) * (∑ g, ((V * X * Jᴴ)ᴴ * (V * X * Jᴴ) * P (some g)).trace.re) ≤
        ∑ g, rectTableScore law.point M (V * X * Jᴴ) g (P (some g)) := by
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
  obtain ⟨P, hp, hmP, hsP⟩ := partial_table_faithful law f B₀ hB₀ hcoll M₀ N₀ hM₀ hN₀
    havg₀ hX hXtr (by rw [← heLoss]; exact hδ)
  let P' := extendSupport J P none
  have hp' := extendSupport_isPOVM J hJ P hp none
  have heP (g : Q → A) : Jᴴ * P' (some g) * J = P (some g) :=
    extendSupport_compress J hJ P none (some g)
  have hmass (g : Q → A) : (Zᴴ * Z * P' (some g)).trace =
      (X * P (some g) * X).trace := by
    have h := hm 1 (P' (some g))
    simp only [hid, heP, Matrix.mul_one] at h
    rw [Matrix.mul_assoc X X, Matrix.trace_mul_comm X] at h
    exact h
  have hscore (g : Q → A) : rectTableScore law.point M Z g (P' (some g)) =
      tableScore law.point M₀ g (X * P (some g) * X) := by
    refine sum_congr rfl fun x _ => congrArg ((law.point x) * ·) (congrArg Complex.re ?_)
    rw [hm, heP]
    simpa only [M₀, Matrix.mul_assoc] using
      Matrix.trace_mul_comm X (C (M x (g x)) * X * P (some g))
  exact ⟨P', hp', by simpa only [← hmass] using hmP,
    by simpa only [← hmass, ← hscore] using hsP⟩

open scoped Classical in
theorem partial_table_rectangular
    (law : CommonBlockLaw S Q) (f : S → Q → G → A) (B : S → G → Matrix N N ℂ)
    (hB : ∀ s, Comparison.IsPOVM (B s))
    (hcoll : ∀ s z g k, f s z g ≠ f s z k →
      (∑ x, if f s x g = f s x k then law.joint s z x else 0) ≤
        (∑ x, law.joint s z x) / 2)
    (M : Q → A → Matrix N N ℂ) (N' : Q → A → Matrix H H ℂ)
    (hM : ∀ x, Comparison.IsPOVM (M x)) (hN : ∀ x, Comparison.IsPOVM (N' x))
    (havg : ∀ x a, (∑ s, (law.marginal s x : ℂ) •
        ∑ g ∈ univ.filter (fun g => f s x g = a), B s g) = (law.point x : ℂ) • M x a)
    (Z : Matrix N H ℂ) (ht : (Zᴴ * Z).trace.re = 1)
    (hδ : rectPointLoss law.point M Z N' ≤ (1 / 100000 : ℝ) ^ 8 / 32) :
    ∃ P : Option (Q → A) → Matrix H H ℂ, Comparison.IsPOVM P ∧
      (1 / 100000 : ℝ) ^ 8 / 16 ≤
        ∑ g, (Zᴴ * Z * P (some g)).trace.re ∧
      (3 / 4 : ℝ) * (∑ g, (Zᴴ * Z * P (some g)).trace.re) ≤
        ∑ g, rectTableScore law.point M Z g (P (some g)) := by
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
  rw [hZ] at ht hδ ⊢
  exact partial_table_of_frames law f B hB hcoll M N' hM hN havg V J hVc hJc hX ht hδ

end Papers.LowTotalDegree.RevisedTensor
