import BinaryDetectingLaws
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Tactic

/-! The length-eight and length-sixteen coefficient spaces before taking
any quotient: every functional on the second space sees a product. -/

noncomputable section

namespace HaltingLCS.DetectingSupport

open scoped Pointwise
open Submodule
abbrev BinaryAlgebra (A : Type*) := MonoidAlgebra (ZMod 2) (FreeMonoid A)

variable {A : Type*}

def wordElement (w : List A) : BinaryAlgebra A :=
  MonoidAlgebra.single (FreeMonoid.ofList w) 1

theorem wordElement_mul (u v : List A) :
    wordElement u * wordElement v = wordElement (u ++ v) := by
  simp only [wordElement, MonoidAlgebra.single_mul_single, mul_one]
  rfl

def wordSet (A : Type*) (d : ℕ) : Set (BinaryAlgebra A) :=
  { z | ∃ w : List A, w.length ≤ d ∧ wordElement w = z }

def coefficients (A : Type*) (d : ℕ) : Submodule (ZMod 2) (BinaryAlgebra A) :=
  Submodule.span (ZMod 2) (wordSet A d)

theorem word_mem_coefficients (w : List A) {d : ℕ} (h : w.length ≤ d) :
    wordElement w ∈ coefficients A d :=
  Submodule.subset_span ⟨w, h, rfl⟩

/-- The word-product spanning fact uses the exact cutoff at the first
factor’s maximal length, with the empty word allowed on either side. -/
theorem wordSet_mul (d e : ℕ) : wordSet A d * wordSet A e = wordSet A (d+e) := by
  ext z
  constructor
  · rintro ⟨x, ⟨u, hu, rfl⟩, y, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨u ++ v, by simpa [List.length_append] using Nat.add_le_add hu hv,
      (wordElement_mul u v).symm⟩
  · rintro ⟨w, hw, rfl⟩
    refine ⟨wordElement (w.take d), ⟨w.take d, ?_, rfl⟩,
      wordElement (w.drop d), ⟨w.drop d, ?_, rfl⟩, ?_⟩
    · simp [List.length_take]
    · simp only [List.length_drop]; omega
    · change wordElement (w.take d) * wordElement (w.drop d) = wordElement w
      rw [wordElement_mul, List.take_append_drop]

theorem coefficients_mul (d e : ℕ) :
    coefficients A d * coefficients A e = coefficients A (d+e) := by
  rw [coefficients, coefficients, span_mul_span, wordSet_mul]
  rfl

theorem coefficient_mul_mem {d e : ℕ} (a : coefficients A d) (b : coefficients A e) :
    (a : BinaryAlgebra A) * (b : BinaryAlgebra A) ∈ coefficients A (d+e) :=
  coefficients_mul d e ▸ Submodule.mul_mem_mul a.property b.property

def coefficientProduct (d e : ℕ) :
    coefficients A d →ₗ[ZMod 2] coefficients A e →ₗ[ZMod 2] coefficients A (d+e) where
  toFun a :=
    { toFun b := ⟨(a : BinaryAlgebra A) * (b : BinaryAlgebra A), coefficient_mul_mem a b⟩
      map_add' b c := Subtype.ext (mul_add (a : BinaryAlgebra A) b c)
      map_smul' r b := Subtype.ext (mul_smul_comm r (a : BinaryAlgebra A) b) }
  map_add' a b := LinearMap.ext fun c => Subtype.ext (add_mul (a : BinaryAlgebra A) b c)
  map_smul' r a := LinearMap.ext fun b => Subtype.ext (smul_mul_assoc r (a : BinaryAlgebra A) b)

def coefficientWord (d : ℕ) (w : List A) (h : w.length ≤ d) : coefficients A d :=
  ⟨wordElement w, word_mem_coefficients w h⟩

theorem functional_sees_product (d e : ℕ) (L : coefficients A (d+e) →ₗ[ZMod 2] ZMod 2)
    (hL : L ≠ 0) : ∃ a b, L (coefficientProduct d e a b) ≠ 0 := by
  classical
  by_contra! h
  apply hL
  apply LinearMap.ext
  intro a
  obtain ⟨z, hz⟩ := a
  change L ⟨z,hz⟩ = 0
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    have ht : (w.take d).length ≤ d := by simp [List.length_take]
    have hb : (w.drop d).length ≤ e := by simp only [List.length_drop]; omega
    have he : coefficientProduct d e (coefficientWord d (w.take d) ht)
        (coefficientWord e (w.drop d) hb) = ⟨wordElement w, Submodule.subset_span ⟨w, hw, rfl⟩⟩ := by
      apply Subtype.ext
      change wordElement (w.take d) * wordElement (w.drop d) = wordElement w
      rw [wordElement_mul, List.take_append_drop]
    simpa only [he] using h (coefficientWord d (w.take d) ht) (coefficientWord e (w.drop d) hb)
  | zero => exact map_zero L
  | add x y hx hy ihx ihy =>
    change L ((⟨x,hx⟩ : coefficients A (d+e)) + ⟨y,hy⟩) = 0
    rw [map_add, ihx, ihy, add_zero]
  | smul r x hx ih =>
    change L (r • (⟨x,hx⟩ : coefficients A (d+e))) = 0
    rw [map_smul, ih, smul_zero]

/-- The manuscript’s μ₂, conditional only on μ₁ having its already
proved detection property. The result is on the full length-16 space. -/
theorem coefficient16_product_detecting {Ω : Type*} [Fintype Ω]
    (s : Ω → coefficients A 8) (hs : Detecting (1/4) s) :
    Detecting (1/16) (fun z : Ω × Ω => coefficientProduct 8 8 (s z.1) (s z.2)) := by
  convert product_detecting (coefficientProduct 8 8) (functional_sees_product 8 8)
    s s (1/4) (1/4) hs hs (by norm_num) using 1
  norm_num

end HaltingLCS.DetectingSupport
