module

public import Papers.LowTotalDegree.BCSHalting.TableauPeriodicAlgebra
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic

/-! Exact finite-image extraction from the two-column covariance identities.
The common zero-column class is a left submodule, not a two-sided ideal.
The four killed transvections vanish on the entire quotient module, so the
correct finite ring is its endomorphism ring. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.ExactColumnModule

open Turing FourRelatorCompiler TableauPeriodicAlgebra

variable (A Q : Type) [Ring A] [Group Q]

/-- The two exact covariance identities corresponding to t₁₂ and t₂₁. -/
structure Columns where
  z₁ : A →+ Additive Q
  z₂ : A →+ Additive Q
  t₁₂ : A → Q
  t₂₁ : A → Q
  cov₁₂ (s a : A) : t₁₂ s * (z₂ a).toMul * (t₁₂ s)⁻¹ = (z₂ a).toMul * (z₁ (s * a)).toMul
  cov₂₁ (s a : A) : t₂₁ s * (z₁ a).toMul * (t₂₁ s)⁻¹ = (z₁ a).toMul * (z₂ (s * a)).toMul

variable {A Q}

theorem Columns.z₁_zero_iff (D : Columns A Q) (a : A) : D.z₁ a = 0 ↔ D.z₂ a = 0 := by
  constructor
  · intro h
    have he := D.cov₂₁ 1 a
    rw [one_mul, h] at he
    simpa using congrArg Additive.ofMul he.symm
  · intro h
    have he := D.cov₁₂ 1 a
    rw [one_mul, h] at he
    simpa using congrArg Additive.ofMul he.symm

theorem Columns.z₁_smul_of_z₂_zero (D : Columns A Q) (s a : A) (ha : D.z₂ a = 0) :
    D.z₁ (s * a) = 0 := by
  have h := D.cov₁₂ s a
  rw [ha] at h
  simpa using congrArg Additive.ofMul h.symm

/-- Class equality in either column induces the same quotient, stable under
left ring multiplication. Right stability is not needed or asserted. -/
def Columns.kernel (D : Columns A Q) : Submodule A A where
  carrier := {a | D.z₁ a = 0}
  zero_mem' := D.z₁.map_zero
  add_mem' := by intro a b ha hb; exact (D.z₁.map_add a b).trans (by rw [ha, hb, add_zero])
  smul_mem' := fun s a ha => D.z₁_smul_of_z₂_zero s a ((D.z₁_zero_iff a).1 ha)

def Columns.read (D : Columns A Q) : (A ⧸ D.kernel) → Additive Q :=
  Quotient.lift D.z₁ fun a b hab => by
    have h : D.z₁ (a - b) = 0 := (Submodule.quotientRel_def D.kernel).1 hab
    rw [map_sub] at h
    exact sub_eq_zero.mp h

theorem Columns.read_injective (D : Columns A Q) : Function.Injective D.read := by
  intro x y h
  obtain ⟨x, rfl⟩ := D.kernel.mkQ_surjective x
  obtain ⟨y, rfl⟩ := D.kernel.mkQ_surjective y
  apply (Submodule.Quotient.eq D.kernel).mpr
  change D.z₁ (x - y) = 0
  change D.z₁ x = D.z₁ y at h
  rw [map_sub, h, sub_self]

theorem Columns.killed_smul (D : Columns A Q) (s : A) (hs : D.t₁₂ s = 1) (a : A) :
    s * a ∈ D.kernel := by
  have h := D.cov₁₂ s a
  rw [hs, one_mul, inv_one, mul_one] at h
  have h' : (1 : Q) = (D.z₁ (s * a)).toMul :=
    mul_left_cancel (show _ * (1 : Q) = _ from (mul_one _).trans h)
  exact congrArg Additive.ofMul h'.symm

variable [Algebra (ZMod 2) A]

/-- The ring action on the quotient by the first zero-column class. -/
def Columns.action (D : Columns A Q) :
    A →ₐ[ZMod 2] Module.End (ZMod 2) (A ⧸ D.kernel) := by
  let V := A ⧸ D.kernel
  exact {
    Module.toModuleEnd (ZMod 2) V with
    commutes' := fun b => LinearMap.ext fun x => by
      obtain ⟨x, rfl⟩ := D.kernel.mkQ_surjective x
      change Submodule.Quotient.mk ((algebraMap (ZMod 2) A b) * x) =
        (Submodule.Quotient.mk (b • x) : V)
      rw [Algebra.smul_def]
  }

theorem Columns.action_kills (D : Columns A Q) (s : A) (hs : D.t₁₂ s = 1) :
    D.action s = 0 := by
  apply LinearMap.ext
  intro x
  obtain ⟨a, rfl⟩ := D.kernel.mkQ_surjective x
  change (Submodule.Quotient.mk (s * a) : A ⧸ D.kernel) = 0
  exact (Submodule.Quotient.mk_eq_zero D.kernel).mpr (D.killed_smul s hs a)

theorem Columns.action_detects (D : Columns A Q) (s : A) (hs : D.z₁ s ≠ 0) :
    D.action s ≠ 0 := by
  intro h
  apply hs
  have he := congrArg (fun f => f (D.kernel.mkQ 1)) h
  change (Submodule.Quotient.mk (s * 1) : A ⧸ D.kernel) = 0 at he
  rw [mul_one] at he
  exact (Submodule.Quotient.mk_eq_zero D.kernel).mp he

theorem finite_algebra [Finite Q] (D : Columns A Q) {K : Type} (f : K → A)
    (w : A) (hf : ∀ i, D.t₁₂ (f i) = 1) (hw : D.z₁ w ≠ 0) :
    ∃ (R : Type) (_ : Ring R) (_ : Algebra (ZMod 2) R) (_ : Finite R)
      (φ : A →ₐ[ZMod 2] R), φ w ≠ 0 ∧ ∀ i, φ (f i) = 0 := by
  let V := A ⧸ D.kernel
  let _ : Finite V := Finite.of_injective D.read D.read_injective
  let R := Module.End (ZMod 2) V
  let _ : Finite R := Finite.of_injective (fun f : R => (f : V → V)) DFunLike.coe_injective
  exact ⟨R, inferInstance, inferInstance, inferInstance, D.action,
    D.action_detects w hw, fun i => D.action_kills (f i) (hf i)⟩

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]

/-- For the actual four equations, an exact finite-image covariance witness
with the marked entry surviving forces the original machine to halt. -/
theorem halts_of_finite_columns [Finite Q] (D : Columns (FreeAlgebra (ZMod 2) Generator) Q)
    (M : TM0.Machine Γ Λ) (input : List Γ)
    (hf : ∀ i, D.t₁₂ (equationsOf M input i).polynomial = 1)
    (hw : D.z₁ witness.polynomial ≠ 0) : (TM0.eval M input).Dom :=
  (halts_iff_finite_four_relator_model M input).2
    (finite_algebra D (fun i => (equationsOf M input i).polynomial) witness.polynomial hf hw)

end Papers.LowTotalDegree.BCSHalting.ExactColumnModule
