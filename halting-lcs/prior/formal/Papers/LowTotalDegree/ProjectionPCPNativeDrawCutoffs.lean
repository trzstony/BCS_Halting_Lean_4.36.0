module

public import Papers.LowTotalDegree.ProjectionPCPNativeDrawAgreement
import Mathlib.Tactic

/-! Dropping the first one, three or four field labels is the same as
deleting the designated interpolation nodes. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPNativeDrawCutoffs

open Finset ProjectionPCPCurves ProjectionPCPFieldSampler
open ProjectionPCPFieldBitNativeDrawSupport ProjectionPCPFieldBitNativeNameCodec
open ProjectionPCPFieldBitNativeDrawMembership

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m ℓ q : ℕ}
variable (C : Config F m ℓ q) (e : F ≃ Fin q) (w : F ↪ Word) (ctx : Context)

omit [Field F] in
theorem outside_labels {n : ℕ} (hl : n ≤ q) (t : F) :
    t ∈ outside (fun i : Fin n => e.symm (Fin.castLEEmb hl i)) ↔ n ≤ (e t).val := by
  rw [mem_outside]
  constructor
  · intro h
    by_contra! ht
    exact h ⟨(e t).val, ht⟩ (by apply e.injective; simp)
  · intro ht i he
    have hval : (e t).val = i.val := by rw [he, Equiv.apply_symm_apply]; rfl
    exact (not_lt_of_ge (hval ▸ ht)) i.isLt

theorem outer_cut (h3 : 3 ≤ q) (hc : C.outerNodes = fun i => e.symm (Fin.castLEEmb h3 i))
    (hf : ∀ n t, w t ∈ ctx.1.2.drop n ↔ n ≤ (e t).val)
    (j : Job F m ℓ) (t : F) :
    w t ∈ outerAllowed (ctx, jobWire e w j) ↔ t ∈ outerParameters C j := by
  cases j with
  | inl a =>
    change w t ∈ ctx.1.2.drop 0 ↔ t ∈ (univ : Finset F)
    rw [hf]
    simp
  | inr a =>
    change w t ∈ ctx.1.2.drop 3 ↔ t ∈ outside C.outerNodes
    rw [hf, hc, outside_labels]

theorem inner_cut (h4 : 4 ≤ q) (hc : C.innerNodes = fun i => e.symm (Fin.castLEEmb h4 i))
    (hf : ∀ n t, w t ∈ ctx.1.2.drop n ↔ n ≤ (e t).val)
    (j : Job F m ℓ) (t : F) :
    w t ∈ ProjectionPCPFieldBitNativeDrawSupport.innerAllowed (ctx, jobWire e w j) ↔
      t ∈ ProjectionPCPFieldSampler.innerAllowed C j := by
  cases j with
  | inl a =>
    change w t ∈ ctx.1.2.drop 1 ↔ t ∈ outside (fun _ : Fin 1 => C.innerNodes 0)
    rw [hf, hc]
    have h1 : 1 ≤ q := (by decide : 1 ≤ 4).trans h4
    have he : (fun _ : Fin 1 => e.symm (Fin.castLEEmb h4 0)) =
        fun i => e.symm (Fin.castLEEmb h1 i) := by
      funext i
      fin_cases i
      rfl
    rw [he, outside_labels]
  | inr a =>
    change w t ∈ ctx.1.2.drop 4 ↔ t ∈ outside C.innerNodes
    rw [hf, hc, outside_labels]

end Papers.LowTotalDegree.ProjectionPCPNativeDrawCutoffs
