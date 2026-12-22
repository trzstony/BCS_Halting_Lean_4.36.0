module

public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Prod

/-! The field trace identifies the binary dual of the word-index space
F × F with the two affine coefficients, with no missing linear functionals. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.RecoveryTraceDual

open Algebra

variable {F : Type} [Field F] [Finite F] [Algebra (ZMod 2) F]

/-- Nondegeneracy of the trace over the finite prime field gives a linear
equivalence from F to its binary dual. -/
noncomputable def traceDual : F ≃ₗ[ZMod 2] Module.Dual (ZMod 2) F :=
  (traceForm (ZMod 2) F).toDual (traceForm_nondegenerate (ZMod 2) F)

theorem traceDual_apply (a r : F) :
    traceDual (F := F) a r = trace (ZMod 2) F (r * a) := by
  rw [mul_comm r a]
  rfl

/-- Conversely, every intercept/slope pair defines a binary linear
functional on the word-index space. -/
noncomputable def traceFunctional (c : F × F) : Module.Dual (ZMod 2) (F × F) :=
  (traceDual c.1).comp (LinearMap.fst (ZMod 2) F F) +
    (traceDual c.2).comp (LinearMap.snd (ZMod 2) F F)

theorem traceFunctional_apply (c : F × F) (r w : F) :
    traceFunctional c (r, w) = trace (ZMod 2) F (r * c.1 + w * c.2) := by
  simp only [traceFunctional, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, traceDual_apply, map_add]

/-- Both coefficients are recovered uniquely from a binary linear
functional on the full F × F index space. -/
theorem exists_unique_trace_pair (f : (F × F) →ₗ[ZMod 2] ZMod 2) :
    ∃! c : F × F, ∀ r w : F, f (r, w) = trace (ZMod 2) F (r * c.1 + w * c.2) := by
  let f₀ : Module.Dual (ZMod 2) F := f.comp (LinearMap.inl (ZMod 2) F F)
  let f₁ : Module.Dual (ZMod 2) F := f.comp (LinearMap.inr (ZMod 2) F F)
  let u : F := traceDual.symm f₀
  let v : F := traceDual.symm f₁
  have hu (r : F) : f (r, 0) = trace (ZMod 2) F (r * u) := by
    rw [← traceDual_apply, show traceDual u = f₀ from traceDual.apply_symm_apply f₀]
    rfl
  have hv (w : F) : f (0, w) = trace (ZMod 2) F (w * v) := by
    rw [← traceDual_apply, show traceDual v = f₁ from traceDual.apply_symm_apply f₁]
    rfl
  refine ⟨(u, v), ?_, ?_⟩
  · intro r w
    have he : (r, w) = (r, 0) + (0, w) := by ext <;> simp
    rw [he]
    rw [map_add, hu, hv, map_add]
  · intro c hc
    refine Prod.ext ?_ ?_
    · apply traceDual.injective
      ext r
      simpa only [traceDual_apply, ← hu, zero_mul, add_zero] using (hc r 0).symm
    · apply traceDual.injective
      ext w
      simpa only [traceDual_apply, ← hv, zero_mul, zero_add] using (hc 0 w).symm

end Papers.LowTotalDegree.BCSHalting.RecoveryTraceDual
