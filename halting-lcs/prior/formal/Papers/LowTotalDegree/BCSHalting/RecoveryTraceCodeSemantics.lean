module

public import Papers.LowTotalDegree.BCSHalting.RecoveryTraceDual
public import Papers.LowTotalDegree.BCSHalting.RecoveryBLRIndex

/-! The concrete finite code used by the block theorem is exactly all
binary linear functionals restricted to the verifier's punctured (r,w) indices. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.RecoveryTraceCodeSemantics

open Finset Matrix RecoveryPuncturedDesign RecoveryBLRIndex RecoveryTraceDual

variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]

open Classical in
/-- Coordinate equivalence and trace duality identify the actual finite
block-theorem code with every binary linear functional on F × F. -/
theorem traceCode_iff_linear {w : Point (Fin 2) F → ZMod 2} :
    w ∈ traceCode ↔ ∃ f : (F × F) →ₗ[ZMod 2] ZMod 2,
      ∀ i : Point (Fin 2) F, w i = f (indexEquiv F i).val := by
  constructor
  · intro hw
    obtain ⟨a, ha⟩ : ∃ a : Fin 2 → F, traceWord a = w := by
      simpa only [traceCode, mem_image, mem_univ, true_and] using hw
    refine ⟨traceFunctional (a 0, a 1), fun i => ?_⟩
    rw [← ha, traceWord_eq]
    exact (traceFunctional_apply (a 0, a 1) (indexEquiv F i).val.1 (indexEquiv F i).val.2).symm
  · rintro ⟨f, hf⟩
    obtain ⟨c, hc, _⟩ := exists_unique_trace_pair f
    let a : Fin 2 → F := ![c.1, c.2]
    have ha : traceWord a = w := by
      funext i
      rw [traceWord_eq, hf, hc]
      rfl
    simp only [traceCode, mem_image, mem_univ, true_and]
    exact ⟨a, ha⟩

end Papers.LowTotalDegree.BCSHalting.RecoveryTraceCodeSemantics
