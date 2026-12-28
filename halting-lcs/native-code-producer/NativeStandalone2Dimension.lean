import NativeRevisionConsequencesActualGrowth

/-! The no-computable-dimension-bound statement in standalone2 follows
from the stronger checked eventual-growth theorem, on exactly the revised
quadratic output and its serialized bit length. -/
set_option autoImplicit false
namespace HaltingLCS.NativeRevisionConsequencesActualGrowth
open NativeRevisionQuadraticFinal NativeHaltingLCSSpecification
open NativeActualRootPackets (RawInput)
open NativeRevisionConsequencesGrowthCore

theorem standalone2_dimension (t : ℚ) (ht : (9135/10000 : ℝ) < (t : ℝ)) :
    ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k ≥ k₀, ¬ ∃ (B : ℕ → ℕ), Computable B ∧
      ∀ p : RawInput, halts p →
        BoundedSuccess (fixedCompiler k p) (B (FinalBitLength (fixedCompiler k p))) (t : ℝ) := by
  obtain ⟨k₀,h₀,H⟩ := linmip_halting
  refine ⟨k₀,h₀,fun k hk => ?_⟩
  rintro ⟨B,hB,hbound⟩
  obtain ⟨N,hN⟩ := shared_state_eventual_growth t ht (fixedCompiler k) (H k hk)
    (prefixMax B) (prefixMax_computable B hB)
  obtain ⟨p,hp,hlen,hfail⟩ := hN N le_rfl
  apply hfail
  obtain ⟨N',S,hA,hB',hwin⟩ := hbound p hp
  have hh := le_prefixMax B _ _ hlen
  exact ⟨N',S,hA.trans hh,hB'.trans hh,hwin⟩

end HaltingLCS.NativeRevisionConsequencesActualGrowth
#print axioms HaltingLCS.NativeRevisionConsequencesActualGrowth.standalone2_dimension
