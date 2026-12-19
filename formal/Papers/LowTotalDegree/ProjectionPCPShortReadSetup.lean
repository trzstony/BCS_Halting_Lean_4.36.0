module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitCorrectness
import Mathlib.Tactic

/-! Choose the Boolean readout linear functional once for the whole
literal field verifier; it sends the field symbols 0 and 1 to the two bits. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPShortReadSetup

open ProjectionPCPShortTables ProjectionPCPFieldBitClauses

variable {F : Type} [Field F] [Algebra Bit F] {k : ℕ}

theorem exists_read (basis : F ≃ₗ[Bit] (Fin k → Bit)) :
    ∃ linRead : F →ₗ[Bit] Bit, linRead 1 = 1 := by
  have h₀ : basis 1 ≠ 0 := by
    intro h
    apply (one_ne_zero : (1 : F) ≠ 0)
    apply basis.injective
    simpa only [map_zero] using h
  obtain ⟨i, hi⟩ : ∃ i, basis 1 i ≠ 0 := by
    by_contra! h
    exact h₀ (funext h)
  let linRead : F →ₗ[Bit] Bit := (LinearMap.proj i).comp basis.toLinearMap
  refine ⟨linRead, ?_⟩
  change basis 1 i = 1
  generalize basis 1 i = x at hi ⊢
  fin_cases x
  · exact (hi rfl).elim
  · rfl

theorem read_representatives (linRead : F →ₗ[Bit] Bit) (h : linRead 1 = 1) :
    readBit linRead 0 = false ∧ readBit linRead 1 = true := by
  simp [readBit, h]

end Papers.LowTotalDegree.ProjectionPCPShortReadSetup
