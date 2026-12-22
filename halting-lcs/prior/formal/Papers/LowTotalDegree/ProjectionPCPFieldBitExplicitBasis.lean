module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitCorrectness
import Mathlib.Tactic

/-! A normalized linear bit readout is available intrinsically from the
finite-field basis, so the mask construction adds no hypothesis. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitExplicitBasis

open ProjectionPCPShortTables ProjectionPCPFieldBitClauses
open ProjectionPCPFieldBitCorrectness

variable {F : Type} [Field F] [Algebra Bit F] {k : ℕ}

theorem exists_normalized_readout (basis : F ≃ₗ[Bit] (Fin k → Bit)) :
    ∃ read : F →ₗ[Bit] Bit, read 1 = 1 := by
  have hf : basis (1 : F) ≠ 0 := by
    intro h
    exact one_ne_zero (basis.injective (h.trans (map_zero basis).symm))
  obtain ⟨i, hi⟩ : ∃ i : Fin k, basis (1 : F) i ≠ 0 := by
    by_contra! hn
    exact hf (funext hn)
  let read : F →ₗ[Bit] Bit := (LinearMap.proj i).comp basis.toLinearMap
  refine ⟨read, ?_⟩
  have hBinary : ∀ b : Bit, b ≠ 0 → b = 1 := by decide +kernel
  exact hBinary _ hi

theorem readBit_zero (read : F →ₗ[Bit] Bit) : readBit read 0 = false := by
  simp [readBit]

theorem readBit_one (read : F →ₗ[Bit] Bit) (hr : read 1 = 1) : readBit read 1 = true := by
  simp [readBit, hr]

theorem exists_intrinsic_setup [Fintype F] (hq : 4 < Fintype.card F) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ _basis : F ≃ₗ[Bit] (Fin k → Bit),
      ∃ read : F →ₗ[Bit] Bit, read 1 = 1 ∧ readBit read 0 = false ∧ readBit read 1 = true := by
  obtain ⟨read, hr⟩ := exists_normalized_readout (fieldBitBasis (F := F))
  exact ⟨Module.finrank Bit F, fieldBitWidth_ge hq, fieldBitBasis, read, hr,
    readBit_zero read, readBit_one read hr⟩

end Papers.LowTotalDegree.ProjectionPCPFieldBitExplicitBasis

