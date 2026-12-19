module

public import Papers.LowTotalDegree.ProjectionPCPShortFieldSoundness
public import Papers.LowTotalDegree.ProjectionPCPShortDecodeExists
public import Papers.LowTotalDegree.ProjectionPCPFieldSoundness
public import Papers.LowTotalDegree.ProjectionPCPShortGap
import Mathlib.Tactic

/-! Analytic endpoint of the short game reduction, keeping the exact
width-three input and both absolute constants. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPShortAnalyticEndpoint

open Cslib.Logic.PL
open BCSHalting
open ProjectionPCPShortTables ProjectionPCPShortVerifier ProjectionPCPShortStrategy
open ProjectionPCPShortSlots ProjectionPCPShortDecodedBudget ProjectionPCPShortFieldAverages
open ProjectionPCPFieldSampler ProjectionPCPFieldFromFormula ProjectionPCPFieldBitDraw
open ProjectionPCPFieldBitClauses ProjectionPCPShortFieldRecovery ProjectionPCPShortFieldSoundness
open ProjectionPCPFieldSoundness

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra Bit F]
variable {m ℓ q s k : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

variable (basis : F ≃ₗ[Bit] (Fin k → Bit))

theorem whole_short_transfer (C : Config F m ℓ q)
    (linRead : F →ₗ[Bit] Bit) (hRead : linRead 1 = 1) (sign : Fin ℓ → Fin 3 → Bool)
    (hm : 0 < m) (hℓ : 0 < ℓ) (hs : 0 < s) (hq : 4 < Fintype.card F) (hk : 2 ≤ k)
    (S : Strategy (Width k : Name F m ℓ s → Type) ι κ) :
    let e := endpoint C hm hℓ hs hq
    let c := constraint C hm hℓ hs hq basis linRead hRead sign hk
    ∃ W : ProjectionPCPFirstLineDecode.Strategy F m ℓ s ι κ, W.state = S.state ∧
      ProjectionPCPFieldRecovery.fieldLoss C W (readBit linRead) sign ≤
        10 ^ (5 : ℕ) * max 1 (sharpBlockConstant 3) * shortLoss S e (occurrenceLaw c) c := by
  have hCard (i : Name F m ℓ s) : 2 < Fintype.card (Width k i → Bit) := by
    rw [Fintype.card_fun, ZMod.card]
    have hw := pow_le_pow_right₀ (show 1 ≤ (2 : ℕ) by decide) (width_card_ge hk i)
    omega
  obtain ⟨D⟩ := exists_decoded S hCard
  refine ⟨recovered basis S D, rfl, ?_⟩
  have h := recovered_field_loss basis C linRead hs hRead sign S D hm hℓ hq hk
  have hK : (1 : ℝ) ≤ sharpBlockConstant 3 := by norm_num [sharpBlockConstant]
  simpa only [max_eq_right hK] using h

theorem formula_short_gap {V : Type} (φ : CNF V) (hφ : 0 < φ.length)
    (h₃ : ∀ c ∈ φ, c.length = 3) (site : V → Fin m → F) (label : F ≃ Fin q)
    (a : Fin 3 → F) (ha : Function.Injective a) (b : Fin 4 → F) (hb : Function.Injective b)
    (hm : 1 ≤ m) (hs : 1 ≤ s) (hq₁ : 3200 * (s + 1) ≤ Fintype.card F)
    (hq₂ : 3200 * (ProjectionPCPSecondLineDecode.outerDegree s + 1) ≤ Fintype.card F)
    (linRead : F →ₗ[Bit] Bit) (hRead : linRead 1 = 1) (hk : 2 ≤ k)
    (S : Strategy (Width k : Name F m φ.length s → Type) ι κ) :
    let C := formulaConfig φ h₃ site label a ha b hb
    let hq : 4 < Fintype.card F := by omega
    let e := endpoint C hm hφ hs hq
    let c := constraint C hm hφ hs hq basis linRead hRead (formulaSigns φ h₃) hk
    ProjectionPCPShortGap.gap φ.unsatVal ≤ shortLoss S e (occurrenceLaw c) c := by
  let C := formulaConfig φ h₃ site label a ha b hb
  have hq : 4 < Fintype.card F := by omega
  obtain ⟨W, _, hShort⟩ :=
    whole_short_transfer basis C linRead hRead (formulaSigns φ h₃) hm hφ hs hq hk S
  have hField := formula_field_soundness φ hφ h₃ site label a ha b hb hm hs hq₁ hq₂
    (readBit linRead) W
  exact ProjectionPCPShortGap.composed_gap le_rfl hField hShort

end Papers.LowTotalDegree.ProjectionPCPShortAnalyticEndpoint
