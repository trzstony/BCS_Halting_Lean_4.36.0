module

public import Papers.LowTotalDegree.ProjectionPCPShortAnalyticEndpoint
public import Papers.LowTotalDegree.ProjectionPCPShortExplicitPerfect
public import Papers.LowTotalDegree.ProjectionPCPShortExplicitValue
public import Papers.LowTotalDegree.ProjectionPCPShortGameLaw
import Mathlib.Tactic

/-! Perfect classical completeness and the uniform entangled gap of the
actual finite, rational two-bit/one-bit projection game. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPShortExplicitEndpoint

open Cslib.Logic.PL
open ProjectionPCPShortTables
open ProjectionPCPFieldSampler ProjectionPCPFieldFromFormula
open ProjectionPCPFieldBitExplicitGame ProjectionPCPFieldBitClauses
open ProjectionPCPShortExplicitPerfect ProjectionPCPShortExplicitValue
open QuantumParallelRepetition

variable {F V : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra Bit F]
variable {m q s k : ℕ}
variable (φ : CNF V) (hφ : 0 < φ.length)
    (h₃ : ∀ c ∈ φ, c.length = 3) (site : V → Fin m → F) (label : F ≃ Fin q)
    (a : Fin 3 → F) (ha : Function.Injective a) (b : Fin 4 → F) (hb : Function.Injective b)
    (hm : 1 ≤ m) (hs : 1 ≤ s)
    (basis : F ≃ₗ[Bit] (Fin k → Bit)) (linRead : F →ₗ[Bit] Bit)
    (hRead : linRead 1 = 1) (hk : 2 ≤ k) (hq : 4 < Fintype.card F)

local notation "C" => formulaConfig φ h₃ site label a ha b hb
local notation "signs" => formulaSigns φ h₃
local notation "G" => game basis C linRead hs hRead signs hk hm hφ hq

set_option maxHeartbeats 5000000 in
-- Elaboration matches the two dependent losses on the original strategy spaces.
theorem finite_gap (hq₁ : 3200 * (s + 1) ≤ Fintype.card F)
    (hq₂ : 3200 * (ProjectionPCPSecondLineDecode.outerDegree s + 1) ≤ Fintype.card F) :
    entangledValue G ≤ 1 - ProjectionPCPShortGap.gap φ.unsatVal := by
  classical
  unfold entangledValue
  refine csSup_le ⟨_, ⟨deterministic G (fun _ => 0) (fun _ => 0), rfl⟩⟩ ?_
  rintro _ ⟨T, rfl⟩
  let S := extended basis C linRead hs hRead signs hk hm hφ hq T
  have hg := ProjectionPCPShortAnalyticEndpoint.formula_short_gap basis φ hφ h₃ site
    label a ha b hb hm hs hq₁ hq₂ linRead hRead hk S
  dsimp only at hg
  rw [ProjectionPCPShortGameLaw.exact_short_loss C hs hm hφ hq basis linRead hRead signs hk S] at hg
  have he := exact_visible_loss basis C linRead hs hRead signs hk hm hφ hq T
  rw [he] at hg
  linarith

end Papers.LowTotalDegree.ProjectionPCPShortExplicitEndpoint
