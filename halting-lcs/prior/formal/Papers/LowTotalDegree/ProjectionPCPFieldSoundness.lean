module

public import Papers.LowTotalDegree.ProjectionPCPGlobalClauseBudget
public import Papers.LowTotalDegree.ProjectionPCPFieldFromFormula
public import Papers.LowTotalDegree.ProjectionPCPClauseLaw
import Mathlib.Tactic

/-! Soundness of the manuscript's first, polynomial-answer verifier.
The global outer decoder induces an assignment independent of the
sampled clause, giving the original 5000 K² loss bound. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFieldSoundness

open BCSHalting
open Finset Cslib.Quantum Cslib.Logic.PL EndToEnd
open ProjectionPCPClause ProjectionPCPClauseLaw
open ProjectionPCPFieldSampler ProjectionPCPFieldChecks ProjectionPCPFieldFromFormula
open ProjectionPCPFirstLineDecode ProjectionPCPFirstCurveBound
open ProjectionPCPSecondLineDecode ProjectionPCPFieldRecovery
open ProjectionPCPOuterClauseChain ProjectionPCPOuterClauseEvents
open ProjectionPCPClauseBudget ProjectionPCPGlobalClauseBudget ProjectionPCPErrorBudget
open scoped BigOperators

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m ℓ q s : ℕ}
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
local notation "Outer" => (Fin m → F)

variable (C : Config F m ℓ q) (S : Strategy F m ℓ s ι κ)

theorem global_clause_lower (γ : ℝ) (read : F → Bool) (signs : Fin ℓ → Fin 3 → Bool)
    (B : POVM (Outer → F) κ)
    (h : ∀ g : Outer → F, γ ≤
      𝔼 i : Fin ℓ, if globalClauseOK C read signs i g = false then (1 : ℝ) else 0) :
    γ ≤ 𝔼 i : Fin ℓ, globalClauseFailure C S read signs B i := by
  unfold globalClauseFailure
  rw [Finset.expect_sum_comm]
  calc
    γ = ∑ g, γ * rightMass S.state B g := by
      rw [← Finset.mul_sum, rightMass_sum _ S.normalized, mul_one]
    _ ≤ _ := by
      refine sum_le_sum fun g _ => ?_
      have hh := mul_le_mul_of_nonneg_right (h g) (rightMass_nonneg _ S.positive B g)
      rw [Finset.expect_mul] at hh
      simpa only [ite_mul, one_mul, zero_mul] using hh

theorem field_loss_from_clause_lower (hm : 1 ≤ m) (hℓ : 0 < ℓ) (hs : 1 ≤ s)
    (hInnerSize : 3200 * (s + 1) ≤ Fintype.card F)
    (hOuterSize : 3200 * (outerDegree s + 1) ≤ Fintype.card F)
    (γ : ℝ) (read : F → Bool) (signs : Fin ℓ → Fin 3 → Bool)
    (hLower : ∀ g : Outer → F, γ ≤
      𝔼 i : Fin ℓ, if globalClauseOK C read signs i g = false then (1 : ℝ) else 0) :
    γ ≤ 5000 * sharpBlockConstant 100 ^ 2 * fieldLoss C S read signs := by
  have hq : 4 < Fintype.card F := by omega
  have hq' : 3 < Fintype.card F := by omega
  have hRoom : 6 * outerDegree s ≤ Fintype.card F - 3 := by omega
  obtain ⟨P, Q, _, _, hP, hQ, _, hPair, hPoly⟩ :=
    curve_polynomial_bound C S hs hInnerSize read signs
  obtain ⟨hCross, A, B, _, _, _, hB, hPoint, hOuterPair, _⟩ :=
    outer_recovery_of_first C S hm hq hOuterSize read signs P Q hP hQ hPair hPoly
  have hOuter := clause_outer_point_budget C S P A B hℓ hq' read signs hCross hPoint hOuterPair
  have hInner := clause_failure_39 C S hq read signs P Q hQ hPair hPoly
  have hGlobal := globalClauseBudget C S read signs P Q B hP hB hRoom hq'
  have hLow := global_clause_lower C S γ read signs B hLower
  have hK : 1 ≤ sharpBlockConstant 100 := by norm_num [sharpBlockConstant]
  obtain ⟨h₁, h₂, h₃⟩ := loss_nonneg C S read signs
  have hSum := losses_sum C S read signs
  have hE : 0 ≤ fieldLoss C S read signs := by linarith only [h₁, h₂, h₃, hSum]
  have hBudget := (outer_field_budget hK hE).2
  linarith only [hLow, hGlobal, hInner, hOuter, hBudget]

theorem formula_field_soundness {V : Type} (φ : CNF V) (hφ : 0 < φ.length)
    (h₃ : ∀ c ∈ φ, c.length = 3) (site : V → Outer) (e : F ≃ Fin q)
    (a : Fin 3 → F) (ha : Function.Injective a) (b : Fin 4 → F) (hb : Function.Injective b)
    (hm : 1 ≤ m) (hs : 1 ≤ s) (hq₁ : 3200 * (s + 1) ≤ Fintype.card F)
    (hq₂ : 3200 * (outerDegree s + 1) ≤ Fintype.card F) (read : F → Bool)
    (S₀ : Strategy F m φ.length s ι κ) :
    φ.unsatVal ≤ 5000 * sharpBlockConstant 100 ^ 2 *
      fieldLoss (formulaConfig φ h₃ site e a ha b hb) S₀ read (formulaSigns φ h₃) := by
  apply field_loss_from_clause_lower _ _ hm hφ hs hq₁ hq₂
  intro g
  let σ (v : V) := read (g (site v))
  have h (i : Fin φ.length) :
      globalClauseOK (formulaConfig φ h₃ site e a ha b hb) read
        (formulaSigns φ h₃) i g = false ↔
        ∀ k, σ (table φ h₃ i k).1 ≠ (table φ h₃ i k).2 := by
    simp only [globalClauseOK, formulaConfig, formulaSigns, σ]
    constructor
    · intro h k hk
      exact @of_decide_eq_false _ _ h ⟨k, hk⟩
    · intro h
      exact @decide_eq_false _ _ (fun ⟨k, hk⟩ => h k hk)
  simp_rw [h]
  exact unsatVal_le_table_reject φ h₃ σ

end Papers.LowTotalDegree.ProjectionPCPFieldSoundness
