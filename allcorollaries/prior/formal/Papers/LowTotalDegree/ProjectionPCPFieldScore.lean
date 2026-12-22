module

public import Papers.LowTotalDegree.ProjectionPCPFieldFromFormula
import Mathlib.Tactic

/-! The deterministic witnesses win with probability one in the exact
three-branch field law. Nonemptiness is verified for every sampler
rather than silently averaging over an empty support. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFieldScore

open Finset EndToEnd
open BCSHalting LocalVerifierSampler
open ProjectionPCPCurves ProjectionPCPFieldSampler ProjectionPCPFieldChecks
open ProjectionPCPFieldFromFormula
open scoped BigOperators

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m ℓ q s : ℕ}
variable (C : Config F m ℓ q)

theorem outer_nonempty (hRoom : 4 < Fintype.card F) (j : Job F m ℓ) :
    (outerParameters C j).Nonempty := by
  cases j with
  | inl l => exact univ_nonempty
  | inr jw =>
    apply card_pos.mp
    rw [outerParameters, card_outside _ C.outerInjective]
    omega

theorem inner_nonempty (hRoom : 4 < Fintype.card F) (j : Job F m ℓ) :
    (innerAllowed C j).Nonempty := by
  apply card_pos.mp
  rw [innerAllowed, card_outside _ (innerParameters_injective C j)]
  exact Nat.sub_pos_of_lt (by cases j <;> simp [innerCount] <;> omega)

theorem fieldAverage_one (hm : 0 < m) (hℓ : 0 < ℓ) (hs : 0 < s) (hq : 4 < Fintype.card F) :
    fieldAverage (s := s) C (fun _ _ _ => 1) (fun _ _ _ _ => 1) (fun _ _ _ => 1) = 1 := by
  let _ : Nonempty (Fin ℓ) := ⟨⟨0, hℓ⟩⟩
  obtain ⟨l, hl⟩ := lines_nonempty (F := F) (m := m) hm
  let _ : Nonempty (Line F m) := ⟨⟨l, hl⟩⟩
  obtain ⟨r, hr⟩ := lines_nonempty (F := F) (m := s) hs
  let _ : Nonempty (Line F s) := ⟨⟨r, hr⟩⟩
  unfold fieldAverage lineAverage innerAverage curveAverage jobAverage
  simp_rw [Finset.expect_const (inner_nonempty C hq _), Finset.expect_const (outer_nonempty C hq _),
    Fintype.expect_const]
  norm_num

def classicalWin (read : F → Bool) (signs : Fin ℓ → Fin 3 → Bool)
    (A : AliceQuestion F m ℓ s → Answer F s) (B : BobQuestion F m ℓ s → F) : ℝ :=
  fieldAverage C
    (fun j l t =>
      let q := lineQuestions j l (CanonicalVerifierLines.point C.labels l t)
      if lineAccept (A q.1) t (B q.2) then 1 else 0)
    (fun j t w u =>
      let q := innerQuestions C j t w u
      if innerAccept C read signs j (A q.1) u (B q.2) then 1 else 0)
    (fun j t w =>
      let q := outerQuestions C j t w
      if outerAccept C read signs j (A q.1) (B q.2) then 1 else 0)

theorem perfect_classicalWin (hm : 0 < m) (hℓ : 0 < ℓ) (hs : 0 < s)
    (hq : 4 < Fintype.card F) (read : F → Bool) (signs : Fin ℓ → Fin 3 → Bool)
    (h : Perfect C s read signs) :
    ∃ A B, classicalWin (s := s) C read signs A B = 1 := by
  obtain ⟨A, B, h₁, h₂, h₃⟩ := h
  refine ⟨A, B, ?_⟩
  unfold classicalWin
  simp only
  simp_rw [h₁, h₂, h₃, ite_true]
  exact fieldAverage_one C hm hℓ hs hq

end Papers.LowTotalDegree.ProjectionPCPFieldScore
