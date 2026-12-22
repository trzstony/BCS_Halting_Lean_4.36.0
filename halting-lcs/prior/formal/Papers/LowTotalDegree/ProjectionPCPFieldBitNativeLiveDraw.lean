module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeDrawDenominator
import Mathlib.Tactic

/-! The literal allowed field-draw support is exactly its positive
rational support. No extra filtering or change of mass is required. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitNativeLiveDraw

open Finset BCSHalting LocalVerifierSampler
open ProjectionPCPFieldSampler ProjectionPCPFieldBitDraw ProjectionPCPFieldBitDrawMass
open ProjectionPCPFieldBitTicketDenominators ProjectionPCPFieldBitNativeDrawDenominator

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m ℓ q s : ℕ}
variable (C : Config F m ℓ q)

theorem uniformDen_pos {A : Type} [DecidableEq A] (u : Finset A) (a : A) (h : a ∈ u) :
    0 < uniformDenominator u a := by
  rw [uniformDenominator, ite_eq_left h]
  exact card_pos.mpr ⟨a, h⟩

theorem jobDen_pos (hm : 0 < m) (hℓ : 0 < ℓ) (j : Job F m ℓ) :
    0 < jobDenominator j := by
  cases j
  · let _ := line_nonempty (F := F) hm
    exact Nat.mul_pos (by decide) Fintype.card_pos
  · exact Nat.mul_pos (Nat.mul_pos (by decide) hℓ) Fintype.card_pos

theorem drawDen_pos (hm : 0 < m) (hℓ : 0 < ℓ) (r : Draw F m ℓ s) (hr : allowed C r) :
    0 < drawDenominator C r := by
  cases r with
  | line j l t =>
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (jobDen_pos hm hℓ j))
      (uniformDen_pos _ l (mem_univ _))) (uniformDen_pos _ t (mem_univ _))
  | inner j t w u =>
    exact Nat.mul_pos
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (jobDen_pos hm hℓ j))
        (uniformDen_pos _ t hr.1)) (uniformDen_pos _ w (mem_univ _)))
      (uniformDen_pos _ u hr.2)
  | outer j t w =>
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (jobDen_pos hm hℓ j))
      (uniformDen_pos _ t hr)) (uniformDen_pos _ w (mem_univ _))

theorem drawMass_pos_iff (hm : 0 < m) (hℓ : 0 < ℓ) (r : Draw F m ℓ s) :
    0 < drawMass C r ↔ allowed C r := by
  refine ⟨positiveDraw_allowed C r, fun hr => ?_⟩
  rw [drawMass_inv]
  apply inv_pos.mpr
  exact_mod_cast drawDen_pos C hm hℓ r hr

end Papers.LowTotalDegree.ProjectionPCPFieldBitNativeLiveDraw
