import SeparatorPeriodicFill
import SeparatorWindowCompiler

/-! The exact machine-level contract of the separator-window compiler.
The left-end mark is the only nonblank cell at initialization; the successful
run never crosses the left boundary and accepts back at that boundary. -/

namespace HaltingLCS.NormalizedMachineBridge

open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.DesignatedCorner HaltingLCS.SeparatorTableau HaltingLCS.SeparatorPeriodicFill
open HaltingLCS.SeparatorWindowCompiler
open Turing TableauTM0

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]

def LeftReturningRun (M : TM0.Machine Γ Λ) (left : Γ) : Prop :=
  ∃ t : ℕ, TM0.step M (history M [left] t) = none ∧
    headHistory M [left] 0 t = 0 ∧ ∀ n ≤ t, 0 ≤ headHistory M [left] 0 n

theorem nextPosition_translate (M : TM0.Machine Γ Λ) (c : TM0.Cfg Γ Λ) (x a : ℤ) :
    nextPosition M c (x + a) = nextPosition M c x + a := by
  unfold nextPosition
  split <;> omega

theorem headHistory_translate (M : TM0.Machine Γ Λ) (input : List Γ) (x a : ℤ) (t : ℕ) :
    headHistory M input (x + a) t = headHistory M input x t + a := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [headHistory, ih, nextPosition_translate]

theorem left_returning_of_rectangle {M : TM0.Machine Γ Λ} {left : Γ}
    {lo hi : ℤ} {height : ℕ} {rows : ℕ → ℤ → Cell Γ Λ}
    (R : AcceptingRectangle M left lo hi height rows) : LeftReturningRun M left := by
  have htrans (t : ℕ) : headHistory M [left] lo t = headHistory M [left] 0 t + lo := by
    simpa only [zero_add] using headHistory_translate M [left] 0 lo t
  obtain ⟨hreturn, hhalt⟩ := R.accepts_at_left
  refine ⟨height, hhalt, ?_, ?_⟩
  · rw [htrans] at hreturn
    omega
  · intro t ht
    have hpos := (R.decode t ht).1.1
    change lo ≤ headHistory M [left] lo t at hpos
    rw [htrans] at hpos
    omega

theorem rectangle_of_left_returning {M : TM0.Machine Γ Λ} {left : Γ}
    (h : LeftReturningRun M left) :
    ∃ lo hi t rows, AcceptingRectangle M left lo hi t rows := by
  obtain ⟨t, hhalt, hreturn, hleft⟩ := h
  let rows (n : ℕ) (i : ℤ) :=
    encodeCell (history M [left] n) (headHistory M [left] 0 n) i
  have hmem (n : ℕ) (hn : n ≤ t) :
      0 ≤ headHistory M [left] 0 n ∧ headHistory M [left] 0 n ≤ (t : ℤ) := by
    have hright := (headHistory_bound M [left] 0 n).2
    exact ⟨hleft n hn, by omega⟩
  let R := realized_rectangle M [left] 0 0 t t hmem hhalt
  have hnonempty : (0 : ℤ) ≤ t := Int.natCast_nonneg t
  refine ⟨0, t, t, rows, hnonempty, R.bottom, R.guard, R.step, ?_, R.top 0 le_rfl hnonempty⟩
  change (encodeCell (history M [left] t) (headHistory M [left] 0 t) 0).2.isSome = true
  rw [hreturn, encodeCell_head]
  rfl

theorem marked_plane_iff_left_returning (M : TM0.Machine Γ Λ) (left : Γ) :
    MarkedPlane M left ↔ LeftReturningRun M left :=
  (marked_plane_iff_rectangle M left).trans
    ⟨fun ⟨_, _, _, _, R⟩ => left_returning_of_rectangle R, rectangle_of_left_returning⟩

variable [DecidableEq Γ] [DecidableEq Λ] [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]

theorem designated_tiling_iff_left_returning (M : TM0.Machine Γ Λ) (left : Γ) :
    HasDesignatedPeriodicTiling (tiles M left) (marks M left) ↔ LeftReturningRun M left :=
  (designated_iff_marked_plane M left).trans (marked_plane_iff_left_returning M left)

/-- This takes only machine normalization as an input, not correctness of
any designated tiling compiler. -/
theorem designated_tiling_iff_halts_of_normalized (M : TM0.Machine Γ Λ) (left : Γ)
    (hnorm : ∀ t : ℕ, TM0.step M (history M [left] t) = none →
      headHistory M [left] 0 t = 0 ∧ ∀ n ≤ t, 0 ≤ headHistory M [left] 0 n) :
    HasDesignatedPeriodicTiling (tiles M left) (marks M left) ↔ (TM0.eval M [left]).Dom := by
  refine ⟨halts_of_designated_tiling M left, ?_⟩
  intro hh
  obtain ⟨t, ht⟩ := (terminal_iterate_iff_dom M [left]).2 hh
  exact (designated_tiling_iff_left_returning M left).2 ⟨t, ht, hnorm t ht⟩

/-- The literal initial algebra witness for a machine satisfying the left-end
normalization contract. The finite-image and local-window proofs compose
without using the old unmarked Robinson compiler. -/
theorem left_returning_iff_finite_marked_model (M : TM0.Machine Γ Λ) (left : Γ) :
    LeftReturningRun M left ↔
      ∃ (R : Type) (_ : Ring R) (_ : Algebra (ZMod 2) R) (_ : Finite R)
        (φ : FreeAlgebra (ZMod 2) (TilingGenerator (tiles M left).length) →ₐ[ZMod 2] R),
        φ (markExpression (marks M left)).polynomial ≠ 0 ∧
        ∀ p ∈ tilingRelators (tiles M left), φ p.polynomial = 0 :=
  (designated_tiling_iff_left_returning M left).symm.trans
    (designated_periodic_iff_finite_relator_model (tiles M left) (marks M left))

end HaltingLCS.NormalizedMachineBridge

#print axioms HaltingLCS.NormalizedMachineBridge.rectangle_of_left_returning
#print axioms HaltingLCS.NormalizedMachineBridge.designated_tiling_iff_left_returning
#print axioms HaltingLCS.NormalizedMachineBridge.designated_tiling_iff_halts_of_normalized
#print axioms HaltingLCS.NormalizedMachineBridge.left_returning_iff_finite_marked_model
