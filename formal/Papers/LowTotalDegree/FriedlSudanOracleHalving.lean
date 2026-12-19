module

public import Papers.LowTotalDegree.FriedlSudanOracle
public import Papers.LowTotalDegree.FriedlSudanFinish
import Mathlib.Tactic

/-! Translating the bilinear-grid disagreement estimate into quantitative descent. -/

@[expose] public section

namespace Papers.LowTotalDegree.FriedlSudanProof

open Finset EndToEnd TracialSignDecoding FriedlSudanSampling FriedlSudanOracle

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m d : ℕ}

local notation "V" => Fin m → F
local notation "W" => V → F
local notation "C" => code F m d
local notation "hC" => EndToEnd.code_nonempty (F := F) (m := m) d

/-- The bilinear-grid disagreement statement for the chosen oracle, at a low mean error.
This interface isolates the geometric argument from the finite descent. -/
def OracleDisagreement (F : Type) [Field F] [Fintype F] [DecidableEq F] (m d : ℕ) : Prop :=
  ∀ f : (Fin m → F) → F, avg (fun p => avg (fitError d f p)) ≤ 1 / 100 →
    avg (fun x => avg (fun u => avg (fun v =>
      mismatch ((fit d f (x,u)).eval 0) ((fit d f (x,v)).eval 0)))) ≤
      avg (fun p => avg (fitError d f p)) / 2

private theorem corrected_anchor_le (f : W) :
    avg (fun p : V × V => mismatch ((fit d f p).eval 0) (correctOracle d f p.1)) ≤
      avg (fun x => avg (fun u => avg (fun v =>
        mismatch ((fit d f (x,u)).eval 0) ((fit d f (x,v)).eval 0)))) := by
  rw [avg_prod]
  refine avg_mono fun x => ?_
  let err (a : F) := avg (fun v : V => mismatch ((fit d f (x,v)).eval 0) a)
  have hm (u : V) : err (correctOracle d f x) ≤ err ((fit d f (x,u)).eval 0) :=
    correctOracle_optimal d f x _
  calc _ = avg (fun _ : V => err (correctOracle d f x)) := (avg_const _).symm
    _ ≤ avg (fun u : V => err ((fit d f (x,u)).eval 0)) := avg_mono hm
    _ = _ := by
      unfold err
      simp only [fun u v => mismatch_symm ((fit d f (x,v)).eval 0) ((fit d f (x,u)).eval 0)]

/-- The pointwise plurality step for unrestricted directions halves the actual best-test loss,
not just the loss conditional on a randomly parametrized descriptor. -/
theorem halving_of_oracle_disagreement (hm : 1 ≤ m) (hgeom : OracleDisagreement F m d) :
    HalvingStep F m d := by
  classical
  intro f hf hsmall
  let L (f : W) := bestLoss C hC lineLaw f
  let α : ℝ := 1 - 1 / Fintype.card V
  let c := correctOracle d f
  have hα1 : α ≤ 1 := by
    dsimp only [α]
    exact sub_le_self _ (by positivity)
  have hEq (u : W) : avg (fun p => avg (fitError d u p)) = α * L u :=
    fitError_avg_bestLoss hm d u
  have hscaled : α * L f ≤ L f := mul_le_of_le_one_left hf.le hα1
  have hbound : avg (fun p => avg (fitError d f p)) ≤ 1 / 100 := by
    rw [hEq]
    exact hscaled.trans hsmall
  have hHalf := (corrected_anchor_le f).trans (hgeom f hbound)
  have hHalfScaled : avg (fun p : V × V => mismatch ((fit d f p).eval 0) (c p.1)) ≤
      (1 / 2) * avg (fun p => fitError d f p 0) := by
    rw [fitError_anchor_avg]
    linarith
  have hc := contraction_transfer hm d f c hHalfScaled
  have hmove := correctOracle_moves_le d f
  rw [fitError_anchor_avg, hEq] at hmove
  exact ⟨c, by linarith, hmove.trans (mul_le_mul_of_nonneg_left hscaled (by norm_num))⟩

end Papers.LowTotalDegree.FriedlSudanProof
