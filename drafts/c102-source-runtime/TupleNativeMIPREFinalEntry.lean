module

public import Papers.LowTotalDegree.TupleNativeMIPREPreparedRun
public import MIPRE.TM.Interp.Step
import Mathlib.Tactic

/-! The original interpreter's entry to its final Boolean check already has the
entire value on the control tape, not just the Boolean value of that check. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open MIPRELegacyTuring MIPRE.TM.Interp MIPRE.Cost MIPRE.Cost.Machine

/-- The actual original dispatcher reaches the final routine in exactly `v.size + 7`
steps, with its head on the first bit of the return tree. -/
theorem nativeMIPREFinalEntry {inputs : Fin 7 → List Sym} {c : MIPRE.TM.Interp.Cfg inputs}
    {ds : WT → TapeSt} (hd : Desc c (at_ .dispatch 0) ds)
    {v : Data} {env : Env} {r : ℕ}
    (hr : RepOf ds ⟨.ret v, env, []⟩ r (ctrlRepr (.ret v)).length (kontRepr []).length) :
    ∃ c' g, Reach c (v.size + 7) c' [] ∧ CDesc c' (at_ .final 0) ⟨.one :: (S v ++ g), 1⟩ := by
  obtain ⟨g, hds⟩ := hr.eq
  rw [hds] at hd
  norm_ds at hd
  obtain ⟨c₁, hr₁, hd₁⟩ := D_rewind rfl (by decide) hd (by simp)
  norm_ds at hr₁ hd₁
  obtain ⟨c₂, hr₂, hd₂⟩ := D_branch_not rfl (by decide) hd₁ (by simp)
  obtain ⟨c₃, hr₃, hd₃⟩ := D_move_right rfl (by decide) hd₂
  norm_ds at hd₃
  obtain ⟨c₄, hr₄, hs₄, hu₄, hK₄, hKp₄⟩ := exec_move (t := K) (dir := false) rfl
    (by decide) c₃ hd₃.state
  have hread : c₄.workTapes K (c₄.workTapePos K) = none := by
    rw [hK₄, hKp₄, hd₃.pos K]
    exact (hd₃.tape K).before _ (by simp)
  obtain ⟨c₅, hr₅, hs₅, _, hall₅⟩ := exec_branch_taken (t := K) (s := none)
    (target := .final) rfl c₄ hs₄ hread
  refine ⟨c₅, g, ?_, hs₅, ?_⟩
  · simpa only [List.nil_append] using (((hr₁.trans hr₂).trans hr₃).trans hr₄).trans hr₅
  · have h := hd₃.tape C
    simp only [Function.update_self] at h
    exact h.of_same ((hall₅ C).1.trans (hu₄.tapes (d := C) (by decide)))
      (((hall₅ C).2.trans (hu₄.pos (d := C) (by decide))).trans (by rw [hd₃.pos C]; rfl))

end Papers.LowTotalDegree.Tuple
