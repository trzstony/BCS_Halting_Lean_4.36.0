module

public import Papers.LowTotalDegree.TupleNativeMIPREFinalEntry
import Mathlib.Tactic

/-! The exact final-entry control occurs at most once. The published final
check never returns to its entry and has only the following finite successor
controls; tape contents are unrestricted. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open MIPRELegacyTuring.MultiInputTM MIPRE.TM.Interp

def nativeMIPREPostFinal : List (Option Ctl) :=
  [none, at_ .final 1, at_ .finalA 0, at_ .finalA 1, at_ .finalA 2,
    at_ .finalB 0, at_ .finalB 1, at_ .finalB 2, at_ .accept 0, at_ .accept 1]

private theorem nativeMIPREFinalAny_step {inputs : Fin 7 → List Sym}
    (c : MIPRE.TM.Interp.Cfg inputs)
    (h : c.state = at_ .final 0 ∨ c.state ∈ nativeMIPREPostFinal) :
    (U.step c).state ∈ nativeMIPREPostFinal := by
  have hinstr0 : instrAt .final 0 = .branch C (some .one) .finalA := rfl
  have hinstr1 : instrAt .final 1 = .halt := rfl
  have hA0 : instrAt .finalA 0 = .move C true := rfl
  have hA1 : instrAt .finalA 1 = .branch C (some .zero) .finalB := rfl
  have hA2 : instrAt .finalA 2 = .halt := rfl
  have hB0 : instrAt .finalB 0 = .move C true := rfl
  have hB1 : instrAt .finalB 1 = .branch C (some .zero) .accept := rfl
  have hB2 : instrAt .finalB 2 = .halt := rfl
  have hY0 : instrAt .accept 0 = .emit .one := rfl
  have hY1 : instrAt .accept 1 = .halt := rfl
  simp only [nativeMIPREPostFinal, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h
  · rw [MIPRE.TM.Interp.step_eq c h]
    by_cases hh : c.workTapeSymbols C = some .one
    · have hn : (U.step c).state = at_ .finalA 0 := by
        rw [MIPRE.TM.Interp.step_eq c h]
        simp only [at_, applyAct, actOf, hinstr0, execInstr, hh, ite_true]
        rfl
      rw [MIPRE.TM.Interp.step_eq c h] at hn
      rw [hn]
      simp [nativeMIPREPostFinal]
    · have hn : (U.step c).state = at_ .final 1 := by
        rw [MIPRE.TM.Interp.step_eq c h]
        simp only [at_, applyAct, actOf, hinstr0, execInstr, hh, ite_false]
        rfl
      rw [MIPRE.TM.Interp.step_eq c h] at hn
      rw [hn]
      simp [nativeMIPREPostFinal]
  · rw [step_of_halt h]
    rw [h]
    simp [nativeMIPREPostFinal]
  · have he : (U.step c).state = none := by
      rw [MIPRE.TM.Interp.step_eq c h]
      rfl
    simp [he, nativeMIPREPostFinal]
  · have he : (U.step c).state = at_ .finalA 1 := by
      rw [MIPRE.TM.Interp.step_eq c h]
      rfl
    simp [he, nativeMIPREPostFinal]
  · by_cases hh : c.workTapeSymbols C = some .zero
    · have he : (U.step c).state = at_ .finalB 0 := by
        rw [MIPRE.TM.Interp.step_eq c h]
        simp only [at_, applyAct, actOf, hA1, execInstr, hh, ite_true]
        rfl
      simp [he, nativeMIPREPostFinal]
    · have he : (U.step c).state = at_ .finalA 2 := by
        rw [MIPRE.TM.Interp.step_eq c h]
        simp only [at_, applyAct, actOf, hA1, execInstr, hh, ite_false]
        rfl
      simp [he, nativeMIPREPostFinal]
  · have he : (U.step c).state = none := by
      rw [MIPRE.TM.Interp.step_eq c h]
      rfl
    simp [he, nativeMIPREPostFinal]
  · have he : (U.step c).state = at_ .finalB 1 := by
      rw [MIPRE.TM.Interp.step_eq c h]
      rfl
    simp [he, nativeMIPREPostFinal]
  · by_cases hh : c.workTapeSymbols C = some .zero
    · have he : (U.step c).state = at_ .accept 0 := by
        rw [MIPRE.TM.Interp.step_eq c h]
        simp only [at_, applyAct, actOf, hB1, execInstr, hh, ite_true]
        rfl
      simp [he, nativeMIPREPostFinal]
    · have he : (U.step c).state = at_ .finalB 2 := by
        rw [MIPRE.TM.Interp.step_eq c h]
        simp only [at_, applyAct, actOf, hB1, execInstr, hh, ite_false]
        rfl
      simp [he, nativeMIPREPostFinal]
  · have he : (U.step c).state = none := by
      rw [MIPRE.TM.Interp.step_eq c h]
      rfl
    simp [he, nativeMIPREPostFinal]
  · have he : (U.step c).state = at_ .accept 1 := by
      rw [MIPRE.TM.Interp.step_eq c h]
      rfl
    simp [he, nativeMIPREPostFinal]
  · have he : (U.step c).state = none := by
      rw [MIPRE.TM.Interp.step_eq c h]
      rfl
    simp [he, nativeMIPREPostFinal]

private theorem nativeMIPREPostFinal_ne : at_ .final 0 ∉ nativeMIPREPostFinal := by decide

theorem nativeMIPREFinalEntry_unique {inputs : Fin 7 → List Sym}
    {c : MIPRE.TM.Interp.Cfg inputs} {a b : ℕ} (ha : (U.configs c a).state = at_ .final 0)
    (hb : (U.configs c b).state = at_ .final 0) : a = b := by
  suffices hle : ∀ {n m}, (U.configs c n).state = at_ .final 0 →
      (U.configs c m).state = at_ .final 0 → n ≤ m by
    exact Nat.le_antisymm (hle ha hb) (hle hb ha)
  intro n m hn hm
  by_contra hh
  have hlt : m < n := by omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
  have hmem (i : ℕ) : (U.configs (U.configs c m) (i + 1)).state ∈ nativeMIPREPostFinal := by
    induction i with
    | zero =>
        rw [configs_succ_eq_step', configs_zero]
        exact nativeMIPREFinalAny_step _ (Or.inl hm)
    | succ i ih =>
        rw [configs_succ_eq_step']
        exact nativeMIPREFinalAny_step _ (Or.inr ih)
  have he : n = m + (k + 1) := by omega
  rw [he, configs_add] at hn
  exact nativeMIPREPostFinal_ne (hn ▸ hmem k)

end Papers.LowTotalDegree.Tuple
