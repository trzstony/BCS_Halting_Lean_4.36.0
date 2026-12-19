/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/
module

public import MIPRE.TM.Interp.Step

/-! The exact general size and simulation theorems from MIPRE.TM.Interp.Run
(pinned upstream commit 5926bdff5db621f44682a101007ef2fe3ae8d970).
The unrelated game and verifier acceptance layer is not needed here.
The compatibility checkout relocates only the legacy Turing namespace. -/

@[expose] public section

namespace MIPRE.TM.Interp

open MIPRELegacyTuring MultiInputTM Phase MIPRE.Cost MIPRE.Cost.Machine

variable {input : Fin 7 → List Sym}

/-! ## The size of a bounded representation -/

/-- A bound on `sz` from `CfgBound V L P K`. -/
def szBound (V L P K : ℕ) : ℕ := (V + P + 2) + (L * V + L) + K * (V + P + L * V + L + 4) + 1

theorem length_envRepr_le {V L : ℕ} (env : Env) (hL : env.length ≤ L)
    (hV : ∀ v ∈ env, v.size ≤ V) :
    (envRepr env).length ≤ L * V + L := by
  rw [length_envRepr]
  have hsum : (env.map Data.size).sum ≤ L * V := by
    calc (env.map Data.size).sum ≤ (env.map fun _ => V).sum := List.sum_le_sum (fun v hv => hV v hv)
      _ = env.length * V := by simp [List.map_const', List.sum_replicate]
      _ ≤ L * V := Nat.mul_le_mul_right V hL
  omega

theorem length_kontRepr_le {V L P K : ℕ} (k : List Frame) (hK : k.length ≤ K)
    (hf : ∀ f ∈ k, FrameBound V L P f) :
    (kontRepr k).length ≤ K * (V + P + L * V + L + 4) := by
  induction k generalizing K with
  | nil => simp
  | cons f k ih =>
    simp only [List.length_cons] at hK
    have := ih (K := K - 1) (by omega) (fun f' hf' => hf f' (List.mem_cons_of_mem _ hf'))
    have hfr := length_frameRepr_le (hf f List.mem_cons_self)
    rw [kontRepr_cons, List.length_append]
    calc (kontRepr k).length + (frameRepr f).length
        ≤ (K - 1) * (V + P + L * V + L + 4) + (V + P + L * V + L + 4) := by omega
      _ = (K - 1 + 1) * (V + P + L * V + L + 4) := by ring
      _ ≤ K * (V + P + L * V + L + 4) := Nat.mul_le_mul_right _ (by omega)

theorem sz_le {V L P K : ℕ} {m : Machine.Cfg} (h : CfgBound V L P K m) :
    sz m ≤ szBound V L P K := by
  have hc : (ctrlRepr m.ctrl).length ≤ V + P + 2 := by
    cases hm : m.ctrl with
    | ev p =>
      have := h.ctrl_prog p hm
      rw [Prog.esize_eq_size_toData] at this
      simp [ctrlRepr]; omega
    | ret v =>
      have := h.ctrl_val v hm
      simp [ctrlRepr]; omega
  have he := length_envRepr_le m.env h.env_len h.env_val
  have hk := length_kontRepr_le m.kont h.kont_len h.frames
  simp only [sz, szBound]
  omega

/-! ## The simulation of a run -/

/-- The bound on the steps of `U` for one step of the machine, from representations of size at
most `Z` with a scratch tape of length at most `xl`. -/
def stepB (Z xl : ℕ) : ℕ := 100 * (Z + xl + 1) + Z + 30

theorem stepBound_le {m : Machine.Cfg} {Z xl xl' : ℕ} (hZ : sz m ≤ Z) (hx : xl ≤ xl') :
    stepBound m xl ≤ stepB Z xl' := by
  simp only [stepBound, caseBound, stepB]; omega

theorem stepB_mono (Z : ℕ) {xl xl' : ℕ} (hx : xl ≤ xl') : stepB Z xl ≤ stepB Z xl' := by
  simp only [stepB]; omega

theorem costSum_succ (m : Machine.Cfg) (N : ℕ) :
    costSum m (N + 1) = costSum m N + stepCost (Machine.step^[N] m) := by
  rw [costSum_add]; simp [costSum]

theorem costSum_mono (m : Machine.Cfg) {a b : ℕ} (h : a ≤ b) : costSum m a ≤ costSum m b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [costSum_add]; omega

/-- **The simulation**: `N` steps of the machine, none of them from a final configuration, with
their total cost covered by the budget, are simulated by at least `N` and at most
`N · stepB Z (xl + N Z)` steps of `U`. -/
theorem sim_run (Z : ℕ) : ∀ (N : ℕ) (m : Machine.Cfg) (c : Cfg input) (ds : WT → TapeSt) (r : ℕ),
    Desc c (at_ .dispatch 0) ds → RepOf ds m r (ctrlRepr m.ctrl).length (kontRepr m.kont).length →
    (∀ i < N, sz (Machine.step^[i] m) ≤ Z) →
    (∀ i < N, ∀ v, (Machine.step^[i] m).ctrl = .ret v → (Machine.step^[i] m).kont ≠ []) →
    costSum m N ≤ r →
    ∃ n, N ≤ n ∧ n ≤ N * stepB Z ((ds X).l.length + N * Z) ∧ ∃ (c' : Cfg input) (ds' : WT → TapeSt),
      Reach c n c' [] ∧ Desc c' (at_ .dispatch 0) ds' ∧
      RepOf ds' (Machine.step^[N] m) (r - costSum m N) (ctrlRepr (Machine.step^[N] m).ctrl).length
        (kontRepr (Machine.step^[N] m).kont).length ∧
      (ds' X).l.length ≤ (ds X).l.length + N * Z := by
  intro N
  induction N with
  | zero =>
    intro m c ds r hd hr _ _ _
    exact ⟨0, le_rfl, by simp, c, ds, Reach.refl c, hd, by simpa [costSum] using hr, by simp⟩
  | succ N ih =>
    intro m c ds r hd hr hZ hnf hcost
    have hZ0 := hZ 0 (by omega)
    simp only [Function.iterate_zero, id_eq] at hZ0
    have hsucc : costSum m (N + 1) = stepCost m + costSum (Machine.step m) N := rfl
    have hc1 : stepCost m ≤ r := by omega
    obtain ⟨n₁, h1, hn₁, c₁, ds₁, hr₁, hd₁, hrep₁, hxl₁⟩ :=
      step_run hd hr (hnf 0 (by omega)) hc1
    obtain ⟨n₂, hN₂, hn₂, c₂, ds₂, hr₂, hd₂, hrep₂, hxl₂⟩ := ih (Machine.step m) c₁ ds₁
      (r - stepCost m) hd₁ hrep₁
      (fun i hi => by simpa [Function.iterate_succ_apply] using hZ (i + 1) (by omega))
      (fun i hi => by simpa [Function.iterate_succ_apply] using hnf (i + 1) (by omega))
      (by omega)
    refine ⟨n₁ + n₂, by omega, ?_, c₂, ds₂, (hr₁.trans hr₂).cast_out (by simp), hd₂, ?_, ?_⟩
    · have hxb : (ds₁ X).l.length + N * Z ≤ (ds X).l.length + (N + 1) * Z := by
        rw [Nat.succ_mul]; omega
      have hb₁ : n₁ ≤ stepB Z ((ds X).l.length + (N + 1) * Z) :=
        hn₁.trans (stepBound_le hZ0 (by rw [Nat.succ_mul]; omega))
      have hb₂ : n₂ ≤ N * stepB Z ((ds X).l.length + (N + 1) * Z) :=
        hn₂.trans (Nat.mul_le_mul_left _ (stepB_mono Z hxb))
      calc n₁ + n₂ ≤ stepB Z ((ds X).l.length + (N + 1) * Z) +
            N * stepB Z ((ds X).l.length + (N + 1) * Z) := by omega
        _ = (N + 1) * stepB Z ((ds X).l.length + (N + 1) * Z) := by ring
    · rw [Function.iterate_succ_apply, hsucc, ← Nat.sub_sub]
      exact hrep₂
    · rw [Nat.succ_mul]; omega

end MIPRE.TM.Interp
