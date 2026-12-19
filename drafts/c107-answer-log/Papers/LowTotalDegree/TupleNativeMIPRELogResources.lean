/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the MIPRE-formalization LICENSE.
The interpreter-budget proof is adapted from MIPRE/TM/CookLevin/Params.lean,
and the fixed-tape proof from MIPRE/TM/CookLevin/Assemble.lean.
-/
module

public import MIPRE.TM.CookLevin.Padded
import Mathlib.Tactic

/-! The manuscript's ceiling-log promise suffices for the original Cook–Levin
resource estimates without modifying its time bound or machine. -/

@[expose] public section

namespace MIPRE.TM.CookLevin.Desc

open Interp SAT Cost

/-- The same valid inputs but with the manuscript's ceiling logarithm. -/
structure LogValid (D : Prog) (n T Q σ : ℕ) (x y : BitStr) : Prop where
  q_le : Q ≤ T
  logn_le : 2 * Nat.clog 2 n ≤ T
  size_le : esize D ≤ σ
  x_le : x.length ≤ Q
  y_le : y.length ≤ Q

variable {D : Prog} {n T Q σ : ℕ} {x y : BitStr}

/-- The published bit-length variant remains available and implies the new promise. -/
theorem logValid_of_valid (hV : Valid D n T Q σ x y) : LogValid D n T Q σ x y := by
  have hn : Nat.clog 2 n ≤ Nat.size n :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2 (Nat.lt_size_self n).le
  exact ⟨hV.q_le, (Nat.mul_le_mul_left 2 hn).trans hV.logn_le, hV.size_le, hV.x_le, hV.y_le⟩

/-- A power-of-two index admitted by the literal promise. -/
theorem logValid_powerOfTwo_example (D : Prog) : LogValid D 8 6 0 (esize D) [] [] :=
  ⟨by decide, by decide, le_rfl, by decide, by decide⟩

/-- The example does not satisfy the old bit-length hypothesis. -/
theorem not_valid_powerOfTwo_example (D : Prog) : ¬ Valid D 8 6 0 (esize D) [] [] :=
  fun h => (by decide : ¬ 2 * Nat.size 8 ≤ 6) h.logn_le

theorem LogValid.bitIndex_le (hV : LogValid D n T Q σ x y) :
    2 * Nat.size n ≤ T + 2 := by
  have hsize : Nat.size n ≤ Nat.clog 2 n + 1 := by
    apply Nat.size_le.2
    calc n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) _
      _ < 2 ^ (Nat.clog 2 n + 1) := by
        rw [pow_succ]
        have hp : 0 < 2 ^ Nat.clog 2 n := Nat.two_pow_pos _
        omega
  have h := hV.logn_le
  omega

theorem LogValid.natIndex_le_small (hV : LogValid D n T Q σ x y) (hT : T ≤ 1) :
    esize n ≤ 5 := by
  have h := hV.bitIndex_le
  have hs := esize_nat_le n
  omega

theorem LogValid.natIndex_le_run (hV : LogValid D n T Q σ x y) :
    esize n ≤ 3 * (T + σ + 1) := by
  by_cases hT : T ≤ 1
  · have hn := hV.natIndex_le_small hT
    have hσ := hV.size_le
    have hd := esize_pos D
    omega
  · have h := hV.bitIndex_le
    have hs := esize_nat_le n
    omega

theorem LogValid.natIndex_le_tape (hV : LogValid D n T Q σ x y) (hT : 1 ≤ T) :
    esize n ≤ 4 * T + 1 := by
  by_cases hsmall : T ≤ 1
  · have hn := hV.natIndex_le_small hsmall
    omega
  · have h := hV.bitIndex_le
    have hs := esize_nat_le n
    omega

section RunBound

variable (D : Prog) (n T Q σ : ℕ) (x y a b : BitStr)

/-- **A fifth-power majorant of the run bound of the interpreter machine** under the validity
hypotheses and `|a|, |b| ≤ T`. -/
theorem runBound_le_relaxed (hV : LogValid D n T Q σ x y)
    (ha : a.length ≤ T) (hb : b.length ≤ T) :
    runBound D n x y a b T ≤ 400000 * (T + σ + 1) ^ 5 := by
  set M := T + σ + 1 with hM
  clear_value M
  have h1 : 1 ≤ M := by omega
  have hM1 : M ^ 1 = M := pow_one M
  have hTM : T ≤ 1 * M ^ 1 := by rw [hM1]; omega
  have hσM : σ ≤ 1 * M ^ 1 := by rw [hM1]; omega
  -- the sizes of the pieces of the input
  have hD : esize D ≤ 1 * M ^ 1 := by rw [hM1]; have := hV.size_le; omega
  have hn : esize n ≤ 3 * M ^ 1 := by
    rw [hM1]
    simpa only [← hM] using hV.natIndex_le_run
  have hx : esize x ≤ 5 * M ^ 1 := by
    rw [hM1]
    have h2 := esize_bitStr_le x
    have h3 := hV.x_le
    have h4 := hV.q_le
    omega
  have hy : esize y ≤ 5 * M ^ 1 := by
    rw [hM1]
    have h2 := esize_bitStr_le y
    have h3 := hV.y_le
    have h4 := hV.q_le
    omega
  have hae : esize a ≤ 5 * M ^ 1 := by
    rw [hM1]
    have h2 := esize_bitStr_le a
    omega
  have hbe : esize b ≤ 5 * M ^ 1 := by
    rw [hM1]
    have h2 := esize_bitStr_le b
    omega
  -- the value bound
  have hV0 : V0 n x y a b T ≤ 27 * M ^ 1 := by
    rw [hM1] at hTM hn hx hy hae hbe ⊢
    change max (esize (n, x, y, a, b)) T ≤ 27 * M
    have he : esize (n, x, y, a, b) = esize n + esize x + esize y + esize a + esize b + 4 := by
      simp only [esize_prod]; omega
    omega
  have hL : 1 + 2 * T ≤ 3 * M ^ 1 := by rw [hM1]; omega
  -- the size bound along the run
  have hZ0 : Z0 D n x y a b T ≤ 231 * M ^ 3 := by
    change szBound (V0 n x y a b T) (1 + 2 * T) (esize D) T ≤ _
    have e1 : (1 + 2 * T) * V0 n x y a b T ≤ 81 * M ^ 2 := by
      have := mul_le_mul_pow hL hV0
      norm_num at this
      exact this
    have hin : V0 n x y a b T + esize D + (1 + 2 * T) * V0 n x y a b T + (1 + 2 * T) + 4
        ≤ 116 * M ^ 2 := by
      have h4 : (4 : ℕ) ≤ 4 * M ^ 2 := by
        have : (1 : ℕ) ≤ M ^ 2 := Nat.one_le_pow _ _ (by omega)
        omega
      have hV0' : V0 n x y a b T ≤ 27 * M ^ 2 := le_mul_pow_of_le h1 hV0 (by omega)
      have hD' : esize D ≤ 1 * M ^ 2 := le_mul_pow_of_le h1 hD (by omega)
      have hL' : 1 + 2 * T ≤ 3 * M ^ 2 := le_mul_pow_of_le h1 hL (by omega)
      omega
    have e2 : T * (V0 n x y a b T + esize D + (1 + 2 * T) * V0 n x y a b T + (1 + 2 * T) + 4)
        ≤ 116 * M ^ 3 := by
      have h := mul_le_mul_pow hTM hin
      norm_num at h
      exact h
    have hV0' : V0 n x y a b T ≤ 27 * M ^ 3 := le_mul_pow_of_le h1 hV0 (by omega)
    have hD' : esize D ≤ 1 * M ^ 3 := le_mul_pow_of_le h1 hD (by omega)
    have hL' : 1 + 2 * T ≤ 3 * M ^ 3 := le_mul_pow_of_le h1 hL (by omega)
    have e1' : (1 + 2 * T) * V0 n x y a b T ≤ 81 * M ^ 3 := le_mul_pow_of_le h1 e1 (by omega)
    have h2 : (2 : ℕ) ≤ 2 * M ^ 3 := by
      have : (1 : ℕ) ≤ M ^ 3 := Nat.one_le_pow _ _ (by omega)
      omega
    have h1' : (1 : ℕ) ≤ 1 * M ^ 3 := by
      have : (1 : ℕ) ≤ M ^ 3 := Nat.one_le_pow _ _ (by omega)
      omega
    change (V0 n x y a b T + esize D + 2) + ((1 + 2 * T) * V0 n x y a b T + (1 + 2 * T)) +
      T * (V0 n x y a b T + esize D + (1 + 2 * T) * V0 n x y a b T + (1 + 2 * T) + 4) + 1 ≤ _
    omega
  -- the per-step bound
  have hxl : 3 * T * Z0 D n x y a b T ≤ 693 * M ^ 4 := by
    have h3T : 3 * T ≤ 3 * M ^ 1 := by rw [hM1]; omega
    have := mul_le_mul_pow h3T hZ0
    norm_num at this
    exact this
  have hstep : stepB (Z0 D n x y a b T) (3 * T * Z0 D n x y a b T) ≤ 100000 * M ^ 4 := by
    change 100 * (Z0 D n x y a b T + 3 * T * Z0 D n x y a b T + 1) + Z0 D n x y a b T + 30 ≤ _
    have hZ0' : Z0 D n x y a b T ≤ 231 * M ^ 4 := le_mul_pow_of_le h1 hZ0 (by omega)
    have h30 : (31 : ℕ) ≤ 31 * M ^ 4 := by
      have : (1 : ℕ) ≤ M ^ 4 := Nat.one_le_pow _ _ (by omega)
      omega
    omega
  have hmain : 3 * T * stepB (Z0 D n x y a b T) (3 * T * Z0 D n x y a b T) ≤ 300000 * M ^ 5 := by
    have h3T : 3 * T ≤ 3 * M ^ 1 := by rw [hM1]; omega
    have := mul_le_mul_pow h3T hstep
    norm_num at this
    exact this
  -- the initialization
  have hinit : initBound D n x y a b T ≤ 73 * M ^ 1 := by
    rw [hM1] at hTM hD hn hx hy ⊢
    change 3 * T + 8 * (a.length + b.length) + (S D.toData).length + (S (encode n)).length +
      (S (encode x)).length + (S (encode y)).length + 40 ≤ 73 * M
    rw [length_S, length_S, length_S, length_S]
    have e1 : D.toData.size = esize D := rfl
    have e2 : (encode n : Data).size = esize n := rfl
    have e3 : (encode x : Data).size = esize x := rfl
    have e4 : (encode y : Data).size = esize y := rfl
    omega
  -- putting it together
  have hinit' : initBound D n x y a b T ≤ 73 * M ^ 5 := le_mul_pow_of_le h1 hinit (by omega)
  have hV0'' : V0 n x y a b T ≤ 27 * M ^ 5 := le_mul_pow_of_le h1 hV0 (by omega)
  have h16 : (16 : ℕ) ≤ 16 * M ^ 5 := by
    have : (1 : ℕ) ≤ M ^ 5 := Nat.one_le_pow _ _ (by omega)
    omega
  change initBound D n x y a b T + 3 * T * stepB (Z0 D n x y a b T) (3 * T * Z0 D n x y a b T) +
    V0 n x y a b T + 16 ≤ _
  omega

end RunBound

/-- **The run of the interpreter machine fits in the tableau**: under the validity hypotheses
and `|a|, |b| ≤ T`, its accepting run is at most `Sof (eOf T σ)` steps. -/
theorem runBound_le_two_pow_relaxed (D : Prog) (n T Q σ : ℕ)
    (x y a b : BitStr)
    (hV : LogValid D n T Q σ x y) (ha : a.length ≤ T) (hb : b.length ≤ T) :
    runBound D n x y a b T ≤ Sof (eOf T σ) := by
  have h1 := runBound_le_relaxed D n T Q σ x y a b hV ha hb
  have h2 := sum_le_two_pow T σ
  have h3 : (T + σ + 1) ^ 5 ≤ (2 ^ (Nat.size T + Nat.size σ + 1)) ^ 5 :=
    Nat.pow_le_pow_left h2 5
  have h4 : (2 ^ (Nat.size T + Nat.size σ + 1)) ^ 5 =
      2 ^ (5 * Nat.size T + 5 * Nat.size σ + 5) := by
    rw [← pow_mul]
    ring_nf
  have h5 : (400000 : ℕ) ≤ 2 ^ 19 := by norm_num
  calc runBound D n x y a b T ≤ 400000 * (T + σ + 1) ^ 5 := h1
    _ ≤ 2 ^ 19 * 2 ^ (5 * Nat.size T + 5 * Nat.size σ + 5) := by
        rw [← h4]; exact Nat.mul_le_mul h5 h3
    _ = 2 ^ (5 * Nat.size T + 5 * Nat.size σ + 24) := by
      rw [← pow_add]
      ring_nf
    _ = Sof (eOf T σ) := by rw [Sof, eOf]

set_option linter.flexible false in
/-- The five fixed input tapes are shorter than the tableau. -/
theorem fixedLen_of_logValid (D : Prog) (n T Q σ : ℕ) (x y : BitStr)
    (hV : LogValid D n T Q σ x y) : FixedLen (eOf T σ) D n T x y := by
  have hT := T_le_Sof T σ
  have h4T := four_T_add_one_le_Sof T σ
  have hσ := sigma_le_Sof T σ
  have hD : esize D ≤ Sof (eOf T σ) := le_trans hV.size_le hσ
  have hn : esize n ≤ Sof (eOf T σ) := by
    by_cases hTpos : 1 ≤ T
    · exact (hV.natIndex_le_tape hTpos).trans h4T
    · have hn5 : esize n ≤ 5 := hV.natIndex_le_small (by omega)
      have hS : 2 ^ 3 ≤ Sof (eOf T σ) := two_pow_le_Sof T σ 3 (by unfold eOf; omega)
      omega
  have hx : esize x ≤ Sof (eOf T σ) := by
    have := esize_bitStr_le x
    have := hV.x_le
    have := hV.q_le
    omega
  have hy : esize y ≤ Sof (eOf T σ) := by
    have := esize_bitStr_le y
    have := hV.y_le
    have := hV.q_le
    omega
  intro j s hj
  fin_cases j <;> simp [fixedOf] at hj
  all_goals subst hj
  all_goals simp only [length_S, List.length_replicate]
  · exact hD
  · exact hn
  · exact hT
  · exact hx
  · exact hy

end MIPRE.TM.CookLevin.Desc
