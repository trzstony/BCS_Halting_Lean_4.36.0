import NativeFieldMasks
import Mathlib.Tactic

/-! The actual public parameter choices of the classical kernel-code test
(Halting-LCS §3) run in deterministic polynomial time on the unary code
length of the explicitly listed binary code instance. -/

namespace HaltingLCS.NativeFieldMasks

open Turing.MultiTapeTM ComputableInPolyTime

private theorem find_range_ge {n q : ℕ} (h : q < n) :
    (List.range n).find? (fun i => decide (q ≤ i)) = some q := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.find?_append]
    by_cases hq : q < n
    · simp [ih hq]
    · have he : q = n := by omega
      subst n
      have hen : (List.range q).find? (fun i => decide (q ≤ i)) = none := by
        apply List.find?_eq_none.mpr
        intro i hi hh
        have hlt := List.mem_range.mp hi
        have hle := of_decide_eq_true hh
        omega
      simp [hen]

/-- A variable-base ceiling logarithm, with all input counters unary.
The powers themselves are computed in binary; even testing exponent n
only needs polynomially many input bits. -/
def variableClog (p : ℕ × ℕ) : ℕ :=
  if p.1 ≤ 1 then 0
  else ((List.range (p.2 + 1)).find? (fun k => decide (p.2 ≤ p.1 ^ k))).getD 0

theorem variableClog_exact (p : ℕ × ℕ) : variableClog p = Nat.clog p.1 p.2 := by
  unfold variableClog
  by_cases hb : p.1 ≤ 1
  · simp [hb, Nat.clog_of_left_le_one]
  have hh : 1 < p.1 := by omega
  rw [ite_eq_right hb]
  have htest : (fun k => decide (p.2 ≤ p.1 ^ k)) =
      fun k => decide (Nat.clog p.1 p.2 ≤ k) := by
    funext k
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact (Nat.clog_le_iff_le_pow hh).symm
  rw [htest, find_range_ge]
  · rfl
  · have hp : p.2 ≤ p.1 ^ p.2 := (Nat.lt_pow_self hh).le
    exact Nat.lt_succ_of_le (Nat.clog_le_of_le_pow hp)

theorem variableClog_polytime :
    ComputableInPolyTime variableClog (encPair encUnary encUnary) encUnary := by
  let ep := encPair encUnary encUnary
  let ex := encPair ep encUnary
  have hb := fst encUnary encUnary
  have hn := snd encUnary encUnary
  have hr := unary_range' (unary_add' hn (const 1))
  have hx := fst ep encUnary
  have hy := snd ep encUnary
  have hN := unary_to_binary.comp (hn.comp hx)
  have hB := unary_to_binary.comp (hb.comp hx)
  have hP := binary_pow' hB hy
  have hlt := binary_lt' hP hN
  have htest : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => decide (p.1.2 ≤ p.1.1 ^ p.2))
      ex encBool := by
    simpa only [Function.comp_def, ← decide_not, not_lt] using bool_not.comp hlt
  have hf : ComputableInPolyTime (fun p : ℕ × ℕ =>
      (List.range (p.2 + 1)).find? (fun k => decide (p.2 ≤ p.1^k))) ep (encOption encUnary) :=
    findWithInput (test := fun (p : ℕ × ℕ) (k : ℕ) => decide (p.2 ≤ p.1^k)) hr htest
  have hd : ComputableInPolyTime (fun p : ℕ × ℕ =>
      ((List.range (p.2 + 1)).find? (fun k => decide (p.2 ≤ p.1^k))).getD 0) ep encUnary :=
    hf.optionGetDWithInput (const 0)
  have hg : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ 1)) ep encBool := by
    simpa only [Function.comp_def, ← decide_not, not_lt] using
      bool_not.comp (binary_lt' (const 1) (unary_to_binary.comp hb))
  have hh := hg.ite (const 0) hd
  change ComputableInPolyTime (fun p : ℕ × ℕ => if p.1 ≤ 1 then 0 else
    ((List.range (p.2 + 1)).find? (fun k => decide (p.2 ≤ p.1^k))).getD 0) ep encUnary
  simpa only [decide_eq_true_eq] using hh

def kernelN (N : ℕ) : ℕ := max 16 N

def kernelH (N : ℕ) : ℕ := Nat.clog 2 (kernelN N)

def kernelM (N : ℕ) : ℕ := Nat.clog (kernelH N) (kernelN N)

def kernelDegree (N : ℕ) : ℕ := 3 * kernelM N * (kernelH N - 1) + kernelM N + 1

def kernelLocations (N : ℕ) : ℕ := kernelM N * (kernelH N + 1) + 4

def kernelTarget (N : ℕ) : ℕ :=
  max (8 * (kernelLocations N + 1) * (kernelDegree N + 1))
    (8 * (2 * kernelM N + 2) * (kernelDegree N + 1)^2)

theorem kernelN_polytime : ComputableInPolyTime kernelN encUnary encUnary :=
  unary_max.comp ((const 16).prod id')

theorem kernelH_polytime : ComputableInPolyTime kernelH encUnary encUnary := by
  have h := variableClog_polytime.comp ((const 2).prod kernelN_polytime)
  have he : variableClog ∘ (fun n => (2, kernelN n)) = kernelH :=
    funext fun n => variableClog_exact (2, kernelN n)
  rwa [he] at h

theorem kernelM_polytime : ComputableInPolyTime kernelM encUnary encUnary := by
  have h := variableClog_polytime.comp (kernelH_polytime.prod kernelN_polytime)
  have he : variableClog ∘ (fun n => (kernelH n, kernelN n)) = kernelM :=
    funext fun n => variableClog_exact (kernelH n, kernelN n)
  rwa [he] at h

theorem kernelDegree_polytime : ComputableInPolyTime kernelDegree encUnary encUnary :=
  unary_add' (unary_add'
    (unary_mul' (unary_mul' (const 3) kernelM_polytime)
      (unary_sub' kernelH_polytime (const 1))) kernelM_polytime) (const 1)

theorem kernelLocations_polytime : ComputableInPolyTime kernelLocations encUnary encUnary :=
  unary_add' (unary_mul' kernelM_polytime (unary_add' kernelH_polytime (const 1))) (const 4)

theorem kernelTarget_polytime : ComputableInPolyTime kernelTarget encUnary encUnary := by
  have hd := unary_add' kernelDegree_polytime (const 1)
  have h₁ := unary_mul' (unary_mul' (const 8) (unary_add' kernelLocations_polytime (const 1))) hd
  have hm := unary_add' (unary_mul' (const 2) kernelM_polytime) (const 2)
  have h₂ := unary_mul' (unary_mul' (const 8) hm) (unary_mul' hd hd)
  change ComputableInPolyTime (fun n => max (8 * (kernelLocations n + 1) * (kernelDegree n + 1))
    (8 * (2 * kernelM n + 2) * (kernelDegree n + 1)^2)) _ _
  simpa only [Function.comp_def, pow_two] using unary_max.comp (h₁.prod h₂)

def kernelFieldSetup (N : ℕ) := fieldSetup (kernelTarget N)

theorem kernelFieldSetup_polytime : ComputableInPolyTime kernelFieldSetup encUnary fieldSetupEncoding :=
  fieldSetup_polytime.comp kernelTarget_polytime

end HaltingLCS.NativeFieldMasks

#print axioms HaltingLCS.NativeFieldMasks.variableClog_exact
#print axioms HaltingLCS.NativeFieldMasks.variableClog_polytime
#print axioms HaltingLCS.NativeFieldMasks.kernelTarget_polytime
#print axioms HaltingLCS.NativeFieldMasks.kernelFieldSetup_polytime
