import NativeRootMassArithmetic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

set_option maxHeartbeats 420000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency true

/-! Exact per-root label normalization on compact rows and integer
occurrence numerators on one shared denominator. -/

namespace HaltingLCS.NativeRootMassArithmetic

open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeCoefficientRows (Row)

abbrev CountRecord := Row × ℕ × Bool
abbrev LabelRecord := Row × Fraction

def encCountRecord : CountRecord ↪ List Bool := encPair encBits (encPair encNat encBool)
def encLabelRecord : LabelRecord ↪ List Bool := encPair encBits encFrac

def total (l : List CountRecord) : ℕ := (l.map fun z => z.2.1).sum
def adjoinedCount (l : List CountRecord) : ℕ := l.countP (fun z => z.2.2)
def normalize (l : List CountRecord) : List LabelRecord :=
  l.map (fun z => (z.1, mix (z.2.1, total l, adjoinedCount l, z.2.2)))

theorem total_polytime :
    ComputableInPolyTime total (encList encCountRecord) encNat :=
  binary_sum.comp (map ((snd encBits (encPair encNat encBool)).fst'))

theorem adjoinedCount_polytime :
    ComputableInPolyTime adjoinedCount (encList encCountRecord) encNat := by
  have hc : ComputableInPolyTime adjoinedCount (encList encCountRecord) encUnary :=
    countPWithInput id' ((snd (encList encCountRecord) encCountRecord).snd'.snd')
  exact unary_to_binary.comp hc

attribute [local irreducible] mix total adjoinedCount

theorem normalize_polytime :
    ComputableInPolyTime normalize (encList encCountRecord) (encList encLabelRecord) := by
  let encL := encList encCountRecord
  have hx := fst encL encCountRecord
  have hz := snd encL encCountRecord
  have hm : ComputableInPolyTime
      (fun p : List CountRecord × CountRecord =>
        (p.2.2.1, total p.1, adjoinedCount p.1, p.2.2.2))
      (encPair encL encCountRecord) encMix :=
    hz.snd'.fst'.prod ((total_polytime.comp hx).prod
      ((adjoinedCount_polytime.comp hx).prod hz.snd'.snd'))
  have hl : ComputableInPolyTime
      (fun p : List CountRecord × CountRecord =>
        (p.2.1, mix (p.2.2.1, total p.1, adjoinedCount p.1, p.2.2.2)))
      (encPair encL encCountRecord) encLabelRecord :=
    hz.fst'.prod (mix_polytime.comp hm)
  exact mapWithInput id' hl

theorem normalize_at (l : List CountRecord) (z : CountRecord)
    (hT : 0 < total l) (hA : 0 < adjoinedCount l) :
    value (mix (z.2.1, total l, adjoinedCount l, z.2.2)) =
      ((z.2.1 : ℚ) / total l + (if z.2.2 then 1 / (adjoinedCount l : ℚ) else 0)) / 2 :=
  mix_exact _ hT hA

theorem normalize_positive (l : List CountRecord) (z : CountRecord)
    (hT : 0 < total l) (hA : 0 < adjoinedCount l)
    (hz : 0 < z.2.1 ∨ z.2.2 = true) :
    0 < value (mix (z.2.1, total l, adjoinedCount l, z.2.2)) := by
  rw [normalize_at l z hT hA]
  have h₁ : 0 ≤ (z.2.1 : ℚ) / total l := by positivity
  have h₂ : 0 ≤ (if z.2.2 then 1 / (adjoinedCount l : ℚ) else 0) := by split <;> positivity
  rcases hz with hz | hz
  · exact div_pos (add_pos_of_pos_of_nonneg (by positivity) h₂) (by norm_num)
  · simp only [hz, ite_true]
    exact div_pos (add_pos_of_nonneg_of_pos h₁ (by positivity)) (by norm_num)

attribute [local semireducible] total adjoinedCount

private theorem coefficient_sum (l : List CountRecord) :
    (l.map (fun z => (z.2.1 : ℚ))).sum = (total l : ℚ) := by
  induction l with
  | nil => simp [total]
  | cons z l ih => simp only [List.map_cons, List.sum_cons, ih, total, Nat.cast_add]

private theorem flag_sum (l : List CountRecord) :
    (l.map (fun z => if z.2.2 then (1 : ℚ) else 0)).sum = (adjoinedCount l : ℚ) := by
  induction l with
  | nil => simp [adjoinedCount]
  | cons z l ih =>
    rw [List.map_cons, List.sum_cons, ih]
    cases hz : z.2.2 <;> simp [adjoinedCount, List.countP_cons, hz, add_comm]

private theorem sum_divide {A : Type} (l : List A) (f : A → ℚ) (d : ℚ) :
    (l.map (fun a => f a / d)).sum = (l.map f).sum / d := by
  induction l <;> simp [*, add_div]

private theorem sum_adds {A : Type} (l : List A) (f g : A → ℚ) :
    (l.map (fun a => f a + g a)).sum = (l.map f).sum + (l.map g).sum := by
  induction l <;> simp [*, add_assoc, add_left_comm, add_comm]

theorem normalize_total (l : List CountRecord)
    (hT : 0 < total l) (hA : 0 < adjoinedCount l) :
    ((normalize l).map (value ∘ Prod.snd)).sum = 1 := by
  simp only [normalize, List.map_map, Function.comp_def, normalize_at l _ hT hA]
  have hterm : ∀ z : CountRecord, (if z.2.2 then 1 / (adjoinedCount l : ℚ) else 0) =
      (if z.2.2 then (1 : ℚ) else 0) / adjoinedCount l := by
    intro z
    cases z.2.2 <;> simp
  simp only [hterm, sum_divide, sum_adds, coefficient_sum, flag_sum]
  have ht : (total l : ℚ) ≠ 0 := by positivity
  have ha : (adjoinedCount l : ℚ) ≠ 0 := by positivity
  rw [div_self ht, div_self ha]
  norm_num

theorem normalize_load (l : List CountRecord) (z : CountRecord) (den : ℕ)
    (hd : 0 < den) (ht : 0 < total l) (ha : 0 < adjoinedCount l)
    (hb : (total l : ℚ) / den ≤ 5) :
    (z.2.1 : ℚ) / den ≤ 10 * value (mix (z.2.1,total l,adjoinedCount l,z.2.2)) := by
  have hd' : (den : ℚ) ≠ 0 := by positivity
  have ht' : (total l : ℚ) ≠ 0 := by positivity
  have hf : (z.2.1 : ℚ) / den = ((z.2.1 : ℚ) / total l) * ((total l : ℚ) / den) := by
    field_simp
  have hh := mul_le_mul_of_nonneg_left hb (show 0 ≤ (z.2.1 : ℚ) / total l by positivity)
  have hn : 0 ≤ (if z.2.2 then 1 / (adjoinedCount l : ℚ) else 0) := by split <;> positivity
  rw [normalize_at l z ht ha, hf]
  nlinarith only [hh, hn]

theorem normalize_adjoined_charge (l : List CountRecord) (z : CountRecord)
    (ht : 0 < total l) (ha : 0 < adjoinedCount l) (hb : adjoinedCount l ≤ 2)
    (hs : z.2.2 = true) :
    (1/4 : ℚ) ≤ value (mix (z.2.1,total l,adjoinedCount l,z.2.2)) := by
  have hx : 0 ≤ (z.2.1 : ℚ) / total l := by positivity
  have h₁ : 0 < (adjoinedCount l : ℚ) := by exact_mod_cast ha
  have h₂ : (adjoinedCount l : ℚ) ≤ 2 := by exact_mod_cast hb
  have hy := one_div_le_one_div_of_le h₁ h₂
  rw [normalize_at l z ht ha]
  simp only [hs, ite_true]
  linarith only [hx,hy]

end HaltingLCS.NativeRootMassArithmetic

#print axioms HaltingLCS.NativeRootMassArithmetic.normalize_polytime
#print axioms HaltingLCS.NativeRootMassArithmetic.normalize_positive
#print axioms HaltingLCS.NativeRootMassArithmetic.normalize_total
#print axioms HaltingLCS.NativeRootMassArithmetic.normalize_load
#print axioms HaltingLCS.NativeRootMassArithmetic.normalize_adjoined_charge
