import NativePointTables
import NativeWindowEnumeration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log

set_option maxHeartbeats 280000
set_option linter.unusedSimpArgs false

/-! Native enumerator for the three independent mask draws of a supplied
Section 3 test. The budget and widths are public unary naturals. An input
whose full product does not fit the budget emits no tickets. -/

namespace HaltingLCS.NativeCodeMaskDraws

open Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree.Tuple Papers.LowTotalDegree.BCSHalting
open HaltingLCS.NativeWindowEnumeration (product_polytime)
open Cslib.BitString (enumList)

abbrev Input := ℕ × ℕ × ℕ × ℕ
abbrev Draw := List Bool × List Bool × List Bool
abbrev Ticket := Draw × ℕ × ℕ

def encInput : Input ↪ List Bool := encPair encUnary (encPair encUnary (encPair encUnary encUnary))
def encDraw : Draw ↪ List Bool := encPair encBits (encPair encBits encBits)
def encTicket : Ticket ↪ List Bool := encPair encDraw (encPair encNat encNat)

def totalWidth (p : Input) : ℕ := p.2.1 + p.2.2.1 + p.2.2.2

def admitted (p : Input) : Prop := 1 ≤ p.1 ∧ totalWidth p ≤ Nat.log 2 p.1
instance (p : Input) : Decidable (admitted p) := inferInstanceAs (Decidable (_ ∧ _))

theorem admitted_iff (p : Input) : admitted p ↔ 2 ^ totalWidth p ≤ p.1 := by
  constructor
  · rintro ⟨h₀,h⟩
    exact Nat.pow_le_of_le_log (by omega) h
  · intro h
    have hp : 0 < (2 : ℕ) ^ totalWidth p := by positivity
    exact ⟨by omega, Nat.le_log_of_pow_le (by decide) h⟩

private theorem admitted_polytime :
    ComputableInPolyTime (fun p : Input => decide (admitted p)) encInput encBool := by
  let hb := fst encUnary (encPair encUnary (encPair encUnary encUnary))
  let hw := snd encUnary (encPair encUnary (encPair encUnary encUnary))
  have hs : ComputableInPolyTime totalWidth encInput encUnary :=
    unary_add' (unary_add' hw.fst' hw.snd'.fst') hw.snd'.snd'
  simp only [admitted, Bool.decide_and]
  exact bool_and' (unary_le' (const 1) hb) (unary_le' hs (unary_log_two.comp hb))

def rawGrid (p : Input) : List Draw :=
  WangPatchCompiler.product (nativeBoundedEnumeration (p.1,p.2.1))
    (WangPatchCompiler.product (nativeBoundedEnumeration (p.1,p.2.2.1))
      (nativeBoundedEnumeration (p.1,p.2.2.2)))

private theorem rawGrid_polytime : ComputableInPolyTime rawGrid encInput (encList encDraw) := by
  let hb := fst encUnary (encPair encUnary (encPair encUnary encUnary))
  let hw := snd encUnary (encPair encUnary (encPair encUnary encUnary))
  exact product_polytime (nativeBoundedEnumeration_polytime.comp (hb.prod hw.fst'))
    (product_polytime (nativeBoundedEnumeration_polytime.comp (hb.prod hw.snd'.fst'))
      (nativeBoundedEnumeration_polytime.comp (hb.prod hw.snd'.snd')))

def grid (p : Input) : List Draw := if admitted p then rawGrid p else []

theorem grid_polytime : ComputableInPolyTime grid encInput (encList encDraw) :=
  ite_decide admitted_polytime rawGrid_polytime (const [])

def draws (p : Input) : List Ticket := (grid p).map (fun g => (g,1,(grid p).length))

theorem draws_polytime : ComputableInPolyTime draws encInput (encList encTicket) := by
  have hlen := unary_to_binary.comp ((length_list encDraw).comp grid_polytime)
  have hticket : ComputableInPolyTime (fun r : Input × Draw => (r.2,1,(grid r.1).length))
      (encPair encInput encDraw) encTicket :=
    (snd encInput encDraw).prod ((const 1).prod (hlen.comp (fst encInput encDraw)))
  exact mapWithInput grid_polytime hticket

theorem grid_exact {p : Input} (h : 2 ^ totalWidth p ≤ p.1) :
    grid p = WangPatchCompiler.product (enumList p.2.1)
      (WangPatchCompiler.product (enumList p.2.2.1) (enumList p.2.2.2)) := by
  have hb : p.1 ≤ nativeLayoutFieldBudget p.1 := by
    unfold nativeLayoutFieldBudget
    omega
  have part (w : ℕ) (hw : w ≤ totalWidth p) : 2 ^ w ≤ nativeLayoutFieldBudget p.1 :=
    ((Nat.pow_le_pow_right (by decide) hw).trans h).trans hb
  have h₀ : p.2.1 ≤ totalWidth p := by unfold totalWidth; omega
  have h₁ : p.2.2.1 ≤ totalWidth p := by unfold totalWidth; omega
  have h₂ : p.2.2.2 ≤ totalWidth p := by unfold totalWidth; omega
  simp only [grid, ite_eq_left ((admitted_iff p).mpr h), rawGrid, nativeBoundedEnumeration,
    nativeBoundedWidth_exact (part _ h₀), nativeBoundedWidth_exact (part _ h₁),
    nativeBoundedWidth_exact (part _ h₂)]

private theorem product_length {A B : Type} (as : List A) (bs : List B) :
    (WangPatchCompiler.product as bs).length = as.length * bs.length := List.length_product as bs

private theorem product_mem {A B : Type} {as : List A} {bs : List B} {a : A} {b : B} :
    (a,b) ∈ WangPatchCompiler.product as bs ↔ a ∈ as ∧ b ∈ bs := List.mem_product

theorem grid_length {p : Input} (h : 2 ^ totalWidth p ≤ p.1) :
    (grid p).length = 2 ^ p.2.1 * (2 ^ p.2.2.1 * 2 ^ p.2.2.2) := by
  rw [grid_exact h, product_length, product_length]
  simp only [Cslib.BitString.length_enumList]

theorem denominator_eq (p : Input) : 2 ^ totalWidth p =
    (2 : ℕ) ^ p.2.1 * (2 ^ p.2.2.1 * 2 ^ p.2.2.2) := by
  rw [totalWidth, pow_add, pow_add, Nat.mul_assoc]

theorem grid_over_budget {p : Input} (h : p.1 < 2 ^ totalWidth p) : grid p = [] := by
  rw [grid, ite_eq_right (fun hp => (Nat.not_le_of_lt h) ((admitted_iff p).mp hp))]

theorem grid_budget (p : Input) : (grid p).length ≤ p.1 := by
  by_cases h : 2 ^ totalWidth p ≤ p.1
  · rw [grid_length h, ← denominator_eq p]
    exact h
  · rw [grid_over_budget (Nat.lt_of_not_ge h)]
    exact Nat.zero_le _

theorem grid_mem {p : Input} (h : 2 ^ totalWidth p ≤ p.1) {g : Draw} :
    g ∈ grid p ↔ g.1.length = p.2.1 ∧ g.2.1.length = p.2.2.1 ∧ g.2.2.length = p.2.2.2 := by
  rcases g with ⟨a,b,c⟩
  simp only [grid_exact h, product_mem, Cslib.BitString.mem_enumList, Prod.fst, Prod.snd]

theorem grid_nodup (p : Input) : (grid p).Nodup := by
  have hu (n : ℕ) : (enumList n).Nodup :=
    (Cslib.BitString.nodup_enum n).map List.ofFn_injective
  by_cases h : 2 ^ totalWidth p ≤ p.1
  · rw [grid_exact h]
    exact (hu _).product ((hu _).product (hu _))
  · simp only [grid_over_budget (Nat.lt_of_not_ge h), List.nodup_nil]

/-- Each independent tuple appears exactly once, with numerator one and
denominator the product of the three numbers of possible bitstrings. -/
theorem draws_exact {p : Input} (h : 2 ^ totalWidth p ≤ p.1) :
    draws p = (WangPatchCompiler.product (enumList p.2.1)
      (WangPatchCompiler.product (enumList p.2.2.1) (enumList p.2.2.2))).map
      (fun g => (g,1,2 ^ totalWidth p)) := by
  have hl := (grid_length h).trans (denominator_eq p).symm
  unfold draws
  rw [hl, grid_exact h]

theorem draws_nodup (p : Input) : (draws p).Nodup :=
  (grid_nodup p).map (fun _ _ h => congrArg (fun t : Ticket => t.1) h)

end HaltingLCS.NativeCodeMaskDraws

#print axioms HaltingLCS.NativeCodeMaskDraws.draws_polytime
#print axioms HaltingLCS.NativeCodeMaskDraws.grid_budget
#print axioms HaltingLCS.NativeCodeMaskDraws.grid_mem
#print axioms HaltingLCS.NativeCodeMaskDraws.draws_exact
#print axioms HaltingLCS.NativeCodeMaskDraws.draws_nodup
