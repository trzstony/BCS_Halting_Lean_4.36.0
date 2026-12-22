module

public import Papers.LowTotalDegree.BCSHalting.UniversalTM0Pipeline
public import Papers.LowTotalDegree.BCSHalting.FiniteTM0Support
public import Mathlib.Data.Nat.Bits
import Mathlib.Tactic

/-! The exact binary tape encoder used by the fixed universal machine is
primitive recursive in the program index under a finite alphabet code. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.UniversalTM0TapeComputability

open Turing Primrec PartrecToTM2 UniversalTM0Pipeline

noncomputable instance : Primcodable Γ' :=
  Primcodable.ofEquiv (Fin (Fintype.card Γ')) (Fintype.equivFin Γ')

noncomputable instance : Primcodable TapeAlphabet :=
  Primcodable.ofEquiv (Fin (Fintype.card TapeAlphabet)) (Fintype.equivFin TapeAlphabet)

theorem bits_step (n : ℕ) (hn : n ≠ 0) :
    n.bits = n.bodd :: n.div2.bits := by
  have hD (hz : n.div2 = 0) : n.bodd = true := by
    cases hb : n.bodd
    · have h := Nat.bit_bodd_div2 n
      rw [hb, hz] at h
      exact (hn h.symm).elim
    · rfl
  exact (congrArg Nat.bits (Nat.bit_bodd_div2 n).symm).trans
    (Nat.bits_append_bit _ _ hD)

def bitsUpdate (l : List (List Bool)) : Option (List Bool) :=
  bif l.length == 0 then some [] else
    (l[l.length.div2]?).map (List.cons l.length.bodd)

theorem bitsUpdate_prim : Primrec bitsUpdate := by
  have hZ : Primrec (fun l : List (List Bool) => l.length == 0) :=
    Primrec.beq.comp Primrec.list_length (Primrec.const 0)
  have hGet : Primrec (fun l : List (List Bool) => l[l.length.div2]?) :=
    Primrec.list_getElem?.comp Primrec.id (Primrec.nat_div2.comp Primrec.list_length)
  have hStep : Primrec₂ (fun (l : List (List Bool)) (t : List Bool) => l.length.bodd :: t) :=
    (Primrec.list_cons.comp (Primrec.nat_bodd.comp (Primrec.list_length.comp Primrec.fst))
      Primrec.snd).to₂
  exact Primrec.cond hZ (Primrec.const (some [])) (Primrec.option_map hGet hStep)

set_option maxHeartbeats 600000 in
-- The next little-endian bit uses the stored answer for the strictly smaller floor half.
theorem bits_prim : Primrec Nat.bits := by
  have h : Primrec₂ (fun (_ : Unit) (n : ℕ) => n.bits) := by
    refine Primrec.nat_strong_rec _ (bitsUpdate_prim.comp Primrec.snd).to₂ ?_
    intro _ n
    by_cases hn : n = 0
    · subst n
      rfl
    · have hlt : n.div2 < n := by rw [Nat.div2_val]; omega
      have hlen : ((List.range n).map Nat.bits).length = n := by simp
      have hIndex : ((List.range n).map Nat.bits)[n.div2]? = some n.div2.bits := by
        rw [List.getElem?_eq_getElem (by rw [hlen]; exact hlt)]
        simp only [List.getElem_map, List.getElem_range]
      unfold bitsUpdate
      rw [hlen, show (n == 0) = false from beq_eq_false_iff_ne.mpr hn,
        Bool.cond_false, hIndex, Option.map_some, bits_step n hn]
  exact h.comp (Primrec.const ()) Primrec.id

def bitSymbol (b : Bool) : Γ' := if b then .bit1 else .bit0

theorem trPosNum_bits (p : PosNum) :
    (p : ℕ).bits.map bitSymbol = trPosNum p := by
  induction p with
  | one => rfl
  | bit0 p ih =>
    rw [PosNum.cast_bit0, ← two_mul, Nat.bit0_bits _ (PosNum.to_nat_pos p).ne',
      List.map_cons, ih]
    rfl
  | bit1 p ih =>
    rw [PosNum.cast_bit1, ← two_mul, Nat.bit1_bits, List.map_cons, ih]
    rfl

theorem trNum_bits (p : Num) :
    (p : ℕ).bits.map bitSymbol = trNum p := by
  cases p with
  | zero => rfl
  | pos p => exact trPosNum_bits p

theorem trNat_bits (j : ℕ) :
    trNat j = j.bits.map bitSymbol := by
  simpa only [trNat, Num.to_of_nat] using (trNum_bits (j : Num)).symm

theorem trNat_prim : Primrec trNat :=
  (Primrec.list_map bits_prim ((Primrec.dom_finite bitSymbol).comp Primrec.snd).to₂).of_eq
    fun j => (trNat_bits j).symm

def projectStack (s : Γ') : TapeAlphabet :=
  (false, Function.update (fun _ => none) MainStack (some s))

def markBottom (x : TapeAlphabet) : TapeAlphabet := (true, x.2)

set_option maxHeartbeats 700000 in
-- The TM1 simulator prepends its bottom marker to the reversed singleton input stack.
theorem tape_singleton_prim : Primrec (fun j : ℕ => tape [j]) := by
  have hStack : Primrec (fun j : ℕ => trList [j]) :=
    (Primrec.list_append.comp trNat_prim (Primrec.const [Γ'.cons])).of_eq
      fun _ => rfl
  have hL : Primrec (fun j : ℕ => (trList [j]).reverse.map projectStack) :=
    Primrec.list_map (Primrec.list_reverse.comp hStack)
      ((Primrec.dom_finite projectStack).comp Primrec.snd).to₂
  exact Primrec.list_cons.comp
    ((Primrec.dom_finite markBottom).comp (Primrec.list_headI.comp hL))
    (Primrec.list_tail.comp hL)

def programTape (p : Program) : List TapeAlphabet := tape [Encodable.encode p]

theorem programTape_computable : Computable programTape :=
  tape_singleton_prim.to_comp.comp Computable.encode

end Papers.LowTotalDegree.BCSHalting.UniversalTM0TapeComputability
