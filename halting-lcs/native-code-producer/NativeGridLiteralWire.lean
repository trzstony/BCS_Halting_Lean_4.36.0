import Mathlib.Computability.Primrec.List

set_option autoImplicit false
namespace HaltingLCS.NativeGridFeasibility.LiteralWire

open Primrec
abbrev RatCode := ℕ × ℕ × ℕ
def zeroCode : RatCode := (0,0,0)
abbrev WireName := ℕ × List ℕ × ℕ
abbrev WireRow := WireName × WireName × WireName × Bool

abbrev Row := ℕ × ℕ × ℕ × Bool
def numeric (r : WireRow) : Row :=
  (Encodable.encode r.1, Encodable.encode r.2.1, Encodable.encode r.2.2.1, r.2.2.2)

def rows (L : List WireRow) := L.map numeric

theorem numeric_rec : Primrec numeric :=
  (Primrec.encode.comp fst).pair ((Primrec.encode.comp (fst.comp snd)).pair
    ((Primrec.encode.comp (fst.comp (snd.comp snd))).pair (snd.comp (snd.comp snd))))

theorem rows_rec : Primrec rows :=
  Primrec.list_map Primrec.id (numeric_rec.comp snd).to₂

def blank : Row := (0,0,0,false)
def getRow (l : List Row) (i : ℕ) := l.getD i blank
def maxRow (r : Row) : ℕ := max r.1 (max r.2.1 r.2.2.1)
def bound (l : List Row) : ℕ :=
  1 + l.foldl (fun m r => max m (maxRow r)) 0

theorem getRow_rec : Primrec₂ getRow := list_getD blank
theorem maxRow_rec : Primrec maxRow :=
  nat_max.comp fst (nat_max.comp (fst.comp snd) (fst.comp (snd.comp snd)))
theorem bound_rec : Primrec bound := by
  have hf : Primrec (fun l : List Row => l.foldl (fun m r => max m (maxRow r)) 0) :=
    list_foldl Primrec.id (const 0)
      ((nat_max.comp (fst.comp snd) (maxRow_rec.comp (snd.comp snd))).to₂)
  exact (nat_add.comp (const 1) hf)

private theorem le_fold_max (l : List Row) (m : ℕ) :
    m ≤ l.foldl (fun m r => max m (maxRow r)) m := by
  induction l generalizing m with
  | nil => rfl
  | cons r l ih => exact (le_max_left _ _).trans (ih _)

private theorem mem_le_fold_max (l : List Row) (m : ℕ) (r : Row) (hr : r ∈ l) :
    maxRow r ≤ l.foldl (fun m r => max m (maxRow r)) m := by
  induction l generalizing m with
  | nil => simp at hr
  | cons a l ih =>
    rcases List.mem_cons.mp hr with he | he
    · subst a
      exact (le_max_right _ _).trans (le_fold_max l _)
    · exact ih _ he

theorem bound_row {l : List Row} {r : Row} (hr : r ∈ l) : maxRow r < bound l := by
  simpa [bound, Nat.add_comm] using Nat.lt_succ_of_le (mem_le_fold_max l 0 r hr)

def board (p : List Row × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (p.1.length, bound p.1, p.2.1, p.2.2)

theorem board_rec : Primrec board :=
  (list_length.comp fst).pair ((bound_rec.comp fst).pair snd)

def indicator (a b : ℕ) : ℕ := if a = b then 1 else 0

theorem indicator_rec : Primrec₂ indicator :=
  (Primrec.cond (Primrec.eq.decide) (const 1) (const 0)).of_eq (fun x => by
    rcases x with ⟨a,b⟩
    by_cases h : a = b <;> simp [indicator, h])

def countAt (r : Row) (y : ℕ) : ℕ :=
  indicator r.1 y + indicator r.2.1 y + indicator r.2.2.1 y

theorem countAt_rec : Primrec₂ countAt :=
  (nat_add.comp (nat_add.comp (indicator_rec.comp (fst.comp fst) snd)
    (indicator_rec.comp (fst.comp (snd.comp fst)) snd))
    (indicator_rec.comp (fst.comp (snd.comp (snd.comp fst))) snd)).to₂

def weight (p : List Row × ℕ × ℕ) (xy : ℕ × ℕ) : RatCode :=
  (countAt (getRow p.1 xy.1) xy.2, 0, 3*p.1.length-1)

theorem weight_rec : Primrec₂ weight := by
  let U := (List Row × ℕ × ℕ) × ℕ × ℕ
  have hl : Primrec (fun p : U => p.1.1) := fst.comp fst
  have hi : Primrec (fun p : U => p.2.1) := fst.comp snd
  have hj : Primrec (fun p : U => p.2.2) := snd.comp snd
  exact ((countAt_rec.comp (getRow_rec.comp hl hi) hj).pair
    ((const 0).pair (pred.comp (nat_mul.comp (const 3) (list_length.comp hl))))).to₂

def weightCanonical (p : List Row × ℕ × ℕ) (xy : ℕ × ℕ) : RatCode :=
  if countAt (getRow p.1 xy.1) xy.2 = 0 then zeroCode else weight p xy

theorem weightCanonical_rec : Primrec₂ weightCanonical := by
  let U := (List Row × ℕ × ℕ) × ℕ × ℕ
  have hl : Primrec (fun p : U => p.1.1) := fst.comp fst
  have hi : Primrec (fun p : U => p.2.1) := fst.comp snd
  have hj : Primrec (fun p : U => p.2.2) := snd.comp snd
  have hc := countAt_rec.comp (getRow_rec.comp hl hi) hj
  exact ((Primrec.cond (Primrec.eq.comp hc (const 0)).decide (const zeroCode)
    (weight_rec.comp fst snd)).of_eq (g := fun p : U => weightCanonical p.1 p.2) fun p => by
      by_cases h : countAt (getRow p.1.1 p.2.1) p.2.2 = 0 <;> simp [weightCanonical,h]).to₂

theorem countAt_le_one (r : Row) (y : ℕ)
    (h01 : r.1 ≠ r.2.1) (h02 : r.1 ≠ r.2.2.1) (h12 : r.2.1 ≠ r.2.2.1) :
    countAt r y ≤ 1 := by
  by_cases h0 : r.1 = y <;> by_cases h1 : r.2.1 = y <;> by_cases h2 : r.2.2.1 = y <;>
    simp [countAt, indicator, h0,h1,h2] <;> omega

def bit (a k : ℕ) : Bool := decide ((a / (if k = 0 then 1 else if k = 1 then 2 else 4)) % 2 = 1)
def ans (a : ℕ) : Bool × Bool × Bool := (bit a 0,bit a 1,bit a 2)
def slot (r : Row) (y : ℕ) : ℕ := if r.1 = y then 0 else if r.2.1 = y then 1 else 2

theorem bit_rec : Primrec₂ bit := by
  let U := ℕ × ℕ
  have h0 : Primrec (fun p : U => decide (p.2 = 0)) := (Primrec.eq.comp snd (const 0)).decide
  have h1 : Primrec (fun p : U => decide (p.2 = 1)) := (Primrec.eq.comp snd (const 1)).decide
  have hden : Primrec (fun p : U => if p.2 = 0 then 1 else if p.2 = 1 then 2 else 4) :=
    (Primrec.cond h0 (const 1) (Primrec.cond h1 (const 2) (const 4))).of_eq
      fun p => by by_cases h : p.2 = 0 <;> by_cases h' : p.2 = 1 <;> simp [h,h']
  have h : Primrec (fun p : U => (p.1 / (if p.2 = 0 then 1 else if p.2 = 1 then 2 else 4)) % 2) :=
    nat_mod.comp (nat_div.comp fst hden) (const 2)
  exact ((Primrec.eq.comp h (const 1)).decide.of_eq (g := fun p : U => bit p.1 p.2) fun p => by
    rcases p with ⟨a,k⟩
    simp [bit]).to₂

theorem slot_rec : Primrec₂ slot := by
  let U := Row × ℕ
  have h0 : Primrec (fun p : U => decide (p.1.1 = p.2)) :=
    (Primrec.eq.comp (fst.comp fst) snd).decide
  have h1 : Primrec (fun p : U => decide (p.1.2.1 = p.2)) :=
    (Primrec.eq.comp (fst.comp (snd.comp fst)) snd).decide
  exact ((Primrec.cond h0 (const 0) (Primrec.cond h1 (const 1) (const 2))).of_eq
    (g := fun p : U => slot p.1 p.2) fun p => by rcases p with ⟨r,y⟩; by_cases h : r.1 = y <;> by_cases h' : r.2.1 = y <;> simp [slot,h,h']).to₂

def payoff (p : List Row × ℕ × ℕ) (xyab : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let r := getRow p.1 xyab.1
  let a := xyab.2.2.1
  decide (Bool.xor (Bool.xor (bit a 0) (bit a 1)) (bit a 2) = r.2.2.2) &&
      decide (bit a (slot r xyab.2.1) = bit xyab.2.2.2 0)

theorem payoff_rec : Primrec₂ payoff := by
  let U := (List Row × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)
  have hl : Primrec (fun p : U => p.1.1) := fst.comp fst
  have hx : Primrec (fun p : U => p.2.1) := fst.comp snd
  have hy : Primrec (fun p : U => p.2.2.1) := fst.comp (snd.comp snd)
  have ha : Primrec (fun p : U => p.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  have hb : Primrec (fun p : U => p.2.2.2.2) := snd.comp (snd.comp (snd.comp snd))
  have hr := getRow_rec.comp hl hx
  have hrhs := snd.comp (snd.comp (snd.comp hr))
  have xor_rec : Primrec₂ Bool.xor :=
    ((Primrec.cond fst (Primrec.not.comp snd) snd).of_eq (g := fun p : Bool × Bool => Bool.xor p.1 p.2) fun p => by
      rcases p with ⟨a,b⟩; cases a <;> cases b <;> rfl).to₂
  have hpar := xor_rec.comp (xor_rec.comp (bit_rec.comp ha (const 0))
    (bit_rec.comp ha (const 1))) (bit_rec.comp ha (const 2))
  have hslot := bit_rec.comp ha (slot_rec.comp hr hy)
  have h1 := (Primrec.eq.comp hpar hrhs).decide
  have h2 := (Primrec.eq.comp hslot (bit_rec.comp hb (const 0))).decide
  exact ((Primrec.and.comp h1 h2).of_eq (g := fun p : U => payoff p.1 p.2) fun p => by
    simp [payoff]).to₂

end HaltingLCS.NativeGridFeasibility.LiteralWire

#print axioms HaltingLCS.NativeGridFeasibility.LiteralWire.weight_rec
#print axioms HaltingLCS.NativeGridFeasibility.LiteralWire.payoff_rec
