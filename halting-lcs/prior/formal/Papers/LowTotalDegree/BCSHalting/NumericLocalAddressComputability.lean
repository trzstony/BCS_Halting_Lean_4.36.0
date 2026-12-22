module

public import Papers.LowTotalDegree.BCSHalting.NumericLocalAddresses

/-! Primitive-recursive evaluation of both local variable labels. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.NumericLocalAddressComputability

open Primrec Encodable
open NumericLocalAddresses NumericFieldLabels NumericLineRanks NumericVariableCodes
open BaseLayoutNumericCodes (left_rec right_rec)

variable {F : Type} [Field F] {q : ℕ}

theorem pointDigits_rec (e : F ≃ Fin q) :
    Primrec (fun p : ℕ × ℕ × ℕ => pointDigits e p.1 p.2.1 p.2.2) := by
  let A := ℕ × ℕ × ℕ
  let B := A × ℕ
  have hw : Primrec (fun p : A => List.range p.1) := list_range.comp fst
  have ha : Primrec (fun p : B => digit q (rankFirst q p.1.1 p.1.2.1) p.2) :=
    (digit_rec q).comp ((rankFirst_rec q).comp (fst.comp fst) (fst.comp (snd.comp fst))) snd
  have hb : Primrec (fun p : B => digit q (rankSecond q p.1.1 p.1.2.1) p.2) :=
    (digit_rec q).comp ((rankSecond_rec q).comp (fst.comp fst) (fst.comp (snd.comp fst))) snd
  have hz : Primrec (fun p : B => p.1.2.2) := snd.comp (snd.comp fst)
  have hSub := (labelOp_rec e (· - ·)).comp hb ha
  have hMul := (labelOp_rec e (· * ·)).comp hz hSub
  have hAdd := (labelOp_rec e (· + ·)).comp ha hMul
  exact list_map hw hAdd.to₂

private theorem pointPayload_rec (e : F ≃ Fin q) :
    Primrec (fun a : ℕ × ℕ × ℕ => pointDigits e a.1 a.2.1
      (labelOp e (· / ·) a.2.2.unpair.2 a.2.2.unpair.1)) := by
  let A := ℕ × ℕ × ℕ
  have ha : Primrec (fun p : A => p.2.2.unpair.1) := fst.comp (unpair.comp (snd.comp snd))
  have hb : Primrec (fun p : A => p.2.2.unpair.2) := snd.comp (unpair.comp (snd.comp snd))
  have hq : Primrec (fun p : A => labelOp e (· / ·) p.2.2.unpair.2 p.2.2.unpair.1) :=
    (labelOp_rec e (· / ·)).comp hb ha
  have hArg : Primrec (fun p : A => (p.1, p.2.1, labelOp e (· / ·) p.2.2.unpair.2
    p.2.2.unpair.1)) :=
    fst.pair ((fst.comp snd).pair hq)
  exact (pointDigits_rec e).comp hArg


private theorem pointPayload_comp {A : Type} [Primcodable A] (e : F ≃ Fin q)
    {w l i : A → ℕ} (hw : Primrec w) (hl : Primrec l) (hi : Primrec i) :
    Primrec (fun p => pointDigits e (w p) (l p)
      (labelOp e (· / ·) (i p).unpair.2 (i p).unpair.1)) := by
  have h := (pointPayload_rec e).comp (hw.pair (hl.pair hi))
  exact h

theorem leftAddr_rec (e : F ≃ Fin q) :
    Primrec (fun p : ℕ × ℕ × ℕ × ℕ => leftAddr e p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let A := ℕ × ℕ × ℕ × ℕ
  have hw : Primrec (fun p : A => p.1) := fst
  have hx : Primrec (fun p : A => p.2.1) := fst.comp snd
  have hline : Primrec (fun p : A => p.2.2.1) := fst.comp (snd.comp snd)
  have hIndex : Primrec (fun p : A => p.2.2.2) := snd.comp (snd.comp snd)
  have h₁ := (fst.comp unpair).comp hIndex
  have h₂ := (snd.comp unpair).comp hIndex
  have hP := pointPayload_comp e (Primrec.succ.comp hw) hline hIndex
  have hM := tupleCode_rec.comp (list_take.comp hw hP)
  have hC := (list_getD (e 0).val).comp hP hw
  have hLeft := left_rec.comp (Primrec₂.natPair.comp hx
    (Primrec₂.natPair.comp hM (Primrec₂.natPair.comp hC h₁)))
  have hSlope := (right_rec.comp (right_rec.comp left_rec)).comp
    (Primrec₂.natPair.comp hx (Primrec₂.natPair.comp hline h₂))
  have hSelect := Primrec.cond (Primrec.beq.comp h₁ (const (e 0).val)) hSlope hLeft
  refine hSelect.of_eq ?_
  intro p
  unfold leftAddr addressCode
  dsimp only
  cases (Nat.unpair p.2.2.2).1 == (e 0).val <;>
    simp only [Bool.cond_true, Bool.cond_false] <;> rfl

theorem rightAddr_rec (e : F ≃ Fin q) :
    Primrec (fun p : ℕ × ℕ × ℕ × ℕ => rightAddr e p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let A := ℕ × ℕ × ℕ × ℕ
  have hw : Primrec (fun p : A => p.1) := fst
  have hx : Primrec (fun p : A => p.2.1) := fst.comp snd
  have hline : Primrec (fun p : A => p.2.2.1) := fst.comp (snd.comp snd)
  have hIndex : Primrec (fun p : A => p.2.2.2) := snd.comp (snd.comp snd)
  have h₁ := (fst.comp unpair).comp hIndex
  have h₂ := (snd.comp unpair).comp hIndex
  have hP := pointPayload_comp e hw hline hIndex
  have hM := tupleCode_rec.comp hP
  have hRight := (right_rec.comp left_rec).comp (Primrec₂.natPair.comp hx
    (Primrec₂.natPair.comp hM h₁))
  have hSlope := (right_rec.comp (right_rec.comp right_rec)).comp
    (Primrec₂.natPair.comp hx (Primrec₂.natPair.comp hline h₂))
  have hSelect := Primrec.cond (Primrec.beq.comp h₁ (const (e 0).val)) hSlope hRight
  refine hSelect.of_eq ?_
  intro p
  unfold rightAddr addressCode
  dsimp only
  cases (Nat.unpair p.2.2.2).1 == (e 0).val <;>
    simp only [Bool.cond_true, Bool.cond_false] <;> rfl

theorem entryCode_rec (e : F ≃ Fin q) : Primrec₂ (entryCode e) := by
  let A := ℕ × ℕ
  have h₀ : Primrec (fun p : A => p.1.unpair.1) := fst.comp (unpair.comp fst)
  have h₁ : Primrec (fun p : A => p.1.unpair.2) := snd.comp (unpair.comp fst)
  have hx := unpair.comp h₀
  have hy := unpair.comp h₁
  have h₂ := Primrec₂.natPair.comp ((labelOp_rec e (· + ·)).comp (fst.comp hx) (fst.comp hy))
    ((labelOp_rec e (· + ·)).comp (snd.comp hx) (snd.comp hy))
  change Primrec (fun p : A => entryCode e p.1 p.2)
  apply (Primrec.cond (Primrec.beq.comp snd (const 0)) h₀
    (Primrec.cond (Primrec.beq.comp snd (const 1)) h₁ h₂)).of_eq
  intro p
  simp [entryCode, Bool.cond_eq_ite]

theorem leftLocal_rec (e : F ≃ Fin q) :
    Primrec (fun p : ℕ × ℕ × ℕ => leftLocal e p.1 p.2.1 p.2.2) := by
  let A := ℕ × ℕ × ℕ
  have hRow : Primrec (fun p : A => p.2.1.unpair) := unpair.comp (fst.comp snd)
  have hL : Primrec (fun p : A => p.2.1.unpair.2.unpair) := unpair.comp (snd.comp hRow)
  have hEntry := (entryCode_rec e).comp (snd.comp hL) (snd.comp snd)
  have hArg : Primrec (fun p : A => (p.1, p.2.1.unpair.1, p.2.1.unpair.2.unpair.1,
      entryCode e p.2.1.unpair.2.unpair.2 p.2.2)) :=
    fst.pair ((fst.comp hRow).pair ((fst.comp hL).pair hEntry))
  exact (leftAddr_rec e).comp hArg

theorem rightLocal_rec (e : F ≃ Fin q) :
    Primrec (fun p : ℕ × ℕ × ℕ => rightLocal e p.1 p.2.1 p.2.2) := by
  let A := ℕ × ℕ × ℕ
  have hRow : Primrec (fun p : A => p.2.1.unpair) := unpair.comp (fst.comp snd)
  have hL : Primrec (fun p : A => p.2.1.unpair.2.unpair) := unpair.comp (snd.comp hRow)
  have hEntry := (entryCode_rec e).comp (snd.comp hL) (snd.comp snd)
  have hArg : Primrec (fun p : A => (p.1, p.2.1.unpair.1, p.2.1.unpair.2.unpair.1,
      entryCode e p.2.1.unpair.2.unpair.2 p.2.2)) :=
    fst.pair ((fst.comp hRow).pair ((fst.comp hL).pair hEntry))
  exact (rightAddr_rec e).comp hArg

end Papers.LowTotalDegree.BCSHalting.NumericLocalAddressComputability
