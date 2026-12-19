module

public import Papers.LowTotalDegree.BCSHalting.NumericVariableCodes
public import Papers.LowTotalDegree.BCSHalting.NumericComparisonParity

/-! The first and third comparison slots, and the complete tagged parity. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.NumericComparisonSimpleLabels

open Primrec Encodable Turing
open NumericVariableCodes NumericRepeatedLayout RationalComparisonRows
open NumericComparisonParity (X Y D cmpParity cmpParity_exact cmpParity_computable)

structure Fields where
  trace : ℕ
  context : ℕ
  x : ℕ
  y : ℕ
  h : ℕ
  s : ℕ

def fields (j : ℕ) : Fields :=
  let t := j.unpair.1.unpair
  let row := j.unpair.2.unpair
  let xy := row.1.unpair
  let hs := row.2.unpair
  ⟨t.1, t.2, xy.1, xy.2, hs.1, hs.2⟩

theorem fields_trace_rec : Primrec (fun j => (fields j).trace) :=
  fst.comp (unpair.comp (fst.comp unpair))

theorem fields_context_rec : Primrec (fun j => (fields j).context) :=
  snd.comp (unpair.comp (fst.comp unpair))

theorem fields_x_rec : Primrec (fun j => (fields j).x) :=
  fst.comp (unpair.comp (fst.comp (unpair.comp (snd.comp unpair))))

theorem fields_y_rec : Primrec (fun j => (fields j).y) :=
  snd.comp (unpair.comp (fst.comp (unpair.comp (snd.comp unpair))))

theorem fields_h_rec : Primrec (fun j => (fields j).h) :=
  fst.comp (unpair.comp (snd.comp (unpair.comp (snd.comp unpair))))

theorem fields_s_rec : Primrec (fun j => (fields j).s) :=
  snd.comp (unpair.comp (snd.comp (unpair.comp (snd.comp unpair))))

set_option synthInstance.maxSize 850 in
theorem fields_exact {F A B : Type} [Field F] [DecidableEq F] [Encodable F]
    [Encodable A] [Encodable B] {b r : ℕ} (a : RowIndex A B F b r) :
    fields (encode a) =
      ⟨encode a.1.1, encode a.1.2, encode a.2.1.1, encode a.2.1.2, encode a.2.2.1,
        encode a.2.2.2⟩ := by
  rcases a with ⟨⟨t, z⟩, ⟨⟨x, y⟩, h, s⟩⟩
  simp only [fields, encode_prod_val, Nat.unpair_pair]

variable {Γ Λ F : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Primcodable Γ] [Primcodable Λ] [Fintype Γ] [Fintype Λ] [Field F] {q : ℕ}

def cmpFirst (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (p : List Γ × ℕ) : ℕ :=
  let z := fields p.2
  leftCode z.x (prefixCode (tupleWidth n k hk M (p.1, z.x)) z.h) z.context z.trace

def cmpThird (i : ℕ) : ℕ :=
  let z := fields i
  rightCode z.y z.s z.trace

theorem cmpFirst_computable (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) :
    Computable (cmpFirst n k hk M) := by
  let A := List Γ × ℕ
  have hu : Computable (fun p : A => p.1) := Computable.fst
  have ha : Computable (fun p : A => p.2) := Computable.snd
  have hx := fields_x_rec.to_comp.comp ha
  have hh := fields_h_rec.to_comp.comp ha
  have ht := fields_context_rec.to_comp.comp ha
  have htr := fields_trace_rec.to_comp.comp ha
  have hw := (tupleWidth_computable n k hk M).comp (hu.pair hx)
  have hPrefix : Computable (fun p : A =>
      prefixCode (tupleWidth n k hk M (p.1, (fields p.2).x)) (fields p.2).h) :=
    prefixCode_rec.to_comp.comp hw hh
  have hPayload : Computable (fun p : A => Nat.pair (fields p.2).x
    (Nat.pair (prefixCode (tupleWidth n k hk M (p.1, (fields p.2).x)) (fields p.2).h)
      (Nat.pair (fields p.2).context (fields p.2).trace))) :=
    Primrec₂.natPair.to_comp.comp hx (Primrec₂.natPair.to_comp.comp hPrefix
      (Primrec₂.natPair.to_comp.comp ht htr))
  exact BaseLayoutNumericCodes.left_rec.to_comp.comp hPayload

theorem cmpThird_rec : Primrec cmpThird :=
  (BaseLayoutNumericCodes.right_rec.comp BaseLayoutNumericCodes.left_rec).comp
    (Primrec₂.natPair.comp fields_y_rec (Primrec₂.natPair.comp fields_s_rec fields_trace_rec))

section Exact

variable [DecidableEq F] [Algebra (ZMod 2) F]

set_option maxSynthPendingDepth 55 in
set_option synthInstance.maxSize 1100 in
theorem cmpFirst_exact (e : F ≃ Fin q) (T : TraceTable F) (n k : ℕ) (hk : 0 < k)
    (M : TM0.Machine Γ Λ) (u : List Γ) (r b : ℕ) (hb : ∀ x, (D n k hk M u r).width x ≤ b)
    (a : RowIndex (Fin r → X n k hk M u) (Fin r → Y n k hk M u) F b r) :
    letI : Encodable F := Encodable.ofEquiv (Fin q) e
    cmpFirst n k hk M (u, encode a) = encode ((eqRow T (D n k hk M u r) hb a).1 0) := by
  let : Encodable F := Encodable.ofEquiv (Fin q) e
  unfold cmpFirst
  have hDecode := fields_exact a
  change leftCode (fields (encode a)).x
    (prefixCode (tupleWidth n k hk M (u, (fields (encode a)).x)) (fields (encode a)).h)
    (fields (encode a)).context (fields (encode a)).trace = _
  rw [hDecode]
  change leftCode (encode a.2.1.1) (prefixCode (tupleWidth n k hk M (u, encode a.2.1.1))
    (encode a.2.2.1)) (encode a.1.2) (encode a.1.1) = _
  rw [tupleWidth_exact n k hk M u r a.2.1.1, prefixCode_exact e (hb a.2.1.1), leftCode_exact]
  rcases a with ⟨⟨t, z⟩, ⟨⟨x, y⟩, h, s⟩⟩
  rfl

set_option maxSynthPendingDepth 55 in
set_option synthInstance.maxSize 1100 in
theorem cmpThird_exact (e : F ≃ Fin q) (T : TraceTable F) (n k : ℕ) (hk : 0 < k)
    (M : TM0.Machine Γ Λ) (u : List Γ) (r b : ℕ) (hb : ∀ x, (D n k hk M u r).width x ≤ b)
    (a : RowIndex (Fin r → X n k hk M u) (Fin r → Y n k hk M u) F b r) :
    letI : Encodable F := Encodable.ofEquiv (Fin q) e
    cmpThird (encode a) = encode ((eqRow T (D n k hk M u r) hb a).1 2) := by
  let : Encodable F := Encodable.ofEquiv (Fin q) e
  unfold cmpThird
  rw [fields_exact]
  change rightCode (encode a.2.1.2) (encode a.2.2.2) (encode a.1.1) = _
  rw [rightCode_exact (D n k hk M u r)]
  rcases a with ⟨⟨t, z⟩, ⟨⟨x, y⟩, h, s⟩⟩
  rfl

def tapeParity (e : F ≃ Fin q) (T : TraceTable F)
    (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (p : List Γ × ℕ) : Bool :=
  bif p.2.bodd then false else cmpParity e T n k hk M (p.1, p.2.div2)

omit [DecidableEq F] in
theorem tapeParity_computable (e : F ≃ Fin q) (T : TraceTable F)
    (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) : Computable (tapeParity e T n k hk M) := by
  let A := List Γ × ℕ
  have hi : Computable (fun p : A => p.2) := Computable.snd
  have hu : Computable (fun p : A => p.1) := Computable.fst
  have hc := (cmpParity_computable e T n k hk M).comp (hu.pair (nat_div2.to_comp.comp hi))
  have hCond : Primrec₂ (fun (b c : Bool) => bif b then false else c) :=
    (Primrec.cond fst (const false) snd).to₂
  exact hCond.to_comp.comp (nat_bodd.to_comp.comp hi) hc

variable [Fintype F] [CharP F 2]

set_option synthInstance.maxSize 1250 in
set_option maxSynthPendingDepth 55 in
theorem tapeParity_exact (e : F ≃ Fin q) (T : TraceTable F) (n k : ℕ) (hk : 0 < k)
    (M : TM0.Machine Γ Λ) (u : List Γ) (r b : ℕ) (hr : 0 < r)
    (hb : ∀ x, (D n k hk M u r).width x ≤ b)
    (i : SerializedRevisedVerifier.Index (F := F) (b := b) (D n k hk M u r)) :
    letI : Encodable F := Encodable.ofEquiv (Fin q) e
    tapeParity e T n k hk M (u, encode i) =
      ((SerializedRevisedVerifier.code e T (D n k hk M u r) hb hr).row i).2 := by
  let : Encodable F := Encodable.ofEquiv (Fin q) e
  rcases i with (a | a | a)
  · change (bif (Nat.bit false (encode a)).bodd then false else
      cmpParity e T n k hk M (u, (Nat.bit false (encode a)).div2)) =
      (eqRow T (D n k hk M u r) hb a).2
    simpa only [Nat.bodd_bit, Nat.div2_bit, Bool.cond_false] using cmpParity_exact e T
      n k hk M u r b hb a
  · change (bif (Nat.bit true _).bodd then false else _) = false
    simp only [Nat.bodd_bit, Bool.cond_true]
  · change (bif (Nat.bit true _).bodd then false else _) = false
    simp only [Nat.bodd_bit, Bool.cond_true]

end Exact

end Papers.LowTotalDegree.BCSHalting.NumericComparisonSimpleLabels
