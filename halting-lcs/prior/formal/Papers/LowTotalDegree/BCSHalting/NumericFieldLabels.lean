module

public import Papers.LowTotalDegree.BCSHalting.NumericWireLines
public import Papers.LowTotalDegree.BCSHalting.NumericRepeatedLayout

/-! Bounded lookup for arithmetic in the fixed, numerically labelled field. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.NumericFieldLabels

open Primrec Encodable
open NumericWireLines NumericRepeatedLayout FiniteWireTupleCodes
open scoped BigOperators

variable {F : Type} [Field F] {q : ℕ}

def nfin (e : F ≃ Fin q) (n : ℕ) : Fin q :=
  (decode (α := Fin q) n).getD (e 0)

theorem nfin_rec (e : F ≃ Fin q) : Primrec (nfin e) :=
  option_getD.comp Primrec.decode (const _)

@[simp] theorem nfin_exact (e : F ≃ Fin q) (x : Fin q) : nfin e x.val = x := by
  change (decode (encode x)).getD (e 0) = _
  rw [encodek, Option.getD_some]

def lookup (e : F ≃ Fin q) {A : Type} (f : F → A) (x : ℕ) : A := f (e.symm (nfin e x))

theorem lookup_rec (e : F ≃ Fin q) {A : Type} [Primcodable A] (f : F → A) : Primrec (lookup e f) :=
  (Primrec.dom_finite (fun x : Fin q => f (e.symm x))).comp (nfin_rec e)

@[simp] theorem lookup_exact (e : F ≃ Fin q) {A : Type} (f : F → A) (x : F) :
    lookup e f (e x).val = f x := by simp [lookup]

def labelOp (e : F ≃ Fin q) (f : F → F → F) (x y : ℕ) : ℕ :=
  (e (f (e.symm (nfin e x)) (e.symm (nfin e y)))).val

theorem labelOp_rec (e : F ≃ Fin q) (f : F → F → F) : Primrec₂ (labelOp e f) :=
  ((Primrec.dom_finite (fun p : Fin q × Fin q => (e (f (e.symm p.1) (e.symm p.2))).val)).comp
    (((nfin_rec e).comp fst).pair ((nfin_rec e).comp snd))).to₂

@[simp] theorem labelOp_exact (e : F ≃ Fin q) (f : F → F → F) (x y : F) :
    labelOp e f (e x).val (e y).val = (e (f x y)).val := by simp [labelOp]

def sumLabels (e : F ≃ Fin q) (l : List ℕ) : ℕ :=
  l.foldr (labelOp e (· + ·)) (e 0).val

theorem sumLabels_rec (e : F ≃ Fin q) : Primrec (sumLabels e) :=
  list_foldr .id (const _) (((labelOp_rec e (· + ·)).comp fst snd).comp snd).to₂

theorem sumLabels_exact (e : F ≃ Fin q) (l : List F) :
    sumLabels e (l.map fun a => (e a).val) = (e l.sum).val := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change labelOp e (· + ·) (e a).val (sumLabels e (l.map fun a => (e a).val)) = _
    rw [ih, labelOp_exact]
    rfl

theorem sumLabels_ofFn (e : F ≃ Fin q) {n : ℕ} (f : Fin n → F) :
    sumLabels e (List.ofFn fun i => (e (f i)).val) = (e (∑ i, f i)).val := by
  have h := sumLabels_exact e (List.ofFn f)
  rw [List.map_ofFn, List.sum_ofFn] at h
  exact h

def tupleCode (l : List ℕ) : ℕ := encode (indexed l)

theorem tupleCode_rec : Primrec tupleCode :=
  Primrec.encode.comp indexed_rec

omit [Field F] in
theorem tupleCode_exact (e : F ≃ Fin q) {n : ℕ} (f : Fin n → F) :
    letI : Encodable F := Encodable.ofEquiv (Fin q) e
    tupleCode (List.ofFn fun i => (e (f i)).val) = encode f := by
  let : Encodable F := Encodable.ofEquiv (Fin q) e
  rw [tuple_code_eq]
  rfl

omit [Field F] in
theorem entries_exact (e : F ≃ Fin q) {n : ℕ} (f : Fin n → F) :
    letI : Encodable F := Encodable.ofEquiv (Fin q) e
    tupleEntries (encode f) = List.ofFn fun i => (e (f i)).val := by
  let : Encodable F := Encodable.ofEquiv (Fin q) e
  exact tupleEntries_exact f

end Papers.LowTotalDegree.BCSHalting.NumericFieldLabels
