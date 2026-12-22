module

public import Papers.LowTotalDegree.BCSHalting.NumericFieldLabels
public import Papers.LowTotalDegree.BCSHalting.NumericBaseOffset
public import Papers.LowTotalDegree.BCSHalting.SerializedRevisedVerifier

/-! Comparison parity from the actual offset bits, right mask and trace table. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.NumericComparisonParity

open Primrec Encodable Turing
open NumericFieldLabels NumericRepeatedLayout NumericBaseOffset
open RationalComparisonRows ThreeVariableVerifierCore
open MatrixMachineVerifier
open PrecisionMachineChecks (checks)
open scoped BigOperators

variable {F : Type} [Field F] {q : ℕ}

def gate (e : F ≃ Fin q) (f : Bool) (x : ℕ) : ℕ :=
  bif f then x else (e 0).val

theorem gate_rec (e : F ≃ Fin q) : Primrec₂ (gate e) :=
  (Primrec.cond fst snd (const _)).to₂

theorem gate_exact (e : F ≃ Fin q) [Algebra (ZMod 2) F] (f : Bool) (x : F) :
    gate e f (e x).val = (e (algebraMap (ZMod 2) F (BaseAffineData.ofBool f) * x)).val := by
  cases f <;> simp [gate, BaseAffineData.ofBool]

private theorem ofFn_getD {n : ℕ} (f : Fin n → ℕ) (i : Fin n) :
    (List.ofFn f).getD i.val 0 = f i := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

private theorem range_map_three {A : Type} {r : ℕ} (a b c : Fin r → ℕ) (f : ℕ → ℕ → ℕ → A) :
    (List.range r).map (fun i => f ((List.ofFn a).getD i 0) ((List.ofFn b).getD i 0)
      ((List.ofFn c).getD i 0)) = List.ofFn (fun i => f (a i) (b i) (c i)) := by
  apply List.ext_getElem
  · simp
  · intro i hL hR
    have hi : i < r := by simpa using hR
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [ofFn_getD a ⟨i, hi⟩, ofFn_getD b ⟨i, hi⟩, ofFn_getD c ⟨i, hi⟩]

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Primcodable Γ] [Primcodable Λ] [Fintype Γ] [Fintype Λ]

abbrev X (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (u : List Γ) :=
  MatrixMachineBase.Row (n + 1) (MatrixMachineBase.signedRelators (n + 1)
    (checks n k hk (EJPrecisionBounds.bounds n) M u) M u)

abbrev Y (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (u : List Γ) :=
  MatrixMachineBase.Variable (n + 1) (MatrixMachineBase.signedRelators (n + 1)
    (checks n k hk (EJPrecisionBounds.bounds n) M u) M u)

set_option maxSynthPendingDepth 50 in
set_option synthInstance.maxSize 850 in
abbrev D (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (u : List Γ) (r : ℕ) :
    AffineGameReuse.Data (Fin r → X n k hk M u) (Fin r → Y n k hk M u) r :=
  let c := checks n k hk (EJPrecisionBounds.bounds n) M u
  letI := variableOrder (n + 1) c M u
  RepeatedAffineData.data (BaseAffineData.data (MatrixMachineBase.layout (n + 1) c M u)) r

def sumInput (e : F ≃ Fin q) (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ)
    (p : List Γ × ℕ × ℕ × ℕ) : ℕ :=
  let xs := tupleEntries p.2.1
  let ys := tupleEntries p.2.2.1
  let s := tupleEntries p.2.2.2
  sumLabels e ((List.range xs.length).map (fun i =>
    gate e (machineOffset n k hk M (p.1, xs.getD i 0, ys.getD i 0)) (s.getD i 0)))

theorem sumInput_computable (e : F ≃ Fin q) (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) :
    Computable (sumInput e n k hk M) := by
  let A := List Γ × ℕ × ℕ × ℕ
  let B := A × ℕ
  have hu : Computable (fun p : B => p.1.1) := Computable.fst.comp Computable.fst
  have hX : Computable (fun p : A => tupleEntries p.2.1) :=
    tupleEntries_rec.to_comp.comp (Computable.fst.comp Computable.snd)
  have hY : Computable (fun p : A => tupleEntries p.2.2.1) :=
    tupleEntries_rec.to_comp.comp (Computable.fst.comp (Computable.snd.comp Computable.snd))
  have hS : Computable (fun p : A => tupleEntries p.2.2.2) :=
    tupleEntries_rec.to_comp.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have getX := (list_getD 0).to_comp.comp (hX.comp (Computable.fst : Computable (fun p : B => p.1)))
    (Computable.snd : Computable (fun p : B => p.2))
  have getY := (list_getD 0).to_comp.comp (hY.comp (Computable.fst : Computable (fun p : B => p.1)))
    (Computable.snd : Computable (fun p : B => p.2))
  have getS := (list_getD 0).to_comp.comp (hS.comp (Computable.fst : Computable (fun p : B => p.1)))
    (Computable.snd : Computable (fun p : B => p.2))
  have hStep : Computable₂ (fun (p : A) (i : ℕ) => gate e (machineOffset n k hk M
      (p.1, (tupleEntries p.2.1).getD i 0, (tupleEntries p.2.2.1).getD i 0))
      ((tupleEntries p.2.2.2).getD i 0)) :=
    ((gate_rec e).to_comp.comp ((machineOffset_computable n k hk M).comp (hu.pair (getX.pair getY)))
      getS).to₂
  exact (sumLabels_rec e).to_comp.comp
    (ComputableListMap.range_map _ _ (Computable.list_length.comp hX) hStep)

set_option maxSynthPendingDepth 50 in
set_option synthInstance.maxSize 850 in
theorem sumInput_exact (e : F ≃ Fin q) [Algebra (ZMod 2) F] (n k : ℕ) (hk : 0 < k)
    (M : TM0.Machine Γ Λ) (u : List Γ) (r : ℕ) (xs : Fin r → X n k hk M u)
    (ys : Fin r → Y n k hk M u) (s : Fin r → F) :
    letI : Encodable F := Encodable.ofEquiv (Fin q) e
    sumInput e n k hk M (u, encode xs, encode ys, encode s) =
      (e (∑ i, algebraMap (ZMod 2) F ((D n k hk M u r).offset xs ys i) * s i)).val := by
  let : Encodable F := Encodable.ofEquiv (Fin q) e
  unfold sumInput
  simp only [tupleEntries_exact, List.length_ofFn]
  have h := range_map_three (fun i => encode (xs i)) (fun i => encode (ys i)) (fun i
    => encode (s i))
    (fun a b c => gate e (machineOffset n k hk M (u, a, b)) c)
  rw [h]
  have hg (i : Fin r) : gate e (machineOffset n k hk M (u, encode (xs i), encode (ys i)))
      (e (s i)).val =
      (e (algebraMap (ZMod 2) F ((D n k hk M u r).offset xs ys i) * s i)).val := by
    rw [gate_exact, machineOffset_exact n k hk M u (xs i) (ys i)]
    rfl
  change sumLabels e (List.ofFn fun i => gate e
    (machineOffset n k hk M (u, encode (xs i), encode (ys i))) (e (s i)).val) = _
  simp only [hg, sumLabels_ofFn]

def cmpParity (e : F ≃ Fin q) [Algebra (ZMod 2) F] (T : TraceTable F)
    (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (p : List Γ × ℕ) : Bool :=
  let xy := p.2.unpair.2.unpair.1.unpair
  let s := p.2.unpair.2.unpair.2.unpair.2
  lookup e T.bit (labelOp e (· * ·) p.2.unpair.1.unpair.1
    (sumInput e n k hk M (p.1, xy.1, xy.2, s)))

theorem cmpParity_computable (e : F ≃ Fin q) [Algebra (ZMod 2) F] (T : TraceTable F)
    (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) : Computable (cmpParity e T n k hk M) := by
  let A := List Γ × ℕ
  have hu : Computable (fun p : A => p.1) := Computable.fst
  have ha : Computable (fun p : A => p.2) := Computable.snd
  have hRow := (snd.comp unpair).to_comp.comp ha
  have hOut := (fst.comp unpair).to_comp.comp ha
  have hxy := (unpair.comp (fst.comp unpair)).to_comp.comp hRow
  have hS := (snd.comp (unpair.comp (snd.comp unpair))).to_comp.comp hRow
  have ht := (fst.comp unpair).to_comp.comp hOut
  have hSum := (sumInput_computable e n k hk M).comp (hu.pair
    ((Computable.fst.comp hxy).pair ((Computable.snd.comp hxy).pair hS)))
  exact (lookup_rec e T.bit).to_comp.comp ((labelOp_rec e (· * ·)).to_comp.comp ht hSum)

section Exact

variable [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]

omit [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] in
private theorem mul_sum_eq_dot {r : ℕ} (t : F) (o s : Fin r → F) :
    t * (∑ i, o i * s i) = (t • o) ⬝ᵥ s := by
  rw [Finset.mul_sum]
  unfold dotProduct
  exact Finset.sum_congr rfl (fun i _ => (mul_assoc _ _ _).symm)

omit [Fintype F] in
set_option maxSynthPendingDepth 55 in
set_option synthInstance.maxSize 1000 in
theorem cmpParity_exact (e : F ≃ Fin q) (T : TraceTable F) (n k : ℕ) (hk : 0 < k)
    (M : TM0.Machine Γ Λ) (u : List Γ) (r b : ℕ) (hb : ∀ x, (D n k hk M u r).width x ≤ b)
    (a : RowIndex (Fin r → X n k hk M u) (Fin r → Y n k hk M u) F b r) :
    letI : Encodable F := Encodable.ofEquiv (Fin q) e
    cmpParity e T n k hk M (u, encode a) = (eqRow T (D n k hk M u r) hb a).2 := by
  let : Encodable F := Encodable.ofEquiv (Fin q) e
  rcases a with ⟨⟨t, z⟩, ⟨⟨xs, ys⟩, h, s⟩⟩
  unfold cmpParity
  simp only [encode_prod_val, Nat.unpair_pair]
  rw [sumInput_exact e n k hk M u r xs ys s]
  change lookup e T.bit (labelOp e (· * ·) (e t.val).val _) = _
  rw [labelOp_exact, lookup_exact, mul_sum_eq_dot]
  rfl

end Exact

end Papers.LowTotalDegree.BCSHalting.NumericComparisonParity
