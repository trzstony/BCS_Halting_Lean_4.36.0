module

public import Papers.LowTotalDegree.BCSHalting.NumericRepeatedColumns
public import Papers.LowTotalDegree.BCSHalting.NumericBaseFreeColumns
public import Papers.LowTotalDegree.BCSHalting.NumericComparisonSimpleLabels

/-! Exact numeric evaluation of the shifted comparison mask. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.NumericComparisonShift

open Primrec Encodable Turing
open NumericFieldLabels NumericVariableCodes NumericRepeatedLayout NumericBaseOffset
open NumericBaseFreeColumns NumericRepeatedColumns
open NumericComparisonSimpleLabels (fields fields_exact fields_trace_rec fields_context_rec
  fields_x_rec fields_y_rec fields_h_rec fields_s_rec)
open NumericComparisonParity (X Y D gate gate_rec gate_exact)
open MatrixMachineVerifier RationalComparisonRows
open PrecisionMachineChecks (checks)
open scoped BigOperators

variable {Γ Λ F : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Primcodable Γ] [Primcodable Λ] [Fintype Γ] [Fintype Λ] [Field F] {q : ℕ}

def block (e : F ≃ Fin q) (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ)
    (p : List Γ × ℕ × ℕ × ℕ) : List ℕ :=
  let qx := (p.1, p.2.1)
  let y := p.2.2.1
  let s := p.2.2.2
  let pivot := machinePivot n k hk M qx
  (machineFreeCodes n k hk M qx).map (fun j => gate e ((y == pivot) || (y == j)) s)

def blocks (e : F ≃ Fin q) (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ)
    (p : List Γ × ℕ × ℕ × ℕ) : List (List ℕ) :=
  let xs := tupleEntries p.2.1
  let ys := tupleEntries p.2.2.1
  let s := tupleEntries p.2.2.2
  (List.range xs.length).map (fun i =>
    block e n k hk M (p.1, xs.getD i 0, ys.getD i 0, s.getD i 0))

def mergeAdd (e : F ≃ Fin q) (h : ℕ) (s : List ℕ) : List ℕ :=
  (List.range s.length).map (fun i =>
    labelOp e (· + ·) ((tupleEntries h).getD i 0) (s.getD i 0))

def cmpSecond (e : F ≃ Fin q) (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ)
    (p : List Γ × ℕ) : ℕ :=
  let a := fields p.2
  let inc := (blocks e n k hk M (p.1, a.x, a.y, a.s)).flatten
  leftCode a.x (tupleCode (mergeAdd e a.h inc)) (lookup e (fun z => (e (z+1)).val)
    a.context) a.trace


theorem block_computable (e : F ≃ Fin q) (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) :
    Computable (block e n k hk M) := by
  let A := List Γ × ℕ × ℕ × ℕ
  let B := A × ℕ
  have hQ : Computable (fun p : A => (p.1, p.2.1)) :=
    Computable.fst.pair (Computable.fst.comp Computable.snd)
  have hY : Computable (fun p : B => p.1.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
  have hS : Computable (fun p : B => p.1.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
  have hP := (machinePivot_computable n k hk M).comp (hQ.comp (Computable.fst :
    Computable (fun p : B => p.1)))
  have hC := (machineFreeCodes_computable n k hk M).comp hQ
  have hStep : Computable₂ (fun (p : A) j => gate e
      ((p.2.2.1 == machinePivot n k hk M (p.1, p.2.1)) || (p.2.2.1 == j)) p.2.2.2) :=
    ((gate_rec e).to_comp.comp
      (Primrec.or.to_comp.comp (Primrec.beq.to_comp.comp hY hP)
        (Primrec.beq.to_comp.comp hY (Computable.snd : Computable (fun p : B => p.2)))) hS).to₂
  exact ComputableListMap.list_map _ _ 0 hC hStep

theorem blocks_computable (e : F ≃ Fin q) (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) :
    Computable (blocks e n k hk M) := by
  let A := List Γ × ℕ × ℕ × ℕ
  let B := A × ℕ
  have hX : Computable (fun p : A => tupleEntries p.2.1) :=
    tupleEntries_rec.to_comp.comp (Computable.fst.comp Computable.snd)
  have hY : Computable (fun p : A => tupleEntries p.2.2.1) :=
    tupleEntries_rec.to_comp.comp (Computable.fst.comp (Computable.snd.comp Computable.snd))
  have hS : Computable (fun p : A => tupleEntries p.2.2.2) :=
    tupleEntries_rec.to_comp.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hGet (f : A → List ℕ) (hf : Computable f) : Computable (fun p : B => (f p.1).getD p.2 0) :=
    (list_getD 0).to_comp.comp (hf.comp Computable.fst) Computable.snd
  have hu : Computable (fun p : B => p.1.1) := Computable.fst.comp Computable.fst
  have hArg := hu.pair ((hGet _ hX).pair ((hGet _ hY).pair (hGet _ hS)))
  have hStep : Computable₂ (fun (p : A) i => block e n k hk M
      (p.1, (tupleEntries p.2.1).getD i 0, (tupleEntries p.2.2.1).getD i 0,
        (tupleEntries p.2.2.2).getD i 0)) :=
    ((block_computable e n k hk M).comp hArg).to₂
  exact ComputableListMap.range_map _ _ (Computable.list_length.comp hX) hStep

theorem mergeAdd_rec (e : F ≃ Fin q) : Primrec₂ (mergeAdd e) := by
  let A := ℕ × List ℕ
  let B := A × ℕ
  have hH : Primrec (fun p : B => (tupleEntries p.1.1).getD p.2 0) :=
    (list_getD 0).comp (tupleEntries_rec.comp (fst.comp fst)) snd
  have hS : Primrec (fun p : B => p.1.2.getD p.2 0) := (list_getD 0).comp (snd.comp fst) snd
  have hStep := ((labelOp_rec e (· + ·)).comp hH hS).to₂
  exact (list_map (list_range.comp (list_length.comp snd)) hStep).to₂

theorem cmpSecond_computable (e : F ≃ Fin q) (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) :
    Computable (cmpSecond e n k hk M) := by
  let A := List Γ × ℕ
  have hu : Computable (fun p : A => p.1) := Computable.fst
  have hz : Computable (fun p : A => p.2) := Computable.snd
  have hx := fields_x_rec.to_comp.comp hz
  have hy := fields_y_rec.to_comp.comp hz
  have hh := fields_h_rec.to_comp.comp hz
  have hs := fields_s_rec.to_comp.comp hz
  have ht := fields_trace_rec.to_comp.comp hz
  have hc := (lookup_rec e (fun z => (e (z+1)).val)).to_comp.comp
    (fields_context_rec.to_comp.comp hz)
  have hB := (blocks_computable e n k hk M).comp (hu.pair (hx.pair (hy.pair hs)))
  have hF := list_flatten.to_comp.comp hB
  have hm := tupleCode_rec.to_comp.comp ((mergeAdd_rec e).to_comp.comp hh hF)
  exact BaseLayoutNumericCodes.left_rec.to_comp.comp (Primrec₂.natPair.to_comp.comp hx
    (Primrec₂.natPair.to_comp.comp hm (Primrec₂.natPair.to_comp.comp hc ht)))

section Exact

variable [Algebra (ZMod 2) F]

private theorem gate_linear {A B : Type} [Fintype A] [Nonempty A] [Fintype B]
    [LinearOrder B] [Encodable B] (e : F ≃ Fin q) (D : BaseGame.Layout A B)
    (x : A) (y : B) (j : Fin (BaseAffineData.free D x).card) (s : F) :
    gate e ((encode y == encode (BaseAffineData.pivot D x)) ||
      (encode y == encode (BaseAffineData.var D x j).val)) (e s).val =
      (e (algebraMap (ZMod 2) F ((BaseAffineData.data D).linear x y 0 j) * s)).val := by
  have hp : (encode y == encode (BaseAffineData.pivot D x)) =
      decide (y = BaseAffineData.pivot D x) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, encode_inj, decide_eq_true_eq]
  have hj : (encode y == encode (BaseAffineData.var D x j).val) =
      decide ((BaseAffineData.var D x j).val = y) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, encode_inj, decide_eq_true_eq]
    exact eq_comm
  rw [gate_exact, hp, hj]
  change (e (algebraMap (ZMod 2) F (BaseAffineData.ofBool _) * s)).val =
    (e (algebraMap (ZMod 2) F (if y = BaseAffineData.pivot D x ∨
      (BaseAffineData.var D x j).val = y then 1 else 0) * s)).val
  by_cases hy : y = BaseAffineData.pivot D x <;>
    by_cases hv : (BaseAffineData.var D x j).val = y <;>
    simp [hy, hv, BaseAffineData.ofBool]

set_option maxSynthPendingDepth 45 in
set_option synthInstance.maxSize 850 in
theorem block_exact (e : F ≃ Fin q) (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ)
    (u : List Γ) (x : X n k hk M u) (y : Y n k hk M u) (s : F) :
    let c := checks n k hk (EJPrecisionBounds.bounds n) M u
    letI := variableOrder (n + 1) c M u
    let P := BaseAffineData.data (MatrixMachineBase.layout (n + 1) c M u)
    block e n k hk M (u, encode x, encode y, (e s).val) =
      List.ofFn (fun j : Fin (P.width x) => (e (algebraMap (ZMod 2) F (P.linear x y 0
        j) * s)).val) := by
  let c := checks n k hk (EJPrecisionBounds.bounds n) M u
  let _ := variableOrder (n + 1) c M u
  let D₀ := MatrixMachineBase.layout (n + 1) c M u
  unfold block
  change (machineFreeCodes n k hk M (u, encode x)).map (fun j =>
    gate e ((encode y == machinePivot n k hk M (u, encode x)) || (encode y == j)) (e s).val) = _
  rw [machineFreeCodes_exact n k hk M u x, machinePivot_exact n k hk M u x, List.map_ofFn]
  exact congrArg List.ofFn (funext (fun j => gate_linear e D₀ x y j s))

private theorem range_map_three {A : Type} {r : ℕ} (a b c : Fin r → ℕ) (f : ℕ → ℕ → ℕ → A) :
    (List.range r).map (fun i => f ((List.ofFn a).getD i 0) ((List.ofFn b).getD i 0)
      ((List.ofFn c).getD i 0)) = List.ofFn (fun i => f (a i) (b i) (c i)) := by
  apply List.ext_getElem
  · simp
  · intro i hL hR
    have hi : i < r := by simpa using hR
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getD_eq_getElem _ _ (by simp [hi]),
      List.getD_eq_getElem _ _ (by simp [hi])]
    simp only [List.getElem_ofFn]

set_option maxSynthPendingDepth 50 in
set_option synthInstance.maxSize 850 in
theorem blocks_exact (e : F ≃ Fin q) (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ)
    (u : List Γ) (r : ℕ) (xs : Fin r → X n k hk M u) (ys : Fin r → Y n k hk M u) (s : Fin r → F) :
    letI : Encodable F := Encodable.ofEquiv (Fin q) e
    let c := checks n k hk (EJPrecisionBounds.bounds n) M u
    letI := variableOrder (n + 1) c M u
    let P := BaseAffineData.data (MatrixMachineBase.layout (n + 1) c M u)
    blocks e n k hk M (u, encode xs, encode ys, encode s) =
      List.ofFn (fun i : Fin r => List.ofFn
        (fun j : Fin (P.width (xs i)) => (e (algebraMap (ZMod 2) F (P.linear (xs i)
          (ys i) 0 j) * s i)).val)) := by
  let : Encodable F := Encodable.ofEquiv (Fin q) e
  unfold blocks
  simp only [tupleEntries_exact, List.length_ofFn]
  have h := range_map_three (fun i => encode (xs i)) (fun i => encode (ys i)) (fun i
    => encode (s i))
    (fun a b c => block e n k hk M (u, a, b, c))
  rw [h]
  exact congrArg List.ofFn (funext (fun i => block_exact e n k hk M u (xs i) (ys i) (s i)))

set_option maxSynthPendingDepth 50 in
set_option synthInstance.maxSize 850 in
theorem flatten_exact (e : F ≃ Fin q) (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ)
    (u : List Γ) (r : ℕ) (xs : Fin r → X n k hk M u) (ys : Fin r → Y n k hk M u) (s : Fin r → F) :
    letI : Encodable F := Encodable.ofEquiv (Fin q) e
    (blocks e n k hk M (u, encode xs, encode ys, encode s)).flatten =
      List.ofFn (fun j => (e ((ConcreteComparisonVerifier.originalLinear (D n k hk M u r)
        xs ys).transpose.mulVec s j)).val) := by
  let : Encodable F := Encodable.ofEquiv (Fin q) e
  let c := checks n k hk (EJPrecisionBounds.bounds n) M u
  let _ := variableOrder (n + 1) c M u
  let P := BaseAffineData.data (MatrixMachineBase.layout (n + 1) c M u)
  rw [blocks_exact e n k hk M u r xs ys s, blockFlatten]
  apply congrArg List.ofFn
  funext j
  have h := oneBlock P xs ys s j
  exact congrArg (fun a => (e a).val) h.symm

omit [Algebra (ZMod 2) F] in
theorem mergeAdd_exact (e : F ≃ Fin q) {w b : ℕ} (hb : w ≤ b) (h : Fin b → F) (s : Fin w → F) :
    letI : Encodable F := Encodable.ofEquiv (Fin q) e
    mergeAdd e (encode h) (List.ofFn (fun i => (e (s i)).val)) =
      List.ofFn (fun i => (e (UniformMaskPrefix.restrict hb h i + s i)).val) := by
  let : Encodable F := Encodable.ofEquiv (Fin q) e
  apply List.ext_getElem
  · simp [mergeAdd]
  · intro i hi₁ hi₂
    have hi : i < w := by simpa only [List.length_ofFn] using hi₂
    have hib : i < b := hi.trans_le hb
    simp only [mergeAdd, entries_exact e, List.length_ofFn, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by simp [hib]), List.getD_eq_getElem _ _ (by simp [hi])]
    simp only [List.getElem_ofFn, labelOp_exact, UniformMaskPrefix.restrict]
    rfl

variable [DecidableEq F]

set_option maxSynthPendingDepth 55 in
set_option synthInstance.maxSize 1100 in
theorem cmpSecond_exact (e : F ≃ Fin q) (T : TraceTable F) (n k : ℕ) (hk : 0 < k)
    (M : TM0.Machine Γ Λ) (u : List Γ) (r b : ℕ) (hb : ∀ x, (D n k hk M u r).width x ≤ b)
    (a : RowIndex (Fin r → X n k hk M u) (Fin r → Y n k hk M u) F b r) :
    letI : Encodable F := Encodable.ofEquiv (Fin q) e
    cmpSecond e n k hk M (u, encode a) = encode ((eqRow T (D n k hk M u r) hb a).1 1) := by
  let : Encodable F := Encodable.ofEquiv (Fin q) e
  let P := D n k hk M u r
  have hf := fields_exact a
  unfold cmpSecond
  change leftCode (fields (encode a)).x (tupleCode (mergeAdd e (fields (encode a)).h
    (blocks e n k hk M (u, (fields (encode a)).x, (fields (encode a)).y, (fields
      (encode a)).s)).flatten))
    (lookup e (fun z => (e (z+1)).val) (fields (encode a)).context) (fields (encode a)).trace = _
  rw [hf]
  change leftCode (encode a.2.1.1) (tupleCode (mergeAdd e (encode a.2.2.1)
    (blocks e n k hk M (u, encode a.2.1.1, encode a.2.1.2, encode a.2.2.2)).flatten))
    (lookup e (fun z => (e (z+1)).val) (e a.1.2).val) (encode a.1.1) = _
  rw [flatten_exact e n k hk M u r a.2.1.1 a.2.1.2 a.2.2.2,
    mergeAdd_exact e (hb a.2.1.1), tupleCode_exact e, lookup_exact]
  change leftCode (encode a.2.1.1) (encode (UniformMaskPrefix.restrict (hb a.2.1.1) a.2.2.1 +
    (ConcreteComparisonVerifier.originalLinear P a.2.1.1 a.2.1.2).transpose.mulVec a.2.2.2))
    (encode (a.1.2+1)) (encode a.1.1) = _
  rw [← ConcreteComparisonVerifier.restrict_shift P hb, leftCode_exact P a.2.1.1]
  rcases a with ⟨⟨t, z⟩, ⟨⟨x, y⟩, h, s⟩⟩
  rfl

end Exact

end Papers.LowTotalDegree.BCSHalting.NumericComparisonShift
