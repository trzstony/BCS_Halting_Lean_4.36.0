module

public import Papers.LowTotalDegree.BCSHalting.FiniteWireTupleCodes
public import Papers.LowTotalDegree.BCSHalting.FiniteWireSets
public import Papers.LowTotalDegree.BCSHalting.RationalLocalRows
import Mathlib.Data.List.GetD

/-! Enumerate local-test line codes from finite labeled field arithmetic.
Repeated draws of the same line are removed in exactly the numeric order. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.NumericWireLines

open Primrec Encodable FiniteWireCodes FiniteWireSets FiniteWireTupleCodes BaseCodeRecognition
open ExecutableTrueIdentities PrecisionWordComputability LocalVerifierSampler

variable {F : Type} {q : ℕ}

def labels (e : F ≃ Fin q) {n : ℕ} (a : Fin n → F) : List (Fin q) :=
  List.ofFn (e ∘ a)

def points (q n : ℕ) : List (List (Fin q)) :=
  exactWords (List.finRange q) n

theorem points_rec (q : ℕ) : Primrec (points q) :=
  exactWords_rec.comp (const _) .id

theorem labels_mem_points (e : F ≃ Fin q) {n : ℕ} (a : Fin n → F) :
    labels e a ∈ points q n := by
  apply (mem_exactWords _ _ _).2
  exact ⟨List.length_ofFn, fun x _ => List.mem_finRange x⟩

theorem of_mem_points (e : F ≃ Fin q) {n : ℕ} {L : List (Fin q)}
    (h : L ∈ points q n) : ∃ a : Fin n → F, L = labels e a := by
  have hlen := ((mem_exactWords _ _ _).1 h).1
  subst n
  refine ⟨fun i => e.symm (L.get i), ?_⟩
  simp [labels, Function.comp_def]

variable [Field F]

def coord (e : F ≃ Fin q) (t : Fin q) (x y : Fin q) : Fin q :=
  e (e.symm x + e.symm t * e.symm y)

def along (e : F ≃ Fin q) (a v : List (Fin q)) (t : Fin q) : List (Fin q) :=
  (List.range a.length).map fun i => coord e t (a.getD i (e 0)) (v.getD i (e 0))

theorem along_rec (e : F ≃ Fin q) :
    Primrec₂ fun av : List (Fin q) × List (Fin q) => fun t => along e av.1 av.2 t := by
  let U := (List (Fin q) × List (Fin q)) × Fin q
  let V := U × ℕ
  have hcoord : Primrec (fun z : Fin q × Fin q × Fin q => coord e z.1 z.2.1 z.2.2) :=
    Primrec.dom_finite _
  have ht : Primrec (fun z : V => z.1.2) := snd.comp fst
  have hA : Primrec (fun z : V => z.1.1.1) := fst.comp (fst.comp fst)
  have hV : Primrec (fun z : V => z.1.1.2) := snd.comp (fst.comp fst)
  have hx : Primrec (fun z : V => z.1.1.1.getD z.2 (e 0)) :=
    (list_getD (e 0)).comp hA snd
  have hy : Primrec (fun z : V => z.1.1.2.getD z.2 (e 0)) :=
    (list_getD (e 0)).comp hV snd
  have hstep : Primrec₂ fun z : U => fun i =>
      coord e z.2 (z.1.1.getD i (e 0)) (z.1.2.getD i (e 0)) :=
    (hcoord.comp (ht.pair (hx.pair hy))).to₂
  exact list_map (list_range.comp (list_length.comp (fst.comp fst))) hstep

theorem along_exact (e : F ≃ Fin q) {n : ℕ} (a v : Fin n → F) (t : Fin q) :
    along e (labels e a) (labels e v) t = labels e (a + e.symm t • v) := by
  apply List.ext_getElem
  · simp [along, labels]
  · intro i hi₁ hi₂
    have h : i < n := by simpa [along, labels] using hi₁
    simp only [along, labels, List.length_ofFn, List.getElem_map, List.getElem_range,
      List.getElem_ofFn, Function.comp_apply]
    rw [List.getD_eq_getElem _ _ (by simpa using h), List.getD_eq_getElem _ _ (by simpa using h)]
    simp [coord]

def pointCode (a : List (Fin q)) : ℕ := encode (indexed (a.map Fin.val))

theorem pointCode_rec (q : ℕ) : Primrec (pointCode (q := q)) :=
  (Primrec.encode.comp indexed_rec).comp
    (list_map .id ((Primrec.dom_finite (Fin.val : Fin q → ℕ)).comp snd).to₂)

omit [Field F] in
theorem pointCode_exact (e : F ≃ Fin q) {n : ℕ} (a : Fin n → F) :
    letI : Encodable F := Encodable.ofEquiv (Fin q) e
    pointCode (labels e a) = encode a := by
  let : Encodable F := Encodable.ofEquiv (Fin q) e
  rw [tuple_code_eq]
  change encode (indexed ((List.ofFn (e ∘ a)).map Fin.val)) = _
  rw [List.map_ofFn]
  rfl

def nonzero (e : F ≃ Fin q) (v : List (Fin q)) : Bool :=
  v.any (fun x => x != e 0)

theorem nonzero_rec (e : F ≃ Fin q) : Primrec (nonzero e) :=
  list_any .id ((Primrec.dom_finite (fun x : Fin q => x != e 0)).comp snd).to₂

theorem nonzero_exact (e : F ≃ Fin q) {n : ℕ} (v : Fin n → F) :
    nonzero e (labels e v) = true ↔ v ≠ 0 := by
  rw [nonzero, List.any_eq_true]
  constructor
  · rintro ⟨x, hx, h⟩ rfl
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    simp at h
  · intro h
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := not_forall.mp (fun hv => h (funext hv))
    exact ⟨e (v i), List.mem_ofFn.mpr ⟨i, rfl⟩, bne_iff_ne.mpr (fun he => hi (e.injective he))⟩

def lineCode (e : F ≃ Fin q) (a v : List (Fin q)) : ℕ :=
  setCode ((List.finRange q).map (fun t => pointCode (along e a v t)))

theorem lineCode_rec (e : F ≃ Fin q) : Primrec₂ (lineCode e) :=
  setCode_rec.comp (list_map (const _) ((pointCode_rec q).comp (along_rec e)).to₂)

variable [Fintype F] [DecidableEq F]

theorem lineCode_exact (e : F ≃ Fin q) {n : ℕ} (a v : Fin n → F) :
    letI : Encodable F := Encodable.ofEquiv (Fin q) e
    lineCode e (labels e a) (labels e v) = encode (EndToEnd.line a v) := by
  let : Encodable F := Encodable.ofEquiv (Fin q) e
  apply setCode_exact
  intro z
  simp only [List.mem_map, along_exact, pointCode_exact]
  constructor
  · rintro ⟨t, _, rfl⟩
    exact ⟨_, EndToEnd.mem_line.mpr ⟨e.symm t, rfl⟩, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨t, rfl⟩ := EndToEnd.mem_line.mp hp
    exact ⟨e t, List.mem_finRange _, by rw [Equiv.symm_apply_apply]⟩

def rawLineCodes (e : F ≃ Fin q) (n : ℕ) : List ℕ :=
  (points q n).flatMap fun a =>
    ((points q n).filter (nonzero e)).map (lineCode e a)

omit [Fintype F] [DecidableEq F] in
theorem rawLineCodes_rec (e : F ≃ Fin q) : Primrec (rawLineCodes e) := by
  let U := ℕ × List (Fin q)
  have hv : Primrec fun z : U => (points q z.1).filter (nonzero e) :=
    PrecisionGateComputability.filter_rec _ _ ((points_rec q).comp fst) ((nonzero_rec e).comp snd)
  exact list_flatMap (points_rec q)
    ((list_map hv ((lineCode_rec e).comp (snd.comp fst) snd).to₂).to₂)

theorem rawLineCodes_cover (e : F ≃ Fin q) (n : ℕ) :
    letI : Encodable F := Encodable.ofEquiv (Fin q) e
    Covers (rawLineCodes e n) (Line F n) := by
  let : Encodable F := Encodable.ofEquiv (Fin q) e
  intro z
  simp only [rawLineCodes, List.mem_flatMap, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨a, ha, v, ⟨hv, hne⟩, rfl⟩
    obtain ⟨x, rfl⟩ := of_mem_points e ha
    obtain ⟨w, rfl⟩ := of_mem_points e hv
    refine ⟨⟨EndToEnd.line x w, EndToEnd.mem_lines.mpr
      ⟨x, w, (nonzero_exact e w).mp hne, rfl⟩⟩, lineCode_exact e x w⟩
  · rintro ⟨⟨l, hl⟩, rfl⟩
    obtain ⟨a, v, hv, rfl⟩ := EndToEnd.mem_lines.mp hl
    exact ⟨labels e a, labels_mem_points e a, labels e v,
      ⟨labels_mem_points e v, (nonzero_exact e v).2 hv⟩, lineCode_exact e a v⟩

def lineCodes (e : F ≃ Fin q) (n : ℕ) : List ℕ :=
  canonicalCodes (rawLineCodes e n)

omit [Fintype F] [DecidableEq F] in
theorem lineCodes_rec (e : F ≃ Fin q) : Primrec (lineCodes e) :=
  canonicalCodes_rec.comp (rawLineCodes_rec e)

theorem lineCodes_exact (e : F ≃ Fin q) (n : ℕ) :
    letI : Encodable F := Encodable.ofEquiv (Fin q) e
    lineCodes e n = finiteCodes (A := Line F n) := by
  let : Encodable F := Encodable.ofEquiv (Fin q) e
  exact canonicalCodes_exact (rawLineCodes_cover e n)

end Papers.LowTotalDegree.BCSHalting.NumericWireLines
