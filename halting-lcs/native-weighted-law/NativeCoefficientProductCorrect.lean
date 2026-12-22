import NativeCoefficientProduct
import NativeBinarySelectionCorrect
import NativeWordBasis

set_option maxHeartbeats 450000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option linter.unusedSimpArgs false

/-! The emitted degree-sixteen coefficients are the exact product in
the free binary monoid algebra. An occurrence contributes once, including
when several pairs concatenate to the same monomial. -/

namespace HaltingLCS.NativeCoefficientProduct

open HaltingLCS.NativeWordArrays HaltingLCS.NativeWordBasis
open HaltingLCS.NativeBinarySelection HaltingLCS.NativeCoefficientRows
open HaltingLCS.DetectingSupport
open Module
open scoped BigOperators

attribute [local irreducible] words

private theorem list_sum_map_eq {A B : Type*} [AddCommMonoid B]
    (xs : List A) (f : A → B) : (xs.map f).sum = ∑ i : Fin xs.length, f (xs.get i) := by
  have h : List.ofFn (fun i : Fin xs.length => f (xs.get i)) = xs.map f := by
    calc
      _ = (List.ofFn xs.get).map f := (List.map_ofFn (f := xs.get) (g := f)).symm
      _ = _ := by rw [List.ofFn_get]
  rw [← h, List.sum_ofFn]

private theorem parity_fold (w : Word) (xs : List Word) (b : Bool) :
    bitValue (xs.foldl (fun a v => a ^^ (v == w)) b) =
      bitValue b + (xs.map (fun v => bitValue (v == w))).sum := by
  induction xs generalizing b with
  | nil => simp
  | cons v vs ih =>
    rw [List.foldl_cons, ih, bitValue_xor, List.map_cons, List.sum_cons, add_assoc]

theorem occurrenceParity_eq_sum (w : Word) (xs : List Word) :
    bitValue (occurrenceParity w xs) =
      ∑ i : Fin xs.length, (if xs.get i = w then (1 : F₂) else 0) := by
  rw [occurrenceParity, parity_fold, bitValue_false, zero_add, list_sum_map_eq]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : xs.get i = w
  · have hb : (xs.get i == w) = true := beq_iff_eq.mpr h
    rw [hb, bitValue_true, ite_eq_left h]
  · have hb : (xs.get i == w) = false :=
      Bool.eq_false_of_not_eq_true (fun he => h (beq_iff_eq.mp he))
    rw [hb, bitValue_false, ite_eq_right h]

theorem repack_width (ws xs : List Word) : (repack ws xs).length = ws.length := by
  simp [repack]

private theorem repack_coordinate (ws xs : List Word) (i : Fin ws.length) :
    rowVec ws.length (repack ws xs) i = bitValue (occurrenceParity (ws.get i) xs) := by
  rw [rowVec_getElem (repack_width ws xs)]
  simp only [repack, List.getElem_map, List.get_eq_getElem]

/-- Repacking is an exact list sum, with equal occurrences accumulated in F₂. -/
theorem repack_sum {B : Type*} [AddCommMonoid B] [Module F₂ B]
    (ws xs : List Word) (hw : ws.Nodup) (hs : ∀ x ∈ xs, x ∈ ws) (f : Word → B) :
    (∑ i : Fin ws.length, rowVec ws.length (repack ws xs) i • f (ws.get i)) =
      (xs.map f).sum := by
  simp only [repack_coordinate, occurrenceParity_eq_sum, Finset.sum_smul]
  rw [Finset.sum_comm, list_sum_map_eq]
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp (hs (xs.get j) (List.get_mem ..))
  rw [Finset.sum_eq_single i]
  · rw [hi, if_pos rfl, one_smul]
  · intro k _ hk
    have hne : xs.get j ≠ ws.get k := by
      intro he
      exact hk (hw.get_inj_iff.mp (he.symm.trans hi.symm))
    rw [if_neg hne, zero_smul]
  · simp

private theorem sum_filter_map {I B : Type*} [AddCommMonoid B]
    (xs : List I) (keep : I → Bool) (f : I → B) :
    ((xs.filter keep).map f).sum =
    (xs.map (fun x => if keep x then f x else 0)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : keep x <;> simp [h, ih]

private theorem zipIdx_ofFn {A : Type*} (ws : List A) :
    ws.zipIdx = List.ofFn (fun i : Fin ws.length => (ws.get i, i.val)) := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  rw [List.getElem_zipIdx, List.getElem_ofFn]
  simp

theorem chosen_sum {A : Type} {B : Type*} [AddCommMonoid B] [Module F₂ B]
    (ws : List A) (r : Row) (f : A → B) :
    ((chosen ws r).map f).sum = ∑ i : Fin ws.length, rowVec ws.length r i • f (ws.get i) := by
  unfold chosen
  simp only [List.map_map, Function.comp_def]
  rw [sum_filter_map, zipIdx_ofFn, List.map_ofFn, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  change (if r.getD i.val false then f (ws.get i) else 0) =
    bitValue (r.getD i.val false) • f (ws.get i)
  cases h : r.getD i.val false <;> simp [h]

/-- Total decoding drops out-of-range letters. Every word emitted by the
bounded arrays satisfies the bound, so no letter is dropped there. -/
def decodeTotal {A : Type} {n : ℕ} (e : A ≃ Fin n) (w : Word) : List A :=
  w.filterMap (fun i => if hi : i < n then some (e.symm ⟨i, hi⟩) else none)

theorem decodeTotal_append {A : Type} {n : ℕ} (e : A ≃ Fin n) (a b : Word) :
    decodeTotal e (a ++ b) = decodeTotal e a ++ decodeTotal e b := by
  simp [decodeTotal]

theorem decodeTotal_map {A : Type} {n : ℕ} (e : A ≃ Fin n) (w : Word)
    (h : ∀ i ∈ w, i < n) : (decodeTotal e w).map (fun a => (e a).val) = w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have hx := h x (by simp)
    have hw := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    simp only [decodeTotal, List.filterMap_cons, dif_pos hx, List.map_cons,
      Equiv.apply_symm_apply, Fin.val_mk]
    exact congrArg (List.cons x) hw

theorem decodeTotal_nativeWord {A : Type} {n : ℕ} (e : A ≃ Fin n) (d : ℕ) (i : Index d n) :
    decodeTotal e ((words d n).get i) = nativeWord e d i := by
  apply (Fin.val_injective.comp e.injective).list_map
  change (decodeTotal e ((words d n).get i)).map (fun a => (e a).val) =
    (nativeWord e d i).map (fun a => (e a).val)
  have hi : (words d n).get i ∈ words d n := List.get_mem _ i
  calc
    _ = (words d n).get i := decodeTotal_map e _ ((mem_words d n _).mp hi).2
    _ = _ := by rw [nativeWord, decode_map]

noncomputable def interpret {A : Type} {n : ℕ} (e : A ≃ Fin n) (d : ℕ) (r : Row) :
    coefficients A d :=
  (NativeWordBasis.basis e d).equivFun.symm (rowVec (words d n).length r)

theorem interpret_sum {A : Type} {n : ℕ} (e : A ≃ Fin n) (d : ℕ) (r : Row) :
    (interpret e d r : BinaryAlgebra A) =
      ∑ i : Index d n,
        rowVec (words d n).length r i • wordElement (decodeTotal e ((words d n).get i)) := by
  change (coefficients A d).subtype
    ((NativeWordBasis.basis e d).equivFun.symm (rowVec (words d n).length r)) = _
  rw [Basis.equivFun_symm_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, Submodule.subtype_apply, NativeWordBasis.basis_apply, decodeTotal_nativeWord]

theorem interpret_chosen {A : Type} {n : ℕ} (e : A ≃ Fin n) (d : ℕ) (r : Row) :
    (interpret e d r : BinaryAlgebra A) =
      ((chosen (words d n) r).map (fun w => wordElement (decodeTotal e w))).sum := by
  rw [interpret_sum e d r, chosen_sum (words d n) r]

theorem interpret_repack {A : Type} {n : ℕ} (e : A ≃ Fin n) (d : ℕ) (xs : List Word)
    (hx : ∀ w ∈ xs, w ∈ words d n) :
    (interpret e d (repack (words d n) xs) : BinaryAlgebra A) =
      (xs.map (fun w => wordElement (decodeTotal e w))).sum := by
  rw [interpret_sum e d (repack (words d n) xs)]
  exact repack_sum (B := BinaryAlgebra A) (words d n) xs (words_nodup d n) hx
    (fun w : Word => wordElement (decodeTotal e w))

theorem chosen_wordElement_mem {n d : ℕ} {r : Row} {w : Word}
    (h : w ∈ chosen (words d n) r) : w ∈ words d n := by
  rw [chosen, zipIdx_ofFn] at h
  obtain ⟨p, hp, he⟩ := List.mem_map.mp h
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_filter.mp hp).1
  rw [← he]
  exact List.get_mem _ _

private theorem multiply_occurrences_mem {n : ℕ} {a b : Row} {w : Word}
    (h : w ∈ multiplyOccurrences (chosen (words 8 n) a) (chosen (words 8 n) b)) :
    w ∈ words 16 n := by
  obtain ⟨u, hu, hm⟩ := List.mem_flatMap.mp h
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm
  have hU := (mem_words 8 n u).mp (chosen_wordElement_mem hu)
  have hV := (mem_words 8 n v).mp (chosen_wordElement_mem hv)
  apply (mem_words 16 n (u ++ v)).mpr
  refine ⟨by rw [List.length_append]; omega, ?_⟩
  intro g hg
  exact (List.mem_append.mp hg).elim (hU.2 g) (hV.2 g)

theorem occurrence_product_sum {A : Type} {n : ℕ} (e : A ≃ Fin n) (a b : List Word) :
    ((multiplyOccurrences a b).map (fun w => wordElement (decodeTotal e w))).sum =
      (a.map (fun w => wordElement (decodeTotal e w))).sum *
      (b.map (fun w => wordElement (decodeTotal e w))).sum := by
  let f : Word → BinaryAlgebra A := fun w => wordElement (decodeTotal e w)
  have hmul (u v : Word) : f (u ++ v) = f u * f v := by
    simp [f, decodeTotal_append, wordElement_mul]
  change ((multiplyOccurrences a b).map f).sum = (a.map f).sum * (b.map f).sum
  have hrow (u : Word) : ((b.map (u ++ ·)).map f).sum = f u * (b.map f).sum := by
    induction b with
    | nil => simp
    | cons v b ih =>
      simp only [List.map_cons, List.sum_cons, hmul u v, ih, mul_add]
  induction a with
  | nil => simp [multiplyOccurrences]
  | cons u a ih =>
    change (((b.map (u ++ ·)) ++ multiplyOccurrences a b).map f).sum =
      ((u :: a).map f).sum * (b.map f).sum
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, hrow u, ih, add_mul]

theorem interpret_repack_product {A : Type} {n : ℕ} (e : A ≃ Fin n)
    (d₁ d₂ d₃ : ℕ) (a b : Row)
    (hw : ∀ w ∈ multiplyOccurrences (chosen (words d₁ n) a) (chosen (words d₂ n) b),
      w ∈ words d₃ n) :
    (interpret e d₃ (repack (words d₃ n)
      (multiplyOccurrences (chosen (words d₁ n) a) (chosen (words d₂ n) b))) : BinaryAlgebra A) =
      (interpret e d₁ a : BinaryAlgebra A) * (interpret e d₂ b : BinaryAlgebra A) := by
  rw [interpret_repack e d₃ _ hw,
    occurrence_product_sum e (chosen (words d₁ n) a) (chosen (words d₂ n) b),
    interpret_chosen e d₁ a, interpret_chosen e d₂ b]

theorem productVector_exact {A : Type} {n : ℕ} (e : A ≃ Fin n) (a b : Row) :
    (interpret e 16 (productVector (n, a, b)) : BinaryAlgebra A) =
      (interpret e 8 a : BinaryAlgebra A) * (interpret e 8 b : BinaryAlgebra A) := by
  unfold productVector
  exact interpret_repack_product e 8 8 16 a b (fun _ hx => multiply_occurrences_mem hx)

theorem productVector_exact_coefficientProduct {A : Type} {n : ℕ}
    (e : A ≃ Fin n) (a b : Row) :
    interpret e 16 (productVector (n, a, b)) =
      coefficientProduct 8 8 (interpret e 8 a) (interpret e 8 b) := by
  apply Subtype.ext
  exact productVector_exact e a b

end HaltingLCS.NativeCoefficientProduct

#print axioms HaltingLCS.NativeCoefficientProduct.repack_sum
#print axioms HaltingLCS.NativeCoefficientProduct.productVector_exact
#print axioms HaltingLCS.NativeCoefficientProduct.productVector_exact_coefficientProduct
