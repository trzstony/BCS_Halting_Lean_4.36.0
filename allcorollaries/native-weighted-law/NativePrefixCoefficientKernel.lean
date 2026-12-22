import NativePrefixCoefficients
import NativeCoefficientProductCorrect
import LiteralCoefficientBounds

set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency true

/-! Exact interpretation of the native bounded prefix stack. The degree
proof ensures that no selected monomial is lost when multiplying a gate. -/

namespace HaltingLCS.NativePrefixCoefficients

open HaltingLCS.NativeWordArrays HaltingLCS.NativeCoefficientRows
open HaltingLCS.NativeWordBasis HaltingLCS.NativeRelatorSyntax
open HaltingLCS.NativeCoefficientProduct HaltingLCS.NativeBinarySelection
open HaltingLCS.DetectingSupport
open Papers.LowTotalDegree.BCSHalting
open Module

attribute [local irreducible] words

theorem label_exact {m : ℕ} (g : TilingGenerator m) :
    nativeLabel m (genCode g) = FourRelatorCompiler.generatorCode g := by
  cases g <;> simp [nativeLabel, genCode, FourRelatorCompiler.generatorCode]

private theorem chosen_iff {W : List Word} {r : Row} {w : Word} :
    w ∈ chosen W r ↔ ∃ i : Fin W.length, W.get i = w ∧ r.getD i.val false = true := by
  have he : W.zipIdx = List.ofFn (fun i : Fin W.length => (W.get i, i.val)) := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    rw [List.getElem_zipIdx, List.getElem_ofFn]
    simp
  simp only [chosen, he, List.mem_map, List.mem_filter, List.mem_ofFn]
  constructor
  · rintro ⟨_, ⟨⟨i, rfl⟩, h⟩, hi⟩
    exact ⟨i, hi, h⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨_, ⟨⟨i, rfl⟩, h⟩, hi⟩

private theorem chosen_in_words {W : List Word} {r : Row} {w : Word}
    (hw : w ∈ chosen W r) : w ∈ W := by
  obtain ⟨i, rfl, _⟩ := chosen_iff.mp hw
  exact List.get_mem _ _

private theorem chosen_repack {W xs : List Word} {w : Word} (h : w ∈ chosen W (repack W xs)) :
    w ∈ xs := by
  obtain ⟨i, hi, hp⟩ := chosen_iff.mp h
  have hwi : i.val < (repack W xs).length := by simpa only [repack_width] using i.isLt
  have he : (repack W xs).getD i.val false = occurrenceParity (W.get i) xs := by
    rw [List.getD_eq_getElem (repack W xs) false hwi]
    simp only [repack, List.getElem_map, List.get_eq_getElem]
  rw [he, hi] at hp
  by_contra hn
  have hz : bitValue (occurrenceParity w xs) = 0 := by
    rw [occurrenceParity_eq_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hnot : xs.get j ≠ w := fun he => hn (he ▸ (List.get_mem xs j))
    exact ite_eq_right hnot
  rw [hp, bitValue_true] at hz
  exact one_ne_zero hz

private theorem chosen_xor {W : List Word} {a b : Row} {w : Word}
    (ha : a.length = W.length) (hb : b.length = W.length)
    (h : w ∈ chosen W (a.zipWith Bool.xor b)) :
    w ∈ chosen W a ∨ w ∈ chosen W b := by
  obtain ⟨i, hi, h⟩ := chosen_iff.mp h
  have ha' : i.val < a.length := ha.symm ▸ i.isLt
  have hb' : i.val < b.length := hb.symm ▸ i.isLt
  have hc : i.val < (a.zipWith Bool.xor b).length := by
    simpa only [List.length_zipWith, ha, hb, min_self] using i.isLt
  have he : (a.zipWith Bool.xor b).getD i.val false =
      (a.getD i.val false ^^ b.getD i.val false) := by
    rw [List.getD_eq_getElem (a.zipWith Bool.xor b) false hc, List.getElem_zipWith,
      List.getD_eq_getElem a false ha', List.getD_eq_getElem b false hb']
  rw [he] at h
  cases hA : a.getD i.val false <;> cases hB : b.getD i.val false
  · have hf : (false ^^ false) = true := by simpa only [hA, hB] using h
    exact (Bool.false_ne_true hf).elim
  · exact Or.inr (chosen_iff.mpr ⟨i, hi, hB⟩)
  · exact Or.inl (chosen_iff.mpr ⟨i, hi, hA⟩)
  · exact Or.inl (chosen_iff.mpr ⟨i, hi, hA⟩)

noncomputable abbrev tileEquiv (m : ℕ) : TilingGenerator m ≃ Fin (alphabetSize m) :=
  generatorEquiv m

noncomputable def value (m : ℕ) (r : Row) : BinaryAlgebra (TilingGenerator m) :=
  interpret (tileEquiv m) 8 r

theorem value_repack (m : ℕ) (xs : List Word) (h : ∀ x ∈ xs, x ∈ monomials m) :
    value m (repack (monomials m) xs) =
      (xs.map fun w => wordElement (decodeTotal (tileEquiv m) w)).sum := by
  exact interpret_repack (tileEquiv m) 8 xs h

theorem value_one (m : ℕ) : value m (oneRow m) = 1 := by
  have h : ∀ w ∈ ([[]] : List Word), w ∈ monomials m := by
    intro w hw
    rcases List.mem_singleton.mp hw with rfl
    exact (mem_words 8 _ _).mpr ⟨by simp, by simp⟩
  rw [oneRow, value_repack _ _ h]
  simp [decodeTotal, wordElement, MonoidAlgebra.one_def]

theorem value_variable {m : ℕ} (g : TilingGenerator m) :
    value m (variableRow m (genCode g)) = wordElement [g] := by
  have hB : FourRelatorCompiler.generatorCode g < alphabetSize m := FourRelatorCompiler.generatorCode_lt g
  have h : ∀ w ∈ ([[nativeLabel m (genCode g)]] : List Word), w ∈ monomials m := by
    intro w hw
    have he := List.mem_singleton.mp hw
    rw [he, label_exact]
    refine (mem_words 8 _ _).mpr ⟨by simp, ?_⟩
    simpa using hB
  rw [variableRow, value_repack _ _ h]
  simp only [List.map_cons, List.map_nil, List.sum_singleton, label_exact, decodeTotal,
    List.filterMap_cons, List.filterMap_nil, dif_pos hB]
  have hv : (⟨FourRelatorCompiler.generatorCode g, hB⟩ : Fin (alphabetSize m)) = tileEquiv m g := rfl
  rw [hv, Equiv.symm_apply_apply]

theorem value_xor {m : ℕ} {a b : Row} (ha : a.length = width m) (hb : b.length = width m) :
    value m (a.zipWith Bool.xor b) = value m a + value m b := by
  have he := rowVec_xor (n := (words 8 (alphabetSize m)).length) ha hb
  simp only [value, interpret]
  rw [he, map_add, Submodule.coe_add]

def Supports (m k : ℕ) (r : Row) : Prop :=
  r.length = width m ∧ ∀ w ∈ chosen (monomials m) r, w.length ≤ k

theorem supports_one (m : ℕ) : Supports m 0 (oneRow m) := by
  refine ⟨by simp [oneRow, repack, width], ?_⟩
  intro w hw
  have h := chosen_repack hw
  simp only [List.mem_singleton] at h
  simp [h]

theorem supports_variable (m : ℕ) (g : GeneratorCode) :
    Supports m 1 (variableRow m g) := by
  refine ⟨by simp [variableRow, repack, width], ?_⟩
  intro w hw
  have h := List.mem_singleton.mp (chosen_repack hw)
  simp [h]

theorem supports_xor {m k l : ℕ} {a b : Row} (ha : Supports m k a) (hb : Supports m l b) :
    Supports m (max k l) (a.zipWith Bool.xor b) := by
  refine ⟨by simp [List.length_zipWith, ha.1, hb.1], ?_⟩
  intro w hw
  rcases chosen_xor ha.1 hb.1 hw with h | h
  · exact (ha.2 w h).trans (Nat.le_max_left ..)
  · exact (hb.2 w h).trans (Nat.le_max_right ..)

private theorem multiplication_support {m k l : ℕ} {a b : Row} (ha : Supports m k a)
    (hb : Supports m l b) {w : Word}
    (hw : w ∈ multiplyOccurrences (chosen (monomials m) a) (chosen (monomials m) b)) :
    w.length ≤ k + l ∧ ∀ i ∈ w, i < alphabetSize m := by
  obtain ⟨u, hu, hm⟩ := List.mem_flatMap.mp hw
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm
  rw [List.length_append]
  refine ⟨Nat.add_le_add (ha.2 u hu) (hb.2 v hv), ?_⟩
  have H₁ := (mem_words 8 _ _).mp (chosen_in_words hu)
  have H₂ := (mem_words 8 _ _).mp (chosen_in_words hv)
  intro i hi
  exact (List.mem_append.mp hi).elim (H₁.2 i) (H₂.2 i)

theorem supports_multiply {m k l : ℕ} {a b : Row} (ha : Supports m k a) (hb : Supports m l b) :
    Supports m (k + l) (multiply m a b) := by
  refine ⟨by simp [multiply, repack, width], ?_⟩
  intro w hw
  exact (multiplication_support ha hb (chosen_repack hw)).1

theorem value_multiply {m k l : ℕ} {a b : Row} (ha : Supports m k a) (hb : Supports m l b)
    (hm : k + l ≤ 8) : value m (multiply m a b) = value m a * value m b := by
  change (interpret (tileEquiv m) 8
      (repack (words 8 (alphabetSize m))
        (multiplyOccurrences (chosen (words 8 (alphabetSize m)) a)
          (chosen (words 8 (alphabetSize m)) b))) : BinaryAlgebra (TilingGenerator m)) = _
  apply interpret_repack_product
  intro w hw
  obtain ⟨hs, he⟩ := multiplication_support ha hb hw
  exact (mem_words 8 _ _).mpr ⟨hs.trans hm, he⟩

end HaltingLCS.NativePrefixCoefficients

#print axioms HaltingLCS.NativePrefixCoefficients.value_multiply
