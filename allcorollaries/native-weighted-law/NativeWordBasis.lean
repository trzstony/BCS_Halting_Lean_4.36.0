import NativeWordArrays
import BinaryFiniteSupport
import Papers.LowTotalDegree.BCSHalting.FourRelatorCompiler

set_option linter.unusedSimpArgs false

/-! The emitted monomial array is an ordered basis of exactly the
degree-bounded coefficient space before imposing any relations. -/

namespace HaltingLCS.NativeWordBasis

open HaltingLCS.NativeWordArrays HaltingLCS.DetectingSupport
open Papers.LowTotalDegree.BCSHalting
open Module

variable {A : Type} {n : ℕ}

def decode (e : A ≃ Fin n) (w : Word) (h : ∀ a ∈ w, a < n) : List A :=
  w.attach.map (fun a => e.symm ⟨a.val, h a.val a.property⟩)

theorem decode_map (e : A ≃ Fin n) (w : Word) (h : ∀ a ∈ w, a < n) :
    (decode e w h).map (fun a => (e a).val) = w := by
  simp only [decode, List.map_map, Function.comp_def, Equiv.apply_symm_apply]
  exact List.attach_map_subtype_val w

theorem decode_length (e : A ≃ Fin n) (w : Word) (h : ∀ a ∈ w, a < n) :
    (decode e w h).length = w.length := by
  simp [decode]

theorem decode_encode (e : A ≃ Fin n) (w : List A)
    (h : ∀ a ∈ w.map (fun a => (e a).val), a < n) :
    decode e (w.map (fun a => (e a).val)) h = w := by
  have hinj : Function.Injective (fun a => (e a).val) :=
    Fin.val_injective.comp e.injective
  apply hinj.list_map
  exact decode_map _ _ _

abbrev Index (d n : ℕ) := Fin (words d n).length

def nativeWord (e : A ≃ Fin n) (d : ℕ) (i : Index d n) : List A :=
  decode e ((words d n).get i) ((mem_words d n _).mp (List.get_mem ..)).2

theorem nativeWord_length (e : A ≃ Fin n) (d : ℕ) (i : Index d n) :
    (nativeWord e d i).length ≤ d := by
  exact (decode_length e _ _).trans_le ((mem_words d n _).mp (List.get_mem ..)).1

theorem nativeWord_inj (e : A ≃ Fin n) (d : ℕ) :
    Function.Injective (nativeWord e d) := by
  intro i j hij
  have hp := congrArg (List.map (fun a => (e a).val)) hij
  simp only [nativeWord, decode_map] at hp
  exact (words_nodup d n).get_inj_iff.mp hp

theorem nativeWord_surj (e : A ≃ Fin n) (d : ℕ) (w : List A) (hw : w.length ≤ d) :
    ∃ i, nativeWord e d i = w := by
  have hm : w.map (fun a => (e a).val) ∈ words d n := by
    refine (mem_words ..).mpr ⟨by simpa using hw, ?_⟩
    intro x hx
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    exact (e a).isLt
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hm
  refine ⟨i, ?_⟩
  apply (Fin.val_injective.comp e.injective).list_map
  change (nativeWord e d i).map (fun a => (e a).val) = w.map (fun a => (e a).val)
  rw [nativeWord, decode_map]
  exact hi

noncomputable def coefficientAt (e : A ≃ Fin n) (d : ℕ) (i : Index d n) :
    coefficients A d :=
  coefficientWord d (nativeWord e d i) (nativeWord_length e d i)

theorem coefficientAt_independent (e : A ≃ Fin n) (d : ℕ) :
    LinearIndependent (ZMod 2) (coefficientAt e d) := by
  classical
  let idx (i : Index d n) : FreeMonoid A := FreeMonoid.ofList (nativeWord e d i)
  have hi : Function.Injective idx :=
    fun _ _ h => nativeWord_inj e d (congrArg FreeMonoid.toList h)
  have hind := (MonoidAlgebra.basis (FreeMonoid A) (ZMod 2)).linearIndependent.comp idx hi
  apply LinearIndependent.of_comp (f := (coefficients A d).subtype)
  simpa only [Function.comp_def, MonoidAlgebra.basis_apply, idx, coefficientAt, coefficientWord,
    Submodule.subtype_apply, wordElement] using hind

theorem coefficientAt_spans (e : A ≃ Fin n) (d : ℕ) :
    ⊤ ≤ Submodule.span (ZMod 2) (Set.range (coefficientAt e d)) := by
  have hs (v : coefficients A d) : v ∈ Submodule.span (ZMod 2) (Set.range (coefficientAt e d)) := by
    obtain ⟨v, hv⟩ := v
    induction hv using Submodule.span_induction with
    | mem v hv =>
      rcases hv with ⟨w, hw, rfl⟩
      obtain ⟨i, he⟩ := nativeWord_surj e d w hw
      apply Submodule.subset_span
      exact ⟨i, Subtype.ext (congrArg wordElement he)⟩
    | zero => exact Submodule.zero_mem _
    | add u v hu hv ihu ihv => exact Submodule.add_mem _ ihu ihv
    | smul a u hu ihu => exact Submodule.smul_mem _ a ihu
  exact fun v _ => hs v

noncomputable def basis (e : A ≃ Fin n) (d : ℕ) :
    Basis (Index d n) (ZMod 2) (coefficients A d) :=
  Basis.mk (coefficientAt_independent e d) (coefficientAt_spans e d)

theorem basis_apply (e : A ≃ Fin n) (d : ℕ) (i : Index d n) :
    ((basis e d i : coefficients A d) : BinaryAlgebra A) = wordElement (nativeWord e d i) := by
  rw [basis, Basis.mk_apply]
  rfl

open FourRelatorCompiler in
theorem generatorCode_surjective (m : ℕ) :
    Function.Surjective (fun g : TilingGenerator m => (⟨generatorCode g, generatorCode_lt g⟩ : Fin (10+2*m))) := by
  rintro ⟨j, hj⟩
  by_cases h₁ : j < 10
  · interval_cases j <;>
      first
      | exact ⟨.e, rfl⟩
      | exact ⟨.v, rfl⟩
      | exact ⟨.s 0 false, rfl⟩
      | exact ⟨.s 0 true, rfl⟩
      | exact ⟨.s 1 false, rfl⟩
      | exact ⟨.s 1 true, rfl⟩
      | exact ⟨.t 0 false, rfl⟩
      | exact ⟨.t 0 true, rfl⟩
      | exact ⟨.t 1 false, rfl⟩
      | exact ⟨.t 1 true, rfl⟩
  · by_cases h₂ : j < 10 + m
    · refine ⟨.u ⟨j - 10, by omega⟩, Fin.ext ?_⟩
      simp only [generatorCode]
      omega
    · refine ⟨.q ⟨j - (10 + m), by omega⟩, Fin.ext ?_⟩
      simp only [generatorCode]
      omega

noncomputable def generatorEquiv (m : ℕ) : TilingGenerator m ≃ Fin (10+2*m) :=
  Equiv.ofBijective
    (fun g => ⟨FourRelatorCompiler.generatorCode g, FourRelatorCompiler.generatorCode_lt g⟩)
    ⟨fun _ _ h => FourRelatorCompiler.generatorCode_injective m (congrArg Fin.val h),
      generatorCode_surjective m⟩

end HaltingLCS.NativeWordBasis

#print axioms HaltingLCS.NativeWordBasis.basis_apply
#print axioms HaltingLCS.NativeWordBasis.generatorCode_surjective
