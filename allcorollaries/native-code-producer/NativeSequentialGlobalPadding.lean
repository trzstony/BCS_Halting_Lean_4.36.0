import NativeSequentialLocalPadding
import Mathlib.Data.Fintype.Pi

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace HaltingLCS.NativeSequentialLocalPadding
open Matrix
noncomputable section

variable {P : Type*} [Fintype P] [DecidableEq P] {d e : P → Type*}
  [∀ p, Fintype (d p)] [∀ p, DecidableEq (d p)]
  [∀ p, Fintype (e p)] [∀ p, DecidableEq (e p)]
  {A : Type*} [Fintype A] [DecidableEq A]

def depLift {D : P → Type*} [∀ p, DecidableEq (D p)]
    (p : P) (M : Matrix (D p) (D p) ℂ) : Matrix ((q : P) → D q) ((q : P) → D q) ℂ :=
  Matrix.of fun i j => if ∀ q, q ≠ p → i q = j q then M (i p) (j p) else 0

def allInl : ((p : P) → d p) ↪ ((p : P) → d p ⊕ e p) where
  toFun x p := Sum.inl (x p)
  inj' _ _ h := funext fun p => Sum.inl.inj (congrFun h p)

@[simp] theorem allInl_apply (j : (p : P) → d p) (q : P) :
    allInl (d := d) (e := e) j q = Sum.inl (j q) := rfl

def globalPad : Matrix ((p : P) → d p ⊕ e p) ((p : P) → d p) ℂ :=
  Matrix.of fun i j => if i = allInl j then 1 else 0

theorem mul_globalPad (M : Matrix ((p : P) → d p ⊕ e p) ((p : P) → d p ⊕ e p) ℂ)
    (i : (p : P) → d p ⊕ e p) (j : (p : P) → d p) :
    (M * globalPad (d := d) (e := e)) i j = M i (allInl j) := by
  classical
  simp [globalPad,Matrix.mul_apply,mul_ite]

theorem globalPad_mul (M : Matrix ((p : P) → d p) ((p : P) → d p) ℂ)
    (i : (p : P) → d p ⊕ e p) (j : (p : P) → d p) :
    (globalPad (d := d) (e := e) * M) i j = if h : ∃ x, allInl x = i then M h.choose j else 0 := by
  classical
  by_cases h : ∃ x, allInl x = i
  · obtain ⟨k,rfl⟩ := h
    let hk : ∃ x, allInl (d := d) (e := e) x = allInl k := ⟨k,rfl⟩
    have hc : hk.choose = k := allInl.injective hk.choose_spec
    rw [dite_eq_left hk, hc]
    simp [globalPad,Matrix.mul_apply,allInl.injective.eq_iff,ite_mul,hc]
  · simp only [dite_eq_right h,Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    have hn : i ≠ allInl k := fun he => h ⟨k,he.symm⟩
    simp [globalPad,hn]

theorem depLift_extended (a₀ : A) (p : P) (K : A → Matrix (d p) (d p) ℂ) (a : A) :
    depLift (D := fun q => d q ⊕ e q) p (extended a₀ K a) * globalPad =
      globalPad * depLift p (K a) := by
  classical
  ext i j
  rw [mul_globalPad,globalPad_mul]
  by_cases hi : ∃ x, allInl x = i
  · obtain ⟨k,rfl⟩ := hi
    let hk : ∃ x, allInl (d := d) (e := e) x = allInl k := ⟨k,rfl⟩
    have hc : hk.choose = k := allInl.injective hk.choose_spec
    rw [dite_eq_left hk, hc]
    simp [depLift,extended,hc]
  · simp only [dite_eq_right hi,depLift,Matrix.of_apply]
    by_cases hh : ∀ q, q ≠ p → i q = Sum.inl (j q)
    · cases hp : i p with
      | inl x =>
        exfalso
        refine hi ⟨Function.update j p x, funext fun q => ?_⟩
        by_cases hqp : q = p
        · subst q
          simpa only [allInl_apply,Function.update_self] using hp.symm
        · simpa only [allInl_apply,Function.update_of_ne hqp] using (hh q hqp).symm
      | inr y =>
        simp only [allInl_apply,extended,hp,Matrix.fromBlocks_apply₂₁,Matrix.zero_apply]
        exact ite_eq_left hh
    · simp only [allInl_apply,hh,ite_false]

theorem globalPad_vec (i : (p : P) → d p ⊕ e p) (v : ((p : P) → d p) → ℂ) :
    (globalPad (d := d) (e := e) *ᵥ v) i =
      if h : ∃ x, allInl x = i then v h.choose else 0 := by
  classical
  by_cases h : ∃ x, allInl x = i
  · obtain ⟨k,rfl⟩ := h
    let hk : ∃ x, allInl (d := d) (e := e) x = allInl k := ⟨k,rfl⟩
    have hc : hk.choose = k := allInl.injective hk.choose_spec
    rw [dite_eq_left hk, hc]
    simp [globalPad,Matrix.mulVec,dotProduct,allInl.injective.eq_iff,ite_mul]
  · rw [dite_eq_right h]
    apply Finset.sum_eq_zero
    intro k _
    have hn : i ≠ allInl k := fun he => h ⟨k,he.symm⟩
    simp [globalPad,hn]

theorem globalPad_normSq (v : ((p : P) → d p) → ℂ) :
    (∑ i : (p : P) → d p ⊕ e p, Complex.normSq ((globalPad *ᵥ v) i)) =
      ∑ i, Complex.normSq (v i) := by
  classical
  let s : Finset ((p : P) → d p ⊕ e p) := Finset.univ.map allInl
  have hs : s ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hs (fun i _ hi => ?_)]
  · unfold s
    rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro i _
    have hh : ∃ x, allInl (d := d) (e := e) x = allInl i := ⟨i,rfl⟩
    have hc : hh.choose = i := allInl.injective hh.choose_spec
    rw [globalPad_vec,dite_eq_left hh,hc]
  · have hh : ¬ ∃ k, allInl k = i := by
      rintro ⟨k,rfl⟩
      exact hi (Finset.mem_map.mpr ⟨k,Finset.mem_univ _,rfl⟩)
    simp [globalPad_vec,hh]

def depPath {D : P → Type*} [∀ p, Fintype (D p)] [∀ p, DecidableEq (D p)] {H : Type*}
    (K : ∀ p, H → A → Matrix (D p) (D p) ℂ) :
    List (P × H × A) → Matrix ((p : P) → D p) ((p : P) → D p) ℂ
  | [] => 1
  | (p,h,a)::l => depLift p (K p h a) * depPath K l

theorem depPath_extended {H : Type*} (a₀ : A) (K : ∀ p, H → A → Matrix (d p) (d p) ℂ)
    (l : List (P × H × A)) :
    depPath (D := fun p => d p ⊕ e p) (fun p h => extended a₀ (K p h)) l * globalPad =
      globalPad * depPath K l := by
  induction l with
  | nil => simp [depPath]
  | cons ev l ih =>
    rcases ev with ⟨p,h,a⟩
    rw [depPath,depPath,Matrix.mul_assoc,ih,← Matrix.mul_assoc,depLift_extended,
      Matrix.mul_assoc]

theorem depPath_extended_normSq {H : Type*} (a₀ : A) (K : ∀ p, H → A → Matrix (d p) (d p) ℂ)
    (l : List (P × H × A)) (v : ((p : P) → d p) → ℂ) :
    (∑ i : (p : P) → d p ⊕ e p, Complex.normSq
      ((depPath (D := fun p => d p ⊕ e p) (fun p h => extended a₀ (K p h)) l *ᵥ
        (globalPad *ᵥ v)) i)) = ∑ i, Complex.normSq ((depPath K l *ᵥ v) i) := by
  rw [Matrix.mulVec_mulVec, depPath_extended, ← Matrix.mulVec_mulVec, globalPad_normSq]

end
end HaltingLCS.NativeSequentialLocalPadding

#print axioms HaltingLCS.NativeSequentialLocalPadding.depLift_extended

#print axioms HaltingLCS.NativeSequentialLocalPadding.depPath_extended_normSq
