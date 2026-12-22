import NativeNestedDenseNames

/-! The dense names implement a genuine equivalence with the dependent
auxiliary names. In particular no dormant names are introduced that
could alter the CVY field choice or the Fourier sample size. -/
set_option autoImplicit false
set_option maxHeartbeats 380000
namespace HaltingLCS.NativeNestedDenseEquiv

open NativeNestedDenseNames
open scoped BigOperators

theorem offset_prefix_eq (widths : List ℕ) (i : ℕ) (hi : i ≤ widths.length) :
    offset widths i = ∑ j : Fin i, widths.get (Fin.castLE hi j) := by
  induction i with
  | zero => simp [offset]
  | succ i ih =>
    rw [offset_succ widths i hi, Fin.sum_univ_castSucc]
    rw [ih (Nat.le_of_succ_le hi)]
    rfl

theorem width_sum_exact (widths : List ℕ) :
    (∑ j : Fin widths.length, widths.get j) = widths.sum := by
  have h := (List.sum_ofFn (f := widths.get)).symm
  simpa only [List.ofFn_get] using h

abbrev Names (outer : ℕ) (widths : List ℕ) :=
  Fin outer ⊕ (Σ i : Fin widths.length, Fin (widths.get i))

def equiv (outer : ℕ) (widths : List ℕ) : Names outer widths ≃ Fin (outer+widths.sum) :=
  ((Equiv.sumCongr (Equiv.refl _) finSigmaFinEquiv).trans finSumFinEquiv).trans
    (finCongr (congrArg (outer + ·) (width_sum_exact widths)))

theorem equiv_input (outer : ℕ) (widths : List ℕ) (i : Fin outer) :
    (equiv outer widths (.inl i)).val = i.val := rfl

theorem equiv_aux (outer : ℕ) (widths : List ℕ) (j : Fin widths.length) (b : Fin (widths.get j)) :
    (equiv outer widths (.inr ⟨j,b⟩)).val = outer + (offset widths j.val + b.val) := by
  change outer + (finSigmaFinEquiv (n := widths.get) ⟨j,b⟩).val =
    outer + (offset widths j.val + b.val)
  rw [finSigmaFinEquiv_apply, offset_prefix_eq widths j.val j.isLt.le]

def liftName (outer : ℕ) (widths slots : List ℕ) (j : Fin widths.length)
    (hslots : ∀ i ∈ slots, i < outer) :
    Fin (slots.length + widths.get j) → Fin (outer+widths.sum) :=
  equiv outer widths ∘ Sum.elim
    (fun i : Fin slots.length => Sum.inl ⟨slots.get i,hslots _ (List.get_mem ..)⟩)
    (fun b : Fin (widths.get j) => Sum.inr ⟨j,b⟩) ∘ finSumFinEquiv.symm

theorem liftName_input (outer : ℕ) (widths slots : List ℕ) (j : Fin widths.length)
    (hslots : ∀ i ∈ slots, i < outer) (i : Fin slots.length) :
    (liftName outer widths slots j hslots (finSumFinEquiv (.inl i))).val = slots.get i := by
  simp [liftName,equiv_input]

theorem liftName_numeric (outer : ℕ) (widths slots : List ℕ) (j : Fin widths.length)
    (hslots : ∀ i ∈ slots, i < outer) (i : Fin (slots.length + widths.get j)) :
    (liftName outer widths slots j hslots i).val =
      wired (((widths,outer),(j.val,slots)),i.val) := by
  obtain ⟨p,rfl⟩ := finSumFinEquiv.surjective i
  cases p with
  | inl p =>
    rw [liftName_input]
    exact (wired_input widths slots outer j.val p).symm
  | inr p =>
    unfold liftName
    simp only [Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inr,equiv_aux]
    exact (wired_proof widths slots outer j.val p.val).symm

end HaltingLCS.NativeNestedDenseEquiv

#print axioms HaltingLCS.NativeNestedDenseEquiv.liftName_numeric
