import NativeAdaptiveSparseEncoding
import NativeSequentialSparseLift

set_option autoImplicit false
namespace HaltingLCS.NativeAdaptiveTranscript

open NativeSequentialUnitaryDensity
open scoped BigOperators

theorem coord_digit {d P : ℕ} (i : Fin (d^P)) (p : Fin P) :
    ((finFunctionFinEquiv.symm i) p : ℕ) = digit d i p := by
  rfl

theorem otherCoords_fin {d P a b : ℕ} (p : Fin P)
    (i j : Fin (d^P)) :
    otherCoords (d,P,a,p.val,b) (i.val,j.val) = true ↔
      ∀ q : Fin P, q ≠ p → finFunctionFinEquiv.symm i q = finFunctionFinEquiv.symm j q := by
  rw [otherCoords_spec]
  constructor
  · intro h q hq
    apply Fin.ext
    rw [coord_digit,coord_digit]
    exact h q.val q.isLt (fun he => hq (Fin.ext he))
  · intro h q hq hne
    let q' : Fin P := ⟨q,hq⟩
    have hneq : q' ≠ p := fun he => hne (congrArg Fin.val he)
    have he := congrArg Fin.val (h q' hneq)
    simpa only [coord_digit] using he

theorem select_eq_localSelect {d P a b : ℕ} (p : Fin P)
    (i j : Fin (d^P)) :
    select (d,P,a,p.val,b) (i.val,j.val) =
      (localSelect p (fun x : Fin d => decide (x.val % a = b))
          (finFunctionFinEquiv.symm i) (finFunctionFinEquiv.symm j)).map
        (fun v => ((v.1 : ℕ),(v.2 : ℕ))) := by
  have hc :
      (digit d i.val p.val % a = b ∧ otherCoords (d,P,a,p.val,b) (i.val,j.val) = true) ↔
      ((decide (((finFunctionFinEquiv.symm i) p : ℕ) % a = b) = true) ∧
       ∀ q : Fin P, q ≠ p → finFunctionFinEquiv.symm i q = finFunctionFinEquiv.symm j q) := by
    rw [otherCoords_fin,decide_eq_true_eq,coord_digit]
  unfold select localSelect
  dsimp only
  by_cases h : digit d i.val p.val % a = b ∧ otherCoords (d,P,a,p.val,b) (i.val,j.val) = true
  · rw [ite_eq_left h, ite_eq_left (hc.mp h)]
    simp [digit]
  · rw [ite_eq_right h, ite_eq_right (fun hh => h (hc.mpr hh))]
    rfl

theorem sparse_get {d P a b : ℕ} (p : Fin P)
    (i j : Fin (d^P)) :
    ((sparse (d,P,a,p.val,b)).getD i.val []).getD j.val none =
      (localSelect p (fun x : Fin d => decide (x.val % a = b))
          (finFunctionFinEquiv.symm i) (finFunctionFinEquiv.symm j)).map
        (fun v => ((v.1 : ℕ),(v.2 : ℕ))) := by
  calc
    _ = select (d,P,a,p.val,b) (i.val,j.val) := by
      simp [sparse,globalDim,List.getD_eq_getElem?_getD,i.isLt,j.isLt]
    _ = _ := select_eq_localSelect p i j

end HaltingLCS.NativeAdaptiveTranscript

#print axioms HaltingLCS.NativeAdaptiveTranscript.sparse_get
