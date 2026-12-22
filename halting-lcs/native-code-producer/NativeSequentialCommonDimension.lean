import NativeSequentialGlobalPadding
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace HaltingLCS.NativeSequentialLocalPadding

open Matrix
open scoped BigOperators
noncomputable section

variable {P n A : Type*} [Fintype P] [DecidableEq P]
  [Fintype n] [DecidableEq n] [Fintype A] [DecidableEq A]
  {D : P → Type*} [∀ p, Fintype (D p)] [∀ p, DecidableEq (D p)]

def piReindex (f : ∀ p, n ≃ D p) : (P → n) ≃ ((p : P) → D p) where
  toFun i p := f p (i p)
  invFun i p := (f p).symm (i p)
  left_inv i := by funext p; exact (f p).symm_apply_apply (i p)
  right_inv i := by funext p; exact (f p).apply_symm_apply (i p)

theorem depLift_reindex (f : ∀ p, n ≃ D p)
    (p : P) (M : Matrix (D p) (D p) ℂ) :
    depLift (D := fun _ => n) p (M.submatrix (f p) (f p)) =
      (depLift p M).submatrix (piReindex f) (piReindex f) := by
  classical
  ext i j
  change (if ∀ q, q ≠ p → i q = j q then M (f p (i p)) (f p (j p)) else 0) =
    (if ∀ q, q ≠ p → f q (i q) = f q (j q) then M (f p (i p)) (f p (j p)) else 0)
  have h : (∀ q, q ≠ p → f q (i q) = f q (j q)) ↔ (∀ q, q ≠ p → i q = j q) :=
    ⟨fun h q hq => (f q).injective (h q hq), fun h q hq => congrArg (f q) (h q hq)⟩
  simp only [h]

theorem depPath_reindex {H : Type*} (f : ∀ p, n ≃ D p)
    (K : ∀ p, H → A → Matrix (D p) (D p) ℂ) (l : List (P × H × A)) :
    depPath (D := fun _ => n) (fun p h a => (K p h a).submatrix (f p) (f p)) l =
      (depPath K l).submatrix (piReindex f) (piReindex f) := by
  induction l with
  | nil => simp [depPath,Matrix.submatrix_one_equiv]
  | cons ev l ih =>
    rcases ev with ⟨p,h,a⟩
    rw [depPath,depPath,depLift_reindex,ih,Matrix.submatrix_mul_equiv]

theorem normalization_reindex {m : Type*} [Fintype m] [DecidableEq m]
    (f : n ≃ m) (K : A → Matrix m m ℂ)
    (hK : ∑ a, (K a)ᴴ * K a = 1) :
    ∑ a, ((K a).submatrix f f)ᴴ * (K a).submatrix f f = 1 := by
  simp only [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]
  calc
    _ = (∑ a, (K a)ᴴ * K a).submatrix f f := by ext i j; simp
    _ = _ := by rw [hK,Matrix.submatrix_one_equiv]

theorem common_dimension_at {H : Type*} (N : ℕ) (hN : ∀ p, Fintype.card (D p) ≤ N) (a₀ : A)
    (K : ∀ p, H → A → Matrix (D p) (D p) ℂ)
    (hK : ∀ p h, ∑ a, (K p h a)ᴴ * K p h a = 1)
    (v : ((p : P) → D p) → ℂ) :
    ∃ (Q : P → H → A → Matrix (Fin N) (Fin N) ℂ) (z : (P → Fin N) → ℂ),
      (∀ p h, ∑ a, (Q p h a)ᴴ * Q p h a = 1) ∧
      (∑ i, Complex.normSq (z i)) = (∑ i, Complex.normSq (v i)) ∧
      ∀ l : List (P × H × A), (∑ i, Complex.normSq ((depPath Q l *ᵥ z) i)) =
        ∑ i, Complex.normSq ((depPath K l *ᵥ v) i) := by
  classical
  let rem (p : P) := N - Fintype.card (D p)
  let f (p : P) : Fin N ≃ (D p ⊕ Fin (rem p)) :=
    (finCongr (Nat.add_sub_of_le (hN p)).symm).trans
      (finSumFinEquiv.symm.trans
        (Equiv.sumCongr (Fintype.equivFin (D p)).symm (Equiv.refl _)))
  let K' (p : P) (h : H) (a : A) : Matrix (D p ⊕ Fin (rem p)) (D p ⊕ Fin (rem p)) ℂ :=
    extended a₀ (K p h) a
  let q := globalPad (d := D) (e := fun p => Fin (rem p)) *ᵥ v
  refine ⟨fun p h a => (K' p h a).submatrix (f p) (f p),q ∘ piReindex f,?_,?_,?_⟩
  · intro p h
    have hN' : ∑ a, (K' p h a)ᴴ * K' p h a = 1 :=
      extended_normalized (e := Fin (rem p)) a₀ (K p h) (hK p h)
    exact normalization_reindex (f p) (K' p h) hN'
  · exact ((piReindex f).sum_comp (fun i => Complex.normSq (q i))).trans (globalPad_normSq v)
  · intro l
    rw [depPath_reindex, Matrix.submatrix_mulVec_equiv]
    have he : (q ∘ piReindex f) ∘ (piReindex f).symm = q := by
      funext i
      simp only [Function.comp_apply,Equiv.apply_symm_apply]
    rw [he]
    exact ((piReindex f).sum_comp (fun i => Complex.normSq ((depPath K' l *ᵥ q) i))).trans
      (depPath_extended_normSq a₀ K l v)

theorem common_dimension {H : Type*} (a₀ : A)
    (K : ∀ p, H → A → Matrix (D p) (D p) ℂ)
    (hK : ∀ p h, ∑ a, (K p h a)ᴴ * K p h a = 1)
    (v : ((p : P) → D p) → ℂ) :
    ∃ (N : ℕ) (_ : 0 < N) (Q : P → H → A → Matrix (Fin N) (Fin N) ℂ) (z : (P → Fin N) → ℂ),
      (∀ p h, ∑ a, (Q p h a)ᴴ * Q p h a = 1) ∧
      (∑ i, Complex.normSq (z i)) = (∑ i, Complex.normSq (v i)) ∧
      ∀ l : List (P × H × A), (∑ i, Complex.normSq ((depPath Q l *ᵥ z) i)) =
        ∑ i, Complex.normSq ((depPath K l *ᵥ v) i) := by
  let N := (∑ p, Fintype.card (D p)) + 1
  have hN (p : P) : Fintype.card (D p) ≤ N := by
    exact (Finset.single_le_sum (f := fun p => Fintype.card (D p))
      (fun i _ => Nat.zero_le _) (Finset.mem_univ p)).trans (Nat.le_succ _)
  exact ⟨N, Nat.succ_pos _, common_dimension_at N hN a₀ K hK v⟩

end
end HaltingLCS.NativeSequentialLocalPadding

#print axioms HaltingLCS.NativeSequentialLocalPadding.common_dimension
