module

public import Papers.LowTotalDegree.BCSHalting.ExtendedAffineGame
public import Mathlib.Algebra.BigOperators.Fin

/-! Flatten the heterogeneous repeated row answers into exactly the sum of
their widths. The resulting affine predicate is the all-win predicate
of independent copies, after answer relabeling. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.RepeatedAffineData

open AffineGameReuse QuantumParallelRepetition
open scoped BigOperators

variable {X Y : Type} [Fintype X] [Fintype Y] {n b B : ℕ}

abbrev Columns (D : Data X Y 1) (xs : Fin n → X) :=
  Σ i : Fin n, Fin (D.width (xs i))

def width (D : Data X Y 1) (xs : Fin n → X) : ℕ :=
  ∑ i, D.width (xs i)

theorem width_eq (D : Data X Y 1) (xs : Fin n → X) :
    width D xs = ∑ i, D.width (xs i) := rfl

def column (D : Data X Y 1) (xs : Fin n → X) :
    Fin (width D xs) ≃ Columns D xs :=
  finSigmaFinEquiv.symm

def matrixColumn (D : Data X Y 1) (xs : Fin n → X) (ys : Fin n → Y)
    (i : Fin n) (j : Columns D xs) : ZMod 2 :=
  if h : j.1 = i then D.linear (xs i) (ys i) 0
    (Fin.cast (congrArg (D.width ∘ xs) h) j.2) else 0

def data (D : Data X Y 1) (n : ℕ) : Data (Fin n → X) (Fin n → Y) n where
  width := width D
  weight xs ys := ∏ i, D.weight (xs i) (ys i)
  nonnegative xs ys := Finset.prod_nonneg fun i _ => D.nonnegative (xs i) (ys i)
  normalized := by
    calc
      (∑ xs : Fin n → X, ∑ ys : Fin n → Y, ∏ i, D.weight (xs i) (ys i)) =
        ∑ xs : Fin n → X, ∏ i : Fin n, ∑ y : Y, D.weight (xs i) y := by
          exact Finset.sum_congr rfl fun xs _ => (Fintype.prod_sum
            (fun i : Fin n => fun y : Y => D.weight (xs i) y)).symm
      _ = ∏ _i : Fin n, ∑ x, ∑ y, D.weight x y :=
        (Fintype.prod_sum (fun _ : Fin n => fun x : X => ∑ y, D.weight x y)).symm
      _ = 1 := by simp only [D.normalized, Finset.prod_const_one]
  linear xs ys i j := matrixColumn D xs ys i (column D xs j)
  offset xs ys i := D.offset (xs i) (ys i) 0

theorem questionWeight_eq (D : Data X Y 1) (h : ∀ x, D.width x ≤ b)
    (hB : ∀ xs : Fin n → X, (data D n).width xs ≤ B) :
    (asGame (data D n) hB).questionWeight = ((asGame D h).repeat n).questionWeight := by
  funext xs ys
  simp [asGame, Game.repeat, data]

def unflatten (D : Data X Y 1) (xs : Fin n → X) :
    (Fin (width D xs) → ZMod 2) ≃ (∀ i, Fin (D.width (xs i)) → ZMod 2) where
  toFun a i j := a ((column D xs).symm ⟨i, j⟩)
  invFun a j := a (column D xs j).1 (column D xs j).2
  left_inv a := by funext j; simp
  right_inv a := by
    funext i j
    exact congrArg (fun p : Columns D xs => a p.1 p.2) ((column D xs).apply_symm_apply ⟨i, j⟩)

theorem signed_eq (D : Data X Y 1) (xs : Fin n → X) (ys : Fin n → Y)
    (a : Fin (width D xs) → ZMod 2) (i : Fin n) :
    (data D n).signedAnswer xs ys a i =
      D.signedAnswer (xs i) (ys i) (unflatten D xs a i) 0 := by
  unfold Data.signedAnswer
  congr 1
  let f (j : Columns D xs) := matrixColumn D xs ys i j * a ((column D xs).symm j)
  change (∑ j, matrixColumn D xs ys i (column D xs j) * a j) = _
  have hs := Fintype.sum_equiv (column D xs)
    (fun j => matrixColumn D xs ys i (column D xs j) * a j) f (fun j => by simp [f])
  rw [hs, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · simp [f, matrixColumn, unflatten]
  · intro j _ hj
    simp [f, matrixColumn, hj]
  · simp

/-- Equal unrestricted values, including arbitrarily padded alphabets on
both sides. Moving between them just decodes and re-pads each coordinate. -/
theorem entangledValue_eq (D : Data X Y 1) (h : ∀ x, D.width x ≤ b)
    (hB : ∀ xs : Fin n → X, (data D n).width xs ≤ B) :
    entangledValue (asGame (data D n) hB) = entangledValue ((asGame D h).repeat n) := by
  apply le_antisymm
  · refine OutcomeLegalize.value_le
      (fun xs a i => padBits (unflatten D xs (restrictBits (hB xs) a) i))
      (fun _ z i _ => z i) (questionWeight_eq D h hB).symm ?_
    intro xs ys a z _ hs
    apply (Game.repeat_predicate_eq_true _ _ _ _ _ _).mpr
    intro i
    apply (asGame_predicate_pad D h _ _ _ _).mpr
    intro t
    have ht : t = 0 := Subsingleton.elim _ _
    subst t
    rw [← signed_eq]
    exact (asGame_predicate (data D n) hB xs ys a z).mp hs i
  · refine OutcomeLegalize.value_le
      (fun xs a => padBits ((unflatten D xs).symm (fun i => restrictBits (h (xs i)) (a i))))
      (fun _ z i => z i 0) (questionWeight_eq D h hB) ?_
    intro xs ys a z _ hs
    apply (asGame_predicate_pad (data D n) hB _ _ _ _).mpr
    intro i
    rw [signed_eq, Equiv.apply_symm_apply]
    exact (asGame_predicate D h _ _ _ _).mp
      ((Game.repeat_predicate_eq_true _ _ _ _ _ _).mp hs i) 0

end Papers.LowTotalDegree.BCSHalting.RepeatedAffineData
