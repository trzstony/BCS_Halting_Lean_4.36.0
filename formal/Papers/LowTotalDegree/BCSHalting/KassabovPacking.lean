module

public import Papers.LowTotalDegree.BCSHalting.KassabovShifts
public import Papers.LowTotalDegree.BCSHalting.TilingRelators
public import Mathlib.RingTheory.Idempotents
import Mathlib.Tactic

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.Kassabov
set_option linter.style.whitespace false

open Finset

variable {R : Type*} [Ring R]

/-- The old generator in column i, extracted into the first corner. -/
def extracted (x y z : R) (i : ℕ) : R := corner x y * z * entry x y i 0

theorem first_extracted (x y z : R) :
    extracted x y z 0 = corner x y * z * corner x y := by
  simp [extracted, entry]

theorem extracted_mem (x y z : R) (N : ℕ)
    (hx : x ^ (N+1) = 0) (hy : y ^ (N+1) = 0) (hxy : x*y + y^N*x^N = 1)
    (i : ℕ) :
    extracted x y z i ∈ Subsemigroup.corner (corner x y) := by
  have hp : IsIdempotentElem (corner x y) := corner_idem x y N hy hxy
  apply (Subsemigroup.mem_corner_iff hp).2
  constructor
  · simp only [extracted, ← mul_assoc, hp.eq]
  · have h := entry_matrix_mul x y N hx hy hxy i 0 0 0 (Nat.zero_le N)
    have h0 : entry x y 0 0 = corner x y := by simp [entry]
    rw [h0, ite_eq_left rfl] at h
    simp only [extracted, mul_assoc, h]

/-- The polynomial interpreter with a distinguished constant in place of 1. -/
def evalWithUnit {G : Type} (p : R) (f : G → R) : RelatorExpr G → R
  | .one => p
  | .var x => f x
  | .add a b => evalWithUnit p f a + evalWithUnit p f b
  | .sub a b => evalWithUnit p f a - evalWithUnit p f b
  | .mul a b => evalWithUnit p f a * evalWithUnit p f b

theorem eval_corner_coe {G : Type} {p : R} (hp : IsIdempotentElem p)
    (f : G → hp.Corner) (g : RelatorExpr G) :
    (RelatorExpr.eval f g).val = evalWithUnit p (fun i => (f i).val) g := by
  induction g with
  | one => rfl
  | var _ => rfl
  | add a b ha hb =>
    change (RelatorExpr.eval f a).val + (RelatorExpr.eval f b).val = _
    rw [ha, hb]
    rfl
  | sub a b ha hb =>
    change (RelatorExpr.eval f a).val - (RelatorExpr.eval f b).val = _
    rw [ha, hb]
    rfl
  | mul a b ha hb =>
    change (RelatorExpr.eval f a).val * (RelatorExpr.eval f b).val = _
    rw [ha, hb]
    rfl

def packedSum {N : ℕ} (x y : R) (a : Fin (N+1) → R) : R :=
  ∑ j, entry x y j.val 0 * a j

/-- Isolate each relator by left multiplication by its matching unit.
The zero padding of a finite list is compatible with this identity. -/
theorem packed_recover (x y : R) (N : ℕ)
    (hx : x^(N+1) = 0) (hy : y^(N+1) = 0) (hxy : x*y + y^N*x^N = 1)
    (a : Fin (N+1) → R) (ha : ∀ j, corner x y * a j = a j) (i : Fin (N+1)) :
    entry x y 0 i.val * packedSum x y a = a i := by
  rw [packedSum, mul_sum, sum_eq_single i]
  · rw [← mul_assoc, entry_matrix_mul x y N hx hy hxy _ _ _ _ (by omega),
      ite_eq_left rfl]
    simpa only [entry, pow_zero, one_mul, mul_one] using ha i
  · intro j _ hij
    rw [← mul_assoc, entry_matrix_mul x y N hx hy hxy _ _ _ _ (by omega),
      ite_eq_right _, zero_mul]
    exact fun h => hij (Fin.ext h.symm)
  · simp

theorem packed_vanish_iff (x y : R) (N : ℕ)
    (hx : x^(N+1) = 0) (hy : y^(N+1) = 0) (hxy : x*y + y^N*x^N = 1)
    (a : Fin (N+1) → R) (ha : ∀ j, corner x y * a j = a j) :
    packedSum x y a = 0 ↔ ∀ j, a j = 0 := by
  constructor
  · intro h j
    rw [← packed_recover x y N hx hy hxy a ha j, h, mul_zero]
  · intro h
    simp [packedSum, h]

/-- Under the three shift relations, a packed equation is equivalent to
vanishing of every source relator under the extracted corner assignment. -/
theorem packed_relators_vanish_iff {G : Type} (x y z : R) (N : ℕ)
    (hx : x^(N+1) = 0) (hy : y^(N+1) = 0) (hxy : x*y + y^N*x^N = 1)
    (idx : G → Fin (N+1)) (r : Fin (N+1) → RelatorExpr G) :
    let hp : IsIdempotentElem (corner x y) := corner_idem x y N hy hxy
    let f : G → hp.Corner := fun g =>
      ⟨extracted x y z (idx g).val, extracted_mem x y z N hx hy hxy _⟩
    packedSum x y (fun j => evalWithUnit (corner x y)
      (fun g => extracted x y z (idx g).val) (r j)) = 0 ↔
      ∀ j, RelatorExpr.eval f (r j) = 0 := by
  dsimp only
  let hp : IsIdempotentElem (corner x y) := corner_idem x y N hy hxy
  let f : G → hp.Corner := fun g =>
    ⟨extracted x y z (idx g).val, extracted_mem x y z N hx hy hxy _⟩
  let a := fun j => evalWithUnit (corner x y)
      (fun g => extracted x y z (idx g).val) (r j)
  have hc (j) : (RelatorExpr.eval f (r j)).val = a j := eval_corner_coe hp f (r j)
  have hs (j) : corner x y * a j = a j := by
    rw [← hc j]
    exact ((Subsemigroup.mem_corner_iff hp).1 (RelatorExpr.eval f (r j)).property).1
  change packedSum x y a = 0 ↔ ∀ j, RelatorExpr.eval f (r j) = 0
  rw [packed_vanish_iff x y N hx hy hxy a hs]
  constructor
  · intro h j
    apply Subtype.ext
    exact (hc j).trans (h j)
  · intro h j
    rw [← hc j, h j]
    rfl

end Papers.LowTotalDegree.BCSHalting.Kassabov
