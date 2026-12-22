import NativeSequentialPathScore

set_option autoImplicit false
namespace HaltingLCS.NativeSequentialUnitaryDensity

open Matrix
variable {n m : Type*}

/-- The classical transcript records whether a selected global entry
is zero or is one selected entry of a local history-indexed matrix. -/
def sparseLift (select : m → m → Option (n × n)) :
    Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ where
  toFun U i j := (select i j).elim 0 (fun ij => U ij.1 ij.2)
  map_add' U V := by
    ext i j
    change (select i j).elim 0 (fun ij => U ij.1 ij.2 + V ij.1 ij.2) =
      (select i j).elim 0 (fun ij => U ij.1 ij.2) +
      (select i j).elim 0 (fun ij => V ij.1 ij.2)
    cases select i j <;> simp
  map_smul' z U := by
    ext i j
    change (select i j).elim 0 (fun ij => z * U ij.1 ij.2) =
      z * (select i j).elim 0 (fun ij => U ij.1 ij.2)
    cases select i j <;> simp

@[simp] theorem sparseLift_apply (select : m → m → Option (n × n))
    (U : Matrix n n ℂ) (i j : m) :
    sparseLift select U i j = (select i j).elim 0 (fun ij => U ij.1 ij.2) := rfl

section Local
variable {P : Type*} [Fintype P] [DecidableEq P] [DecidableEq n]

/-- Tensor-factor operation on the p-th local system, followed by a
computational-basis output projection on that system. Other local
coordinates remain unchanged. -/
def localSelect (p : P) (out : n → Bool) (i j : P → n) : Option (n × n) :=
  if out (i p) = true ∧ (∀ q, q ≠ p → i q = j q) then
    some (i p,j p) else none

theorem localLift_apply (p : P) (out : n → Bool)
    (U : Matrix n n ℂ) (i j : P → n) :
    sparseLift (localSelect p out) U i j =
      if out (i p) = true ∧ (∀ q, q ≠ p → i q = j q) then U (i p) (j p) else 0 := by
  rw [sparseLift_apply, localSelect]
  split <;> rfl

/-- Projection after tensor-factor action is exactly the sparse linear
form used by the path interpreter. -/
theorem localLift_eq_projected (p : P) (out : n → Bool)
    (U : Matrix n n ℂ) (i j : P → n) :
    sparseLift (localSelect p out) U i j =
      (if out (i p) then U (i p) (j p) else 0) *
        (if ∀ q, q ≠ p → i q = j q then 1 else 0) := by
  rw [localLift_apply]
  by_cases h : out (i p) = true <;> by_cases h' : ∀ q, q ≠ p → i q = j q <;> simp [h,h']

end Local
end HaltingLCS.NativeSequentialUnitaryDensity

#print axioms HaltingLCS.NativeSequentialUnitaryDensity.localLift_eq_projected
