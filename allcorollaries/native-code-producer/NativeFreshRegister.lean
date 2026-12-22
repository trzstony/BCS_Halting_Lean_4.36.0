import Papers.LowTotalDegree.BCSHalting.VidickDilation

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 350000
namespace HaltingLCS.NativeFreshRegister

open Matrix
open scoped Kronecker
open Papers.LowTotalDegree.BCSHalting.VidickDilation

noncomputable section

variable {d T A : Type*} [Fintype d] [DecidableEq d]
  [Fintype T] [DecidableEq T] [Fintype A] [DecidableEq A]

abbrev Rest (t : T) := {j : T // j ≠ t} → A
abbrev Memory := d × (T → A)

def splitting (t : T) : (d × (T → A)) ≃ (d × A) × Rest (A := A) t :=
  ((Equiv.refl d).prodCongr (Equiv.funSplitAt t A)).trans (Equiv.prodAssoc d A _).symm

def lift (t : T) (U : Matrix (d × A) (d × A) ℂ) : Matrix (d × (T → A)) (d × (T → A)) ℂ := by
  classical
  let e := splitting (d := d) (A := A) t
  exact (U ⊗ₖ (1 : Matrix (Rest (A := A) t) (Rest (A := A) t) ℂ)).submatrix e e

def recordProj (t : T) (a : A) : Matrix (d × (T → A)) (d × (T → A)) ℂ :=
  Matrix.diagonal (fun i => if i.2 t = a then 1 else 0)

def recordEmbed (r : T → A) : Matrix (d × (T → A)) d ℂ :=
  ancillaEmbed d r

theorem lift_apply (t : T) (U : Matrix (d × A) (d × A) ℂ) (i j : d × (T → A)) :
    lift t U i j =
      U (i.1,i.2 t) (j.1,j.2 t) * (if ∀ s : {j : T // j ≠ t}, i.2 s = j.2 s then 1 else 0) := by
  classical
  change U (i.1,i.2 t) (j.1,j.2 t) *
    (1 : Matrix (Rest (A := A) t) (Rest (A := A) t) ℂ)
      (fun s => i.2 s) (fun s => j.2 s) = _
  simp [Matrix.one_apply,funext_iff]

theorem lift_unitary (t : T) {U : Matrix (d × A) (d × A) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (d × A) ℂ) :
    lift t U ∈ Matrix.unitaryGroup (d × (T → A)) ℂ := by
  classical
  let e := splitting (d := d) (A := A) t
  let I := (1 : Matrix (Rest (A := A) t) (Rest (A := A) t) ℂ)
  have hu : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change ((U ⊗ₖ I).submatrix e e)ᴴ * ((U ⊗ₖ I).submatrix e e) = _
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hu]
  simp only [I, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_kronecker_one,
    Matrix.submatrix_one_equiv]

theorem mul_recordEmbed (r : T → A) (M : Matrix (d × (T → A)) (d × (T → A)) ℂ)
    (i : d × (T → A)) (j : d) : (M * recordEmbed (d := d) r) i j = M i (j,r) := by
  classical
  simp [recordEmbed, ancillaEmbed, Matrix.mul_apply, mul_ite]

theorem mul_ancillaEmbed (a : A) (M : Matrix (d × A) (d × A) ℂ)
    (i : d × A) (j : d) : (M * ancillaEmbed d a) i j = M i (j,a) := by
  classical
  simp [ancillaEmbed, Matrix.mul_apply, mul_ite]

theorem recordEmbed_mul (r : T → A) (K : Matrix d d ℂ)
    (i : d × (T → A)) (j : d) :
    (recordEmbed (d := d) r * K) i j = if i.2 = r then K i.1 j else 0 := by
  classical
  rcases i with ⟨i,w⟩
  by_cases h : w = r
  · simp [recordEmbed, ancillaEmbed, Matrix.mul_apply, Prod.mk.injEq, h, ite_mul]
  · simp [recordEmbed, ancillaEmbed, Matrix.mul_apply, Prod.mk.injEq, h]

theorem ancillaEmbed_mul (a : A) (K : Matrix d d ℂ) (i : d × A) (j : d) :
    (ancillaEmbed d a * K) i j = if i.2 = a then K i.1 j else 0 := by
  classical
  rcases i with ⟨i,b⟩
  by_cases h : b = a
  · simp [ancillaEmbed, Matrix.mul_apply, Prod.mk.injEq, h, ite_mul]
  · simp [ancillaEmbed, Matrix.mul_apply, Prod.mk.injEq, h]

omit [Fintype T] [Fintype A] [DecidableEq A] in
theorem eq_update_iff (t : T) (r w : T → A) (a : A) :
    w = Function.update r t a ↔ w t = a ∧ ∀ s : {j : T // j ≠ t}, w s = r s := by
  constructor
  · intro h
    subst w
    exact ⟨Function.update_self _ _ _,fun s => Function.update_of_ne s.property _ _⟩
  · rintro ⟨ht,hs⟩
    funext j
    by_cases hj : j = t
    · subst j
      simpa only [Function.update_self] using ht
    · simpa only [Function.update_of_ne hj] using hs ⟨j,hj⟩

/-- Start with one fresh register, perform the padded instrument, and
postselect one refined outcome. Other retained registers are untouched. -/
theorem fresh_branch (t : T) (r : T → A) (a₀ a : A) (hfresh : r t = a₀)
    (U : Matrix (d × A) (d × A) ℂ) (K : Matrix d d ℂ)
    (h : ancillaProj d a * (U * ancillaEmbed d a₀) = ancillaEmbed d a * K) :
    recordProj (d := d) t a * (lift t U * recordEmbed (d := d) r) =
      recordEmbed (d := d) (Function.update r t a) * K := by
  classical
  ext i j
  have hh := congrArg (fun M : Matrix (d × A) d ℂ => M (i.1,i.2 t) j) h
  simp only [ancillaProj, Matrix.diagonal_mul, mul_ancillaEmbed, ancillaEmbed_mul] at hh
  rw [recordProj, Matrix.diagonal_mul, mul_recordEmbed, lift_apply, recordEmbed_mul]
  simp only [eq_update_iff, hfresh]
  by_cases ha : i.2 t = a
  · simp only [ha, ite_true, one_mul, true_and] at hh ⊢
    rw [hh]
    by_cases hs : ∀ s : {j : T // j ≠ t}, i.2 s = r s
    · rw [ite_eq_left hs, ite_eq_left hs, mul_one]
    · rw [ite_eq_right hs, ite_eq_right hs, mul_zero]
  · simp [ha]

end
end HaltingLCS.NativeFreshRegister

#print axioms HaltingLCS.NativeFreshRegister.lift_unitary
#print axioms HaltingLCS.NativeFreshRegister.fresh_branch
