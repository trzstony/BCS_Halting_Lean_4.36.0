import RootUniformGap
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Tactic

set_option autoImplicit false

namespace HaltingLCS.AuxiliaryGap

open Matrix Matrix.SpecialLinearGroup
open HaltingLCS.SpectralRoots
open scoped commutatorElement

noncomputable section

abbrev SL3 (F : Type) [Field F] := Matrix.SpecialLinearGroup (Fin 3) F

variable {F : Type} [Field F]

set_option maxHeartbeats 1400000 in
/-- The diagonal factor in Mathlib's elimination theorem is a literal
product of six elementary matrices in the same two coordinates. -/
theorem diag2n_decompose_three {i j : Fin 3} (hij : i ≠ j) {c : F} (hc : c ≠ 0) :
    diag2n hij c hc =
      transvection hij c * transvection hij.symm (-c⁻¹) * transvection hij c *
        transvection hij (-1) * transvection hij.symm 1 * transvection hij (-1) := by
  apply Subtype.ext
  ext a b
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals
    fin_cases a <;> fin_cases b <;>
    simp [diag2n_coe, transvection_coe, Matrix.mul_apply,
      Fin.sum_univ_three, Matrix.one_apply, mul_add, add_mul, mul_inv_cancel₀ hc,
      inv_mul_cancel₀ hc]

theorem transvections_generate :
    Subgroup.closure {g : SL3 F |
      ∃ (i j : Fin 3) (hij : i ≠ j) (a : F), g = transvection hij a} = ⊤ := by
  let P : Subgroup (SL3 F) := Subgroup.closure {g : SL3 F |
    ∃ (i j : Fin 3) (hij : i ≠ j) (a : F), g = transvection hij a}
  have ht (i j : Fin 3) (hij : i ≠ j) (a : F) : transvection hij a ∈ P :=
    Subgroup.subset_closure ⟨i, j, hij, a, rfl⟩
  apply top_unique
  intro A _
  apply diagonal_transvection_induction' (fun g => g ∈ P) A _ ht fun _ _ => P.mul_mem
  intro i j hij c hc
  rw [diag2n_decompose_three hij hc]
  repeat first | apply P.mul_mem | apply ht

theorem transvection_commute_exact {i j k l : Fin 3} (hij : i ≠ j) (hkl : k ≠ l)
    (hjk : j ≠ k) (hli : l ≠ i) (a b : F) :
    Commute (transvection hij a) (transvection hkl b) := by
  change _ * _ = _ * _
  apply Subtype.ext
  simp only [coe_mul, transvection_coe, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul,
    Matrix.mul_one, single_mul_single_of_ne _ _ _ _ hjk, single_mul_single_of_ne _ _ _ _ hli,
    add_zero]
  abel

theorem transvection_chain_exact {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (a b : F) :
    ⁅transvection hij a, transvection hjk b⁆ = transvection hik (a * b) := by
  have h : transvection hij a * transvection hjk b =
      transvection hik (a * b) * transvection hjk b * transvection hij a := by
    apply Subtype.ext
    simp only [coe_mul, transvection_coe, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul,
      Matrix.mul_one, single_mul_single_same,
      single_mul_single_of_ne _ _ _ _ hjk.symm, single_mul_single_of_ne _ _ _ _ hik.symm,
      add_zero]
    abel
  rw [commutatorElement_def, h, mul_inv_cancel_right, mul_inv_cancel_right]

/-- A genuine root system on the actual matrix group, not on a prescribed
quotient representation. -/
@[instance_reducible] def sl3RootSystem : RootSystem (Fin 3) F (SL3 F) where
  root _ _ := transvection
  root_zero _ _ := transvection_coeff_zero
  root_add _ _ := transvection_add
  root_commute _ _ _ _ := transvection_commute_exact
  root_chain _ _ _ := transvection_chain_exact
  generates := transvections_generate

variable [Algebra (ZMod 2) F]

def binarySpan (γ : F) : Submodule (ZMod 2) F :=
  Submodule.span (ZMod 2) ({1, γ} : Set F)

theorem binarySpan_one (γ : F) : (1 : F) ∈ binarySpan γ :=
  Submodule.subset_span (by simp)

theorem binarySpan_generates (γ : F) (h : Algebra.adjoin (ZMod 2) ({γ} : Set F) = ⊤) :
    Algebra.adjoin (ZMod 2) (binarySpan γ : Set F) = ⊤ := by
  apply top_unique
  rw [← h]
  apply Algebra.adjoin_mono
  intro a ha
  have he : a = γ := ha
  subst a
  exact Submodule.subset_span (by simp)

/-- A multiplicative generator of the finite field works as a generator
as an algebra, since its nonnegative powers are all nonzero elements. -/
theorem exists_algebra_generator [Finite F] :
    ∃ γ : F, Algebra.adjoin (ZMod 2) ({γ} : Set F) = ⊤ := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := Fˣ)
  refine ⟨(g : F), top_unique (fun a _ => ?_)⟩
  by_cases ha : a = 0
  · subst a
    exact zero_mem _
  obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff _ _).mp (hg (Units.mk0 a ha))
  have h : (g : F) ^ m = a := by simpa using congrArg Units.val hm
  rw [← h]
  exact pow_mem (Algebra.subset_adjoin (by simp)) _

abbrev Seed := {a : Fin 3 × Fin 3 // a.1 ≠ a.2} × (ZMod 2 × ZMod 2)

theorem seed_card : Fintype.card Seed = 24 := by decide

def seedCoeff (γ : F) (u : ZMod 2 × ZMod 2) : F := u.1 • (1 : F) + u.2 • γ

def generator (γ : F) (s : Seed) : SL3 F :=
  transvection s.1.property (seedCoeff γ s.2)

theorem every_span_generator (γ : F) {i j : Fin 3} (hij : i ≠ j) {a : F}
    (ha : a ∈ binarySpan γ) : ∃ s : Seed, generator γ s = transvection hij a := by
  obtain ⟨c, d, he⟩ := Submodule.mem_span_pair.mp ha
  refine ⟨(⟨(i,j),hij⟩,(c,d)), ?_⟩
  change transvection hij (c • (1 : F) + d • γ) = _
  rw [he]

end

end HaltingLCS.AuxiliaryGap
