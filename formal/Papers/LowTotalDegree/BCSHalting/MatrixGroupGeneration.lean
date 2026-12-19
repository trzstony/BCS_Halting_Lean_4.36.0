module

public import Papers.LowTotalDegree.BCSHalting.MatrixMachineWitness
public import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic

/-! Under the actual finite letter assignment, all top and middle
elementary matrices are generated. The rectangular B and v entries use
one commutator with a unit letter and a middle elementary matrix;
a central c entry uses one B and one v elementary entry. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.MatrixGroupGeneration

open MatrixMachineWitness MatrixGroupWords FiniteMatrixSpecialization
open FourRelatorCompiler RelatorExpr
open HaltingGroupWitness (Word value value_cons value_nil)

abbrev PLetter (n : ℕ) := OffDiagonal (n + 3) × Coefficient
abbrev HLetter (n : ℕ) := (OffDiagonal 4 × Coefficient) ⊕ ((Fin (n + 3) × Fin 4) ⊕ Fin 4)
abbrev G (n : ℕ) := (Matrix (Index n) (Index n) A)ˣ

noncomputable def pValue (n : ℕ) (s : PLetter n) : G n :=
  letterValue n (FreeAlgebra.ι (ZMod 2)) (.inl s)

noncomputable def hValue (n : ℕ) (s : HLetter n) : G n :=
  letterValue n (FreeAlgebra.ι (ZMod 2)) (.inr s)

noncomputable def pGenerated (n : ℕ) : Subgroup (G n) := Subgroup.closure (Set.range (pValue n))
noncomputable def hGenerated (n : ℕ) : Subgroup (G n) := Subgroup.closure (Set.range (hValue n))

theorem expression_surjective (a : A) : ∃ p : RelatorExpr Generator, p.polynomial = a := by
  induction a using FreeAlgebra.induction with
  | grade0 x =>
    fin_cases x
    · refine ⟨0, ?_⟩
      change (RelatorExpr.polynomial (0 : RelatorExpr Generator)) =
        algebraMap (ZMod 2) A (0 : ZMod 2)
      rw [map_zero]
      exact eval_zero _
    · refine ⟨1, ?_⟩
      change (1 : A) = algebraMap (ZMod 2) A (1 : ZMod 2)
      rw [map_one]
  | grade1 g => exact ⟨.var g, rfl⟩
  | mul a b ha hb =>
    obtain ⟨p, hp⟩ := ha
    obtain ⟨q, hq⟩ := hb
    exact ⟨p * q, congrArg₂ (· * ·) hp hq⟩
  | add a b ha hb =>
    obtain ⟨p, hp⟩ := ha
    obtain ⟨q, hq⟩ := hb
    exact ⟨p + q, congrArg₂ (· + ·) hp hq⟩

theorem value_mem_closure {I Q : Type} [Group Q] (f : I → Q) (w : Word I) :
    value f w ∈ Subgroup.closure (Set.range f) := by
  induction w with
  | nil => exact (Subgroup.closure (Set.range f)).one_mem
  | cons s w ih =>
    obtain ⟨s, b⟩ := s
    have hs : f s ∈ Subgroup.closure (Set.range f) := Subgroup.subset_closure ⟨s, rfl⟩
    rw [value_cons]
    cases b
    · exact (Subgroup.closure (Set.range f)).mul_mem hs ih
    · exact (Subgroup.closure (Set.range f)).mul_mem
        ((Subgroup.closure (Set.range f)).inv_mem hs) ih

def triangle {I : Type} (a b c : I) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Fin 3 ↪ I :=
  ⟨![a, b, c], by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all⟩

def pTriangleWord (n : ℕ) (e : Fin 3 ↪ Fin (n + 3)) (p : RelatorExpr Generator)
    (i j : Fin 3) (hij : i ≠ j) : Word (PLetter n) :=
  expressionWord (fun i j h => (⟨(e i, e j), e.injective.ne h⟩, 0))
    (fun i j h g => (⟨(e i, e j), e.injective.ne h⟩, variableIndex g)) p i j hij

def hTriangleWord (n : ℕ) (e : Fin 3 ↪ Fin 4) (p : RelatorExpr Generator)
    (i j : Fin 3) (hij : i ≠ j) : Word (HLetter n) :=
  expressionWord (fun i j h => .inl (⟨(e i, e j), e.injective.ne h⟩, 0))
    (fun i j h g => .inl (⟨(e i, e j), e.injective.ne h⟩, variableIndex g)) p i j hij

theorem value_pTriangleWord (n : ℕ) (e : Fin 3 ↪ Fin (n + 3)) (p : RelatorExpr Generator)
    (i j : Fin 3) (hij : i ≠ j) :
    value (pValue n) (pTriangleWord n e p i j hij) =
      transvectionUnit (top n (e i)) (top n (e j)) ((e.trans (top n)).injective.ne hij)
        p.polynomial := by
  apply value_expressionWord (e.trans (top n))
  · intro i j h; rfl
  · intro i j h g
    change transvectionUnit _ _ ((e.trans (top n)).injective.ne h)
      (coeff (FreeAlgebra.ι (ZMod 2)) (variableIndex g)) = _
    rw [coeff_var]

theorem value_hTriangleWord (n : ℕ) (e : Fin 3 ↪ Fin 4) (p : RelatorExpr Generator)
    (i j : Fin 3) (hij : i ≠ j) :
    value (hValue n) (hTriangleWord n e p i j hij) =
      transvectionUnit (middle n (e i)) (middle n (e j)) ((e.trans (middle n)).injective.ne hij)
        p.polynomial := by
  apply value_expressionWord (e.trans (middle n))
  · intro i j h; rfl
  · intro i j h g
    change transvectionUnit _ _ ((e.trans (middle n)).injective.ne h)
      (coeff (FreeAlgebra.ι (ZMod 2)) (variableIndex g)) = _
    rw [coeff_var]

theorem top_mem (n : ℕ) {i j : Fin (n + 3)} (hij : i ≠ j) (a : A) :
    transvectionUnit (top n i) (top n j) ((top n).injective.ne hij) a ∈ pGenerated n := by
  obtain ⟨p, rfl⟩ := expression_surjective a
  obtain ⟨k, hk₁, hk₂⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by omega)
  let e := triangle i j k hij hk₁.symm hk₂.symm
  have h := value_mem_closure (pValue n) (pTriangleWord n e p 0 1 (by decide))
  rw [value_pTriangleWord] at h
  exact h

theorem middle_mem (n : ℕ) {i j : Fin 4} (hij : i ≠ j) (a : A) :
    transvectionUnit (middle n i) (middle n j) ((middle n).injective.ne hij) a ∈ hGenerated n := by
  obtain ⟨p, rfl⟩ := expression_surjective a
  obtain ⟨k, hk₁, hk₂⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by decide)
  let e := triangle i j k hij hk₁.symm hk₂.symm
  have h := value_mem_closure (hValue n) (hTriangleWord n e p 0 1 (by decide))
  rw [value_hTriangleWord] at h
  exact h

theorem h_comm_mem (n : ℕ) {u v : G n} (hu : u ∈ hGenerated n) (hv : v ∈ hGenerated n) :
    u * v * u⁻¹ * v⁻¹ ∈ hGenerated n := by
  exact (hGenerated n).mul_mem
    ((hGenerated n).mul_mem ((hGenerated n).mul_mem hu hv) ((hGenerated n).inv_mem hu))
    ((hGenerated n).inv_mem hv)

def bEntry (n : ℕ) (i : Fin (n + 3)) (j : Fin 4) (a : A) : G n :=
  transvectionUnit (top n i) (middle n j) (top_ne_middle n i j) a

def vEntry (n : ℕ) (j : Fin 4) (a : A) : G n :=
  transvectionUnit (middle n j) (last n) (middle_ne_last n j) a

def cEntry (n : ℕ) (i : Fin (n + 3)) (a : A) : G n :=
  transvectionUnit (top n i) (last n) (top_ne_last n i) a

theorem b_unit (n : ℕ) (i : Fin (n + 3)) (j : Fin 4) : bEntry n i j 1 ∈ hGenerated n :=
  Subgroup.subset_closure ⟨.inr (.inl (i, j)), rfl⟩

theorem v_unit (n : ℕ) (j : Fin 4) : vEntry n j 1 ∈ hGenerated n :=
  Subgroup.subset_closure ⟨.inr (.inr j), rfl⟩

/-- One commutator with a unit rectangular letter. -/
theorem b_comm (n : ℕ) (i : Fin (n + 3)) {j k : Fin 4} (hkj : k ≠ j) (a : A) :
    let U := bEntry n i k 1
    let V := transvectionUnit (middle n k) (middle n j) ((middle n).injective.ne hkj) a
    U * V * U⁻¹ * V⁻¹ = bEntry n i j a := by
  change _ = transvectionUnit (top n i) (middle n j) (top_ne_middle n i j) a
  simpa only [bEntry, one_mul] using
    transvection_comm (top_ne_middle n i k) ((middle n).injective.ne hkj) (top_ne_middle n i j) 1 a

/-- One commutator with a unit rectangular letter. -/
theorem v_comm (n : ℕ) {j k : Fin 4} (hjk : j ≠ k) (a : A) :
    let U := transvectionUnit (middle n j) (middle n k) ((middle n).injective.ne hjk) a
    let V := vEntry n k 1
    U * V * U⁻¹ * V⁻¹ = vEntry n j a := by
  simpa only [vEntry, mul_one] using
    transvection_comm ((middle n).injective.ne hjk) (middle_ne_last n k) (middle_ne_last n j) a 1

/-- The central column is one commutator of an arbitrary B entry and a unit v entry. -/
theorem c_comm (n : ℕ) (i : Fin (n + 3)) (j : Fin 4) (a : A) :
    let U := bEntry n i j a
    let V := vEntry n j 1
    U * V * U⁻¹ * V⁻¹ = cEntry n i a := by
  simpa only [bEntry, vEntry, cEntry, mul_one] using
    transvection_comm (top_ne_middle n i j) (middle_ne_last n j) (top_ne_last n i) a 1

theorem b_mem (n : ℕ) (i : Fin (n + 3)) (j : Fin 4) (a : A) : bEntry n i j a ∈ hGenerated n := by
  obtain ⟨k, hk, _⟩ := Fin.exists_ne_and_ne_of_two_lt j j (by decide)
  exact b_comm n i hk a ▸ h_comm_mem n (b_unit n i k) (middle_mem n hk a)

theorem v_mem (n : ℕ) (j : Fin 4) (a : A) : vEntry n j a ∈ hGenerated n := by
  obtain ⟨k, hk, _⟩ := Fin.exists_ne_and_ne_of_two_lt j j (by decide)
  exact v_comm n hk.symm a ▸ h_comm_mem n (middle_mem n hk.symm a) (v_unit n k)

theorem c_mem (n : ℕ) (i : Fin (n + 3)) (a : A) : cEntry n i a ∈ hGenerated n :=
  c_comm n i 0 a ▸ h_comm_mem n (b_mem n i 0 a) (v_unit n 0)

end Papers.LowTotalDegree.BCSHalting.MatrixGroupGeneration
