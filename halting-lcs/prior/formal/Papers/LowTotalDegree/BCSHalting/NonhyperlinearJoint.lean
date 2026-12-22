module

public import Papers.LowTotalDegree.BCSHalting.NonhyperlinearMeasurements
import Mathlib.Tactic

/-! Exact joint PVM of the three commuting signed row observables.
Both rejection mechanisms annihilate the shared vector. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.NonhyperlinearJoint

open NonhyperlinearRegular NonhyperlinearMeasurements
open ThreeVariableVerifierCore SampledComparisonGame
open scoped BigOperators

variable {G : Type}

def joint (X : Fin 3 → Op G) (a : Answer) : Op G :=
  split (X 0) a.1 * (split (X 1) a.2.1 * split (X 2) a.2.2)

theorem joint_projection (X : Fin 3 → Op G) (hStar : ∀ i, star (X i) = X i)
    (hSq : ∀ i, X i * X i = 1) (hCom : ∀ i j, Commute (X i) (X j))
    (a : Answer) : Projection (joint X a) := by
  apply projection_product (split_projection _ (hStar 0) (hSq 0) _)
  · exact projection_product (split_projection _ (hStar 1) (hSq 1) _)
      (split_projection _ (hStar 2) (hSq 2) _) (split_commute (hCom 1 2) _ _)
  · exact (split_commute (hCom 0 1) _ _).mul_right (split_commute (hCom 0 2) _ _)

theorem joint_complete (X : Fin 3 → Op G) : ∑ a : Answer, joint X a = 1 := by
  unfold joint
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, split_complete, mul_one]
  rw [split_complete]
  simp only [mul_one, split_complete]

def jointPVM (X : Fin 3 → Op G) (hStar : ∀ i, star (X i) = X i)
    (hSq : ∀ i, X i * X i = 1) (hCom : ∀ i j, Commute (X i) (X j)) : PVM Answer G :=
  ⟨joint X, joint_projection X hStar hSq hCom, joint_complete X⟩

theorem joint_commute {X : Fin 3 → Op G} {Y : Op G} (h : ∀ i, Commute (X i) Y)
    (a : Answer) : Commute (joint X a) Y :=
  (split_commute_left (h 0) _).mul_left
    ((split_commute_left (h 1) _).mul_left (split_commute_left (h 2) _))

theorem joint_commute_split {X : Fin 3 → Op G} {Y : Op G}
    (h : ∀ i, Commute (X i) Y) (a : Answer) (b : Bool) :
    Commute (joint X a) (split Y b) :=
  (split_commute_left (joint_commute h a).symm b).symm

theorem slot_eigen (X : Fin 3 → Op G) (hSq : ∀ i, X i * X i = 1)
    (hCom : ∀ i j, Commute (X i) (X j)) (a : Answer) (i : Fin 3) :
    X i * joint X a = bitSign (responseAtSlot a i) • joint X a := by
  have h₁ : Commute (X 1) (split (X 0) a.1) := (split_commute_left (hCom 0 1) a.1).symm
  have h₂ : Commute (X 2) (split (X 0) a.1) := (split_commute_left (hCom 0 2) a.1).symm
  have h₃ : Commute (X 2) (split (X 1) a.2.1) := (split_commute_left (hCom 1 2) a.2.1).symm
  fin_cases i
  · change X 0 * joint X a = bitSign a.1 • joint X a
    rw [joint, ← mul_assoc, split_eigen _ (hSq 0), smul_op_mul]
  · change X 1 * joint X a = bitSign a.2.1 • joint X a
    rw [joint, ← mul_assoc, h₁.eq, mul_assoc,
      ← mul_assoc (X 1), split_eigen _ (hSq 1), smul_op_mul, op_mul_smul]
  · change X 2 * joint X a = bitSign a.2.2 • joint X a
    rw [joint, ← mul_assoc, h₂.eq, mul_assoc,
      ← mul_assoc (X 2), h₃.eq, mul_assoc (split (X 1) a.2.1),
      split_eigen _ (hSq 2), op_mul_smul, op_mul_smul]

theorem joint_slot_mismatch (X : Fin 3 → Op G) (hSq : ∀ i, X i * X i = 1)
    (hCom : ∀ i j, Commute (X i) (X j)) (a : Answer) (i : Fin 3) (b : Bool)
    (hb : responseAtSlot a i ≠ b) : joint X a * split (X i) b = 0 := by
  have h := slot_eigen X hSq hCom a i
  have hc := joint_commute (fun j => hCom j i) a
  rw [← hc.eq] at h
  cases ht : responseAtSlot a i <;> cases b
  · exact (hb ht).elim
  · have he : joint X a * X i = joint X a := by simpa [ht, bitSign] using h
    change joint X a * ((1 / 2 : ℂ) • (1 - X i)) = 0
    rw [op_mul_smul, mul_sub, mul_one, he, sub_self, smul_zero]
  · have he : joint X a * X i = -joint X a := by
      rw [ht] at h
      change joint X a * X i = (-1 : ℂ) • joint X a at h
      exact h.trans (neg_one_smul ℂ (joint X a))
    change joint X a * ((1 / 2 : ℂ) • (1 + X i)) = 0
    rw [op_mul_smul, mul_add, mul_one, he, add_neg_cancel, smul_zero]
  · exact (hb ht).elim

private theorem sign_parity (a : Answer) :
    bitSign (responseAtSlot a 0) *
      (bitSign (responseAtSlot a 1) * bitSign (responseAtSlot a 2)) = bitSign (parity3 a) := by
  rcases a with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> norm_num [responseAtSlot, parity3, bitSign]

theorem joint_parity_eigen (X : Fin 3 → Op G) (hSq : ∀ i, X i * X i = 1)
    (hCom : ∀ i j, Commute (X i) (X j)) (a : Answer) :
    (X 0 * (X 1 * X 2)) * joint X a = bitSign (parity3 a) • joint X a := by
  rw [mul_assoc, mul_assoc (X 1), slot_eigen X hSq hCom a 2, op_mul_smul,
    slot_eigen X hSq hCom a 1, op_mul_smul, op_mul_smul, slot_eigen X hSq hCom a 0]
  rw [smul_smul, smul_smul, ← sign_parity a]
  congr 1
  ring

theorem illegal_row_zero (X : Fin 3 → Op G) (hSq : ∀ i, X i * X i = 1)
    (hCom : ∀ i j, Commute (X i) (X j)) (a : Answer) (b : Bool) (ξ : Hilbert G)
    (hξ : (X 0 * (X 1 * X 2)) ξ = bitSign b • ξ) (hb : parity3 a ≠ b) :
    joint X a ξ = 0 := by
  have hCom' := (joint_commute (fun i => hCom i 0) a).mul_right
    ((joint_commute (fun i => hCom i 1) a).mul_right (joint_commute (fun i => hCom i 2) a))
  have hEig := congrArg (fun P : Op G => P ξ) (joint_parity_eigen X hSq hCom a)
  change (X 0 * (X 1 * X 2)) (joint X a ξ) =
    bitSign (parity3 a) • joint X a ξ at hEig
  have hC := congrArg (fun P : Op G => P ξ) hCom'.eq
  change joint X a ((X 0 * (X 1 * X 2)) ξ) = (X 0 * (X 1 * X 2)) (joint X a ξ) at hC
  rw [hξ, map_smul, hEig] at hC
  have hn : bitSign b - bitSign (parity3 a) ≠ 0 := by
    cases ht : parity3 a <;> cases b <;> simp_all [bitSign]; norm_num
  exact (smul_eq_zero.mp (show (bitSign b - bitSign (parity3 a)) • joint X a ξ = 0 by
    rwa [sub_smul, sub_eq_zero])).resolve_left hn

theorem split_vectors_agree (X Y : Op G) (ξ : Hilbert G) (h : X ξ = Y ξ) (b : Bool) :
    split X b ξ = split Y b ξ := by
  cases b
  · change (1 / 2 : ℂ) • (ξ + X ξ) = (1 / 2 : ℂ) • (ξ + Y ξ)
    rw [h]
  · change (1 / 2 : ℂ) • (ξ - X ξ) = (1 / 2 : ℂ) • (ξ - Y ξ)
    rw [h]

end Papers.LowTotalDegree.BCSHalting.NonhyperlinearJoint
