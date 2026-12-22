/-
Copyright (c) 2026 Sean Perazzolo. All rights reserved.
Released under Apache 2.0. Adapted from MIPRE/LCS/Strategy/Equivalence.lean,
vidick/MIPRE-formalization commit 5926bdff5db621f44682a101007ef2fe3ae8d970.
-/
module

public import Papers.LowTotalDegree.BCSHalting.PerfectIncidence
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Tactic

/-! Joint spectral measurements for an arbitrary finite commuting row.
The normalization argument is adapted to Boolean outcomes from upstream LCS. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.BaseSpectral

open Finset Matrix QuantumParallelRepetition
open scoped ComplexOrder

abbrev M (m : ℕ) := Matrix (Fin m) (Fin m) ℂ

def sign (b : Bool) : ℂ := if b then -1 else 1

theorem sign_ne {a b : Bool} (h : a ≠ b) : sign a ≠ sign b := by
  cases a <;> cases b <;> first | exact (h rfl).elim | norm_num [sign]

def bitEffect {m : ℕ} (U : M m) (b : Bool) : M m :=
  (1 / 2 : ℂ) • (1 + sign b • U)

theorem bitEffect_sum {m : ℕ} (U : M m) :
    (∑ b, bitEffect U b) = 1 := by
  simp only [Fintype.sum_bool, bitEffect, sign, Bool.false_eq_true, ↓reduceIte,
    one_smul, neg_smul, ← smul_add]
  module

theorem bitEffect_eigen {m : ℕ} (U : M m) (hU : U * U = 1) (b : Bool) :
    U * bitEffect U b = sign b • bitEffect U b := by
  rw [bitEffect, Matrix.mul_smul, mul_add, mul_one, Matrix.mul_smul, hU]
  cases b <;> simp only [sign, Bool.false_eq_true, ↓reduceIte,
    one_smul, neg_smul] <;> module

theorem commute_bitEffect {m : ℕ} {U V : M m} (h : Commute U V) (b : Bool) :
    Commute U (bitEffect V b) :=
  Commute.smul_right (Commute.add_right (.one_right U) (h.smul_right _)) _

theorem bitEffect_commute {m : ℕ} {U V : M m} (h : Commute U V) (a b : Bool) :
    Commute (bitEffect U a) (bitEffect V b) :=
  (commute_bitEffect (commute_bitEffect h b).symm a).symm

theorem bitEffect_eigen_right {m : ℕ} (U : M m) (hU : U * U = 1) (b : Bool) :
    bitEffect U b * U = sign b • bitEffect U b :=
  (commute_bitEffect (Commute.refl U) b).symm.eq.trans (bitEffect_eigen U hU b)

theorem bitEffect_idem {m : ℕ} (U : M m) (hU : U * U = 1) (b : Bool) :
    bitEffect U b * bitEffect U b = bitEffect U b := by
  change (1 / 2 : ℂ) • (1 + sign b • U) * bitEffect U b = bitEffect U b
  rw [smul_mul_assoc, add_mul, one_mul, smul_mul_assoc, bitEffect_eigen U hU b]
  cases b <;> simp only [sign, Bool.false_eq_true, ↓reduceIte,
    one_smul, neg_smul] <;> module

theorem bitEffect_star {m : ℕ} (U : M m) (hU : star U = U) (b : Bool) :
    star (bitEffect U b) = bitEffect U b := by
  cases b <;>
    simp [bitEffect, sign, hU, star_smul]

theorem positive_of_star_idem {m : ℕ} (P : M m) (hs : star P = P)
    (hi : P * P = P) : P.PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self P
  change (star P * P).PosSemidef at h
  rwa [hs, hi] at h

def bitPOVM {m : ℕ} (U : M m) (hs : star U = U) (hi : U * U = 1) :
    POVM Bool (Fin m) where
  effect := bitEffect U
  positive b := positive_of_star_idem _ (bitEffect_star U hs b) (bitEffect_idem U hi b)
  complete := bitEffect_sum U

variable {I : Type} {m : ℕ} (V : I → M m)
  (comm : ∀ i j, Commute (V i) (V j))

def jointPartial [DecidableEq I] (s : Finset I) (a : ∀ i ∈ s, Bool) : M m :=
  s.noncommProd (fun i => if hi : i ∈ s then bitEffect (V i) (a i hi) else 1)
    (by
      intro i hi j hj _
      have hi' : i ∈ s := hi
      have hj' : j ∈ s := hj
      change Commute (if h : i ∈ s then bitEffect (V i) (a i h) else 1)
        (if h : j ∈ s then bitEffect (V j) (a j h) else 1)
      rw [dite_eq_left hi', dite_eq_left hj']
      exact bitEffect_commute (comm i j) (a i hi') (a j hj'))

instance fintypePartialBool [DecidableEq I] (s : Finset I) :
    Fintype (∀ i ∈ s, Bool) :=
  Fintype.ofEquiv ({j // j ∈ s} → Bool) {
    toFun := fun a j h => a ⟨j, h⟩
    invFun := fun a j => a j.1 j.2
    left_inv := by intro a; funext j; rfl
    right_inv := by intro a; funext j hj; rfl }

set_option backward.isDefEq.respectTransparency false in
theorem jointPartial_sum [DecidableEq I] (s : Finset I) :
    (∑ a : ∀ i ∈ s, Bool, jointPartial V comm s a) = 1 := by
  induction s using Finset.induction with
  | empty =>
    let _ : Unique ((i : I) → i ∈ (∅ : Finset I) → Bool) :=
      ⟨⟨fun _ _ => false⟩, fun a => by
        funext i hi
        exact (Finset.notMem_empty i hi).elim⟩
    simp [jointPartial]
  | @insert i s hi ih =>
    let e := Finset.insertPiProdEquiv (fun _ : I => Bool) (s := s) (a := i) hi
    calc
      (∑ a : ∀ j ∈ insert i s, Bool, jointPartial V comm (insert i s) a)
          = ∑ p : Bool × (∀ j ∈ s, Bool), jointPartial V comm (insert i s) (e.symm p) := by
              apply Fintype.sum_equiv e
              intro a
              rw [e.symm_apply_apply]
      _ = ∑ p : Bool × (∀ j ∈ s, Bool), bitEffect (V i) p.1 * jointPartial V comm s p.2 := by
          apply Finset.sum_congr rfl
          rintro ⟨b, a⟩ -
          unfold jointPartial
          rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi]
          have he : e.symm (b, a) i (Finset.mem_insert_self i s) = b := by
            change Finset.prodPiInsert (fun _ : I => Bool) (b, a) i
              (Finset.mem_insert_self i s) = b
            simp [Finset.prodPiInsert]
          simp only [he, Finset.mem_insert, true_or, ↓reduceDIte]
          congr 1
          apply Finset.noncommProd_congr rfl
          intro j hj
          have hji : j ≠ i := by rintro rfl; exact hi hj
          have he' : e.symm (b, a) j (Finset.mem_insert_of_mem hj) = a j hj := by
            change Finset.prodPiInsert (fun _ : I => Bool) (b, a) j
              (Finset.mem_insert_of_mem hj) = a j hj
            simp [Finset.prodPiInsert, hji]
          simp [hj, hji, he']
      _ = ∑ a : ∀ j ∈ s, Bool, (∑ b : Bool, bitEffect (V i) b) * jointPartial V comm s a := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          simp only [Finset.sum_mul]
      _ = 1 := by simpa only [bitEffect_sum, one_mul] using ih

def jointOn (s : Finset I) (a : I → Bool) : M m :=
  s.noncommProd (fun i => bitEffect (V i) (a i))
    (fun i _ j _ _ => bitEffect_commute (comm i j) (a i) (a j))

set_option backward.isDefEq.respectTransparency false in
theorem jointOn_star (s : Finset I) (a : I → Bool) (hs : ∀ i, star (V i) = V i) :
    star (jointOn V comm s a) = jointOn V comm s a := by
  classical
  induction s using Finset.induction with
  | empty => simp only [jointOn, Finset.noncommProd_empty, star_one]
  | @insert i s hi ih =>
    unfold jointOn at *
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi, star_mul, ih, bitEffect_star _ (hs i)]
    symm
    exact (Finset.noncommProd_commute s _ _ _ fun j _ =>
      bitEffect_commute (comm i j) (a i) (a j)).eq

set_option backward.isDefEq.respectTransparency false in
theorem jointOn_idem (s : Finset I) (a : I → Bool) (hi : ∀ i, V i * V i = 1) :
    jointOn V comm s a * jointOn V comm s a = jointOn V comm s a := by
  unfold jointOn
  rw [← Finset.noncommProd_mul_distrib _ _ _ _
    (fun i _ j _ _ => bitEffect_commute (comm i j) (a i) (a j))]
  exact Finset.noncommProd_congr rfl (fun i _ => bitEffect_idem _ (hi i) _) _

theorem jointOn_eigen (s : Finset I) (a : I → Bool) (hi : ∀ i, V i * V i = 1)
    {i : I} (his : i ∈ s) :
    V i * jointOn V comm s a = sign (a i) • jointOn V comm s a := by
  classical
  let f : I → M m := fun j => bitEffect (V j) (a j)
  let J := (s.erase i).noncommProd f
    (fun j _ k _ _ => bitEffect_commute (comm j k) (a j) (a k))
  have hJ : jointOn V comm s a = f i * J := by
    symm
    exact Finset.mul_noncommProd_erase s his f _
  rw [hJ, ← mul_assoc, bitEffect_eigen _ (hi i), smul_mul_assoc]

theorem jointOn_complete [Fintype I] [DecidableEq I] (a : I → Bool) :
    jointOn V comm Finset.univ a = jointPartial V comm Finset.univ (fun i _ => a i) := by
  unfold jointOn jointPartial
  exact Finset.noncommProd_congr rfl (fun i hi => by simp) _

def jointPOVM [Fintype I] [DecidableEq I] (hs : ∀ i, star (V i) = V i) (hi : ∀ i, V i * V i = 1) :
    POVM (I → Bool) (Fin m) where
  effect := jointOn V comm Finset.univ
  positive a := positive_of_star_idem _ (jointOn_star V comm _ a hs)
    (jointOn_idem V comm _ a hi)
  complete := by
    let e : (I → Bool) ≃ (∀ i ∈ (Finset.univ : Finset I), Bool) := {
      toFun := fun a i _ => a i
      invFun := fun a i => a i (Finset.mem_univ i)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    rw [← jointPartial_sum V comm (Finset.univ : Finset I)]
    apply Fintype.sum_equiv e
    intro a
    exact jointOn_complete V comm a

end Papers.LowTotalDegree.BCSHalting.BaseSpectral
