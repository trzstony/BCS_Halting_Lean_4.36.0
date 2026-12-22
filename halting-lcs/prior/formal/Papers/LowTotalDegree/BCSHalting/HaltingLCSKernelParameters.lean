module

public import Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelHadamard
public import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic

/-! Mathematical instantiation for an arbitrary binary subspace. A
complement gives a parity-check matrix with at most n rows; cardinality
bounds then give the required grid, tag, and node embeddings. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelSampler

open Finset CVY CVY.Weighted HaltingLCSCodeView
open scoped BigOperators

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra Bit F] {n h m : ℕ}

def parityMap (C : Submodule Bit (Word n)) : Word n →ₗ[Bit] Word n :=
  let P := (Submodule.exists_isCompl C).choose
  P.projection C (Submodule.exists_isCompl C).choose_spec.symm

theorem parityMap_ker (C : Submodule Bit (Word n)) : (parityMap C).ker = C :=
  Submodule.ker_projection _

def parityMatrix (C : Submodule Bit (Word n)) (i j : Fin n) : Bit :=
  parityMap C (Pi.single j 1) i

theorem parityMatrix_eval (C : Submodule Bit (Word n)) (x : Word n) (i : Fin n) :
    (∑ a, parityMatrix C i a * x a) = parityMap C x i := by
  have he : x = ∑ a, x a • Pi.single a (1 : Bit) := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [sum_eq_single_of_mem j (mem_univ _)]
    · simp
    · intro a _ ha
      simp [Pi.single_eq_of_ne (Ne.symm ha)]
  conv_rhs => rw [he]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, parityMatrix]
  exact sum_congr rfl fun a _ => mul_comm _ _

theorem parityMatrix_iff (C : Submodule Bit (Word n)) (x : Word n) :
    (∀ i, ∑ a, parityMatrix C i a * x a = 0) ↔ x ∈ C := by
  simp only [parityMatrix_eval]
  have he : x ∈ C ↔ parityMap C x = 0 := by
    conv_lhs => rw [← parityMap_ker C]
    exact LinearMap.mem_ker
  rw [he]
  exact ⟨fun h => funext h, fun h i => congrFun h i⟩

def partialNodeCount (h m : ℕ) := Fintype.card (PartialSlot (Fin h) m)

theorem partialNodeCount_eq (h m : ℕ) : partialNodeCount h m = m * h + m + 2 := by
  simp [partialNodeCount, PartialSlot]
  omega

def shapeBound (h m : ℕ) := m * (h + 1) + 4

def fieldThreshold (h m : ℕ) : ℕ :=
  max (8 * (shapeBound h m + 1) * (honestDegree h m + 1))
    (8 * ((m + m + 1) + 1) * (honestDegree h m + 1) ^ 2)

omit [Field F] [DecidableEq F] [Algebra Bit F] in
theorem fieldThreshold_room (hq : fieldThreshold h m ≤ Fintype.card F) :
    8 * (shapeBound h m + 1) * (honestDegree h m + 1) ≤ Fintype.card F ∧
    8 * ((m + m + 1) + 1) * (honestDegree h m + 1) ^ 2 ≤ Fintype.card F :=
  ⟨(le_max_left _ _).trans hq, (le_max_right _ _).trans hq⟩

def embedFinite {A B : Type} [Fintype A] [Fintype B] (h : Fintype.card A ≤ Fintype.card B) :
    A ↪ B :=
  Classical.choice (Function.Embedding.nonempty_of_card_le h)

def concreteForCode (C : Submodule Bit (Word n)) (hm : 0 < m) (hg : n ≤ h ^ m)
    (hq : fieldThreshold h m ≤ Fintype.card F) :
    ConcreteData F F (Fin n) n m (partialNodeCount h m) h := by
  let d := honestDegree h m
  let L := shapeBound h m
  let p := partialNodeCount h m
  have hrooms := fieldThreshold_room hq
  have hLq : L + 1 ≤ Fintype.card F := by
    refine Nat.le_trans ?_ hrooms.1
    have h0 : 1 ≤ 8 * (d + 1) := by omega
    have h1 := Nat.mul_le_mul_left (L + 1) h0
    simpa only [Nat.mul_one, Nat.mul_left_comm, Nat.mul_assoc] using h1
  have hpL : p ≤ L := by
    dsimp [p, L]
    rw [partialNodeCount_eq, shapeBound, Nat.mul_add, Nat.mul_one]
    omega
  have hLg : h ≤ L := by
    unfold L shapeBound
    have hh : h + 1 ≤ m * (h + 1) := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (h + 1) hm
    omega
  have hLt : Fintype.card (HonestTag m) ≤ L := by
    have hh : m ≤ m * (h + 1) := by nlinarith
    simp only [HonestTag, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
    unfold L shapeBound
    omega
  have hld : 1 ≤ L := by unfold L shapeBound; omega
  have hdetect : 4 * d ≤ Fintype.card F := by
    refine Nat.le_trans ?_ hrooms.1
    have hf : 4 ≤ 8 * (L + 1) := by omega
    exact (Nat.mul_le_mul_left 4 (Nat.le_succ d)).trans (Nat.mul_le_mul_right (d + 1) hf)
  let lambda := (existsFieldRead (F := F)).choose
  have hl : lambda 1 = 1 := (existsFieldRead (F := F)).choose_spec
  let place : Fin n ↪ Grid h m := embedFinite
    (by simpa [Grid, Fintype.card_fun] using hg)
  exact {
    grid := embedFinite (by simpa using hLg.trans (Nat.le_of_succ_le hLq))
    gamma := embedFinite (hLt.trans (Nat.le_of_succ_le hLq))
    nodes := embedFinite (by simpa using hpL.trans (Nat.le_of_succ_le hLq))
    order := (Fintype.equivFin _).symm
    row := place
    col := place
    matrix := parityMatrix C
    encode := fieldEncode lambda
    lambda := lambda
    lambda_one := hl
    bit := binaryRead
    bit_injective := binaryRead_injective
    half := fieldEncode_half lambda hl
    punctured := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hpL) hLq
    degree_room := HaltingLCSKernelViews.field_size_room _ _ _ _ hpL hrooms.1
    link_room := by
      simpa only [Nat.mul_one] using HaltingLCSKernelViews.field_size_room _ 1 L d hld hrooms.1
    detect_room := hdetect
    line_room := Or.inr hrooms.2
  }

/-- One mathematical verifier with a fixed honest linear proof and its
robustness, for any code and any weight law. The field can be chosen once
the shape bounds hold. -/
theorem codeVerifier (C : Submodule Bit (Word n)) (hm : 0 < m) (hg : n ≤ h ^ m)
    (hq : fieldThreshold h m ≤ Fintype.card F) (μ : PMF (Fin n)) :
    let D := concreteForCode (F := F) C hm hg hq
    Robust D.viewData.views (law (by omega) μ) C μ D.viewData.inputNames concreteConstant ∧
      ∀ x ∈ C, ∀ q, HaltingLCSCodeView.restrict D.viewData.views q (D.honestTable x) ∈
        D.viewData.views.legal q := by
  let D := concreteForCode (F := F) C hm hg hq
  change Robust D.viewData.views (law (by omega) μ) C μ D.viewData.inputNames concreteConstant ∧ _
  refine ⟨concreteRobust D C μ (fun y hy => (parityMatrix_iff C y).mp hy), ?_⟩
  · intro x hx q
    exact honest_legal D x ((parityMatrix_iff C x).mpr hx) q

end Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelSampler
