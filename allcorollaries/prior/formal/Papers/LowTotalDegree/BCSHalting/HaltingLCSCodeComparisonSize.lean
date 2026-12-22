module

public import Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelSizeWidths
public import Papers.LowTotalDegree.BCSHalting.HaltingLCSCodeComparison
public import Papers.LowTotalDegree.BCSHalting.HaltingLCSWeightedBitResources
import Mathlib.Tactic

/-! Finite resource bounds for the actual combined comparison and Fourier
samplers in Section 3. All counts use the literal types, prior to removing
zero-weight tests or identifying equal relators. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSCodeRelations

open CVY CVY.Weighted HaltingLCSCodeView
open CVYBase (Bits FieldWidth)
open HaltingLCSKernelSampler.Chosen

set_option maxHeartbeats 1000000
set_option exponentiation.threshold 4096

variable {n : ℕ} (C : Submodule Bit (Word n))

local notation "k" => Fintype.card (AllNames C)
local notation "V" => shortViews C
local notation "M" => sizeBase n

def comparisonWidthFactor : ℕ := shortWidthFactor + 3000000

def comparisonCountExponent : ℕ := 1684 * 3569 + (3240 + shortWidthFactor) + 1

private theorem sizeBase_mono_card : sizeBase k ≤ M ^ 1684 := by
  have hk := allNames_card_le C
  have hM := sizeBase_ge_two n
  have h16 : 16 ≤ M := by
    have h : 16 ≤ scale n := le_max_left _ _
    unfold sizeBase
    omega
  have h16' : 16 ≤ M ^ 1683 := h16.trans
    (by have ht := Nat.pow_le_pow_right (by omega : 0 < M) (by decide : 1 ≤ 1683)
        simpa only [pow_one] using ht)
  change 2 * max 16 k ≤ M ^ 1684
  calc
    _ ≤ 2 * M ^ 1683 := Nat.mul_le_mul_left _ (max_le h16' hk)
    _ ≤ _ := (Nat.mul_le_mul_right (M ^ 1683) hM).trans_eq (pow_succ' M 1683).symm

private theorem outerGrid_le : bitGridSide k ≤ 3368 * gridSide n := by
  have hu : M ≤ 2 ^ (gridSide n + 1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide : 1 < 2) _)
  have h : gridSide n + 1 ≤ 2 * gridSide n := by
    have := gridSide_ge_four n
    omega
  have hu' : M ≤ 2 ^ (2 * gridSide n) := hu.trans (Nat.pow_le_pow_right (by decide) h)
  change gridSide k ≤ _
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  calc
    _ ≤ sizeBase k := by unfold sizeBase; omega
    _ ≤ M ^ 1684 := sizeBase_mono_card C
    _ ≤ (2 ^ (2 * gridSide n)) ^ 1684 := Nat.pow_le_pow_left hu' _
    _ = _ := by rw [← pow_mul]; congr 1; omega

private theorem cvyAnswer_le :
    Module.finrank Bit (Coefficients (KField k) (bitInnerDim k)) ≤ 3000000 * gridSide n := by
  calc
    _ ≤ 792 * bitGridSide k := manuscriptAliceAnswerBits k
    _ ≤ 792 * (3368 * gridSide n) := Nat.mul_le_mul_left _ (outerGrid_le C)
    _ = 2667456 * gridSide n := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

private theorem cvyField_le : Module.finrank Bit (KField k) ≤ 3000000 * gridSide n := by
  refine (Nat.le_mul_of_pos_left _ (Nat.succ_pos (bitInnerDim k))).trans ?_
  calc
    _ = Module.finrank Bit (Coefficients (KField k) (bitInnerDim k)) := by
      rw [concreteBitAlice_finrank, (concreteBitBob_finrank (manuscriptFactor k) k).1]
    _ ≤ _ := cvyAnswer_le C

theorem comparisonAlice_width (a : AQ V) :
    Fintype.card (IxA V a) ≤ comparisonWidthFactor * gridSide n := by
  cases a with
  | inl a =>
    change Fintype.card (Fin (bitInnerDim k + 1) × FieldWidth (KField k)) ≤ _
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hEq := (LinearEquiv.finrank_eq (CVYBase.coeffCoordinates (F := KField k) (bitInnerDim k)))
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin] at hEq
    exact (hEq.symm.le.trans (cvyAnswer_le C)).trans
      (Nat.mul_le_mul_right _ (Nat.le_add_left ..))
  | inr r =>
    change Fintype.card (Fin (Module.finrank Bit ((V).legal r))) ≤ _
    rw [Fintype.card_fin]
    exact (shortLegal_finrank_le C r).trans (Nat.mul_le_mul_right _ (Nat.le_add_right ..))

private theorem one_le_widthBound : 1 ≤ comparisonWidthFactor * gridSide n := by
  have h₁ : 1 ≤ comparisonWidthFactor := by unfold comparisonWidthFactor; omega
  have h₂ : 1 ≤ gridSide n := (by decide : 1 ≤ 4).trans (gridSide_ge_four n)
  simpa only [one_mul] using Nat.mul_le_mul h₁ h₂

theorem comparisonBob_width (b : BQ k) :
    Fintype.card (IxB b) ≤ comparisonWidthFactor * gridSide n := by
  cases b with
  | inl b =>
    change Fintype.card (FieldWidth (KField k)) ≤ _
    rw [Fintype.card_fin]
    exact (cvyField_le C).trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..))
  | inr i => simpa only [IxB, Fintype.card_unit] using one_le_widthBound (n := n)

theorem comparisonTest_width (t : T V) :
    Fintype.card (IxW V t) ≤ comparisonWidthFactor * gridSide n := by
  rcases t with (⟨_, _, _⟩ | ⟨_, _⟩) | ⟨_, _⟩
  · change Fintype.card (FieldWidth (KField k)) ≤ _
    rw [Fintype.card_fin]
    exact (cvyField_le C).trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..))
  · simpa only [IxW, Fintype.card_unit] using one_le_widthBound (n := n)
  · simpa only [IxW, Fintype.card_unit] using one_le_widthBound (n := n)

private theorem double_pow_le_succ (s b : ℕ) (hs : 2 ≤ s) :
    s ^ b + s ^ b ≤ s ^ (b + 1) := by
  rw [← two_mul, pow_succ']
  exact Nat.mul_le_mul_right _ hs

private theorem size_lift {a b : ℕ} (h : a ≤ sizeBase k ^ b) :
    a ≤ M ^ (1684 * b) := by
  refine h.trans ?_
  rw [pow_mul]
  exact Nat.pow_le_pow_left (sizeBase_mono_card C) _

set_option exponentiation.threshold 7000000 in
/-- Polynomial question counts for each player and polynomial raw test count. -/
theorem comparison_card_le :
    Fintype.card (AQ V) ≤ M ^ comparisonCountExponent ∧
      Fintype.card (BQ k) ≤ M ^ comparisonCountExponent ∧
      Fintype.card (T V) ≤ M ^ comparisonCountExponent := by
  obtain ⟨ha, hb, ht⟩ := concrete_cardinality_polynomial k
  let f := 1684 * 3569 + (3240 + shortWidthFactor)
  have hM : 0 < M := (by decide : 0 < 2).trans_le (sizeBase_ge_two n)
  have hf : 1684 * 3569 ≤ f := Nat.le_add_right ..
  have hf' : 3240 + shortWidthFactor ≤ f := Nat.le_add_left ..
  have hA : Fintype.card (AliceQuestion (KField k) k (bitOuterDim k) (bitInnerDim k)) ≤ M ^ f := by
    calc
      _ ≤ M ^ (1684 * 1784) := size_lift C (b := 1784) ha
      _ ≤ _ := Nat.pow_le_pow_right hM
        ((Nat.mul_le_mul_left 1684 (by decide : 1784 ≤ 3569)).trans hf)
  have hB : Fintype.card (BQ k) ≤ M ^ (f + 1) := by
    calc
      _ ≤ M ^ (1684 * 993) := size_lift C (b := 993) hb
      _ ≤ _ := Nat.pow_le_pow_right hM
        ((Nat.mul_le_mul_left 1684 (by decide : 993 ≤ 3569)).trans (hf.trans (Nat.le_succ f)))
  have hT : Fintype.card (BitTest (KField k) k (bitOuterDim k) (bitInnerDim k)) ≤ M ^ f := by
    calc
      _ ≤ M ^ (1684 * 3569) := size_lift C (b := 3569) ht
      _ ≤ _ := Nat.pow_le_pow_right hM hf
  have hv := (shortTests_card_le C).trans (Nat.pow_le_pow_right hM
    ((Nat.le_add_right 3240 shortWidthFactor).trans hf'))
  have hs := (shortSlots_card_le C).trans (Nat.pow_le_pow_right hM hf')
  refine ⟨?_, hB, ?_⟩
  · change Fintype.card (AliceQuestion (KField k) k (bitOuterDim k) (bitInnerDim k) ⊕
      ShortTests C) ≤ M ^ (f + 1)
    rw [Fintype.card_sum]
    exact (Nat.add_le_add hA hv).trans (double_pow_le_succ _ _ (sizeBase_ge_two n))
  · change Fintype.card (BitTest (KField k) k (bitOuterDim k) (bitInnerDim k) ⊕
      (Σ q : ShortTests C, Fin ((V).width q))) ≤ M ^ (f + 1)
    rw [Fintype.card_sum]
    exact (Nat.add_le_add hT hs).trans (double_pow_le_succ _ _ (sizeBase_ge_two n))

private theorem bitMasks_card_le {I : Type} [Fintype I] [DecidableEq I]
    (h : Fintype.card I ≤ comparisonWidthFactor * gridSide n) :
    Fintype.card (Bits I) ≤ M ^ comparisonWidthFactor := by
  rw [Fintype.card_fun, ZMod.card]
  calc
    _ ≤ 2 ^ (gridSide n * comparisonWidthFactor) :=
      Nat.pow_le_pow_right (by decide) (by simpa only [Nat.mul_comm comparisonWidthFactor] using h)
    _ = (2 ^ gridSide n) ^ comparisonWidthFactor := pow_mul _ _ _
    _ ≤ _ := Nat.pow_le_pow_left (cvyTwoPowGridSide_le n) _

/-- Number of nonzero labelled Fourier generators, before basis and
prefix-sum generators are adjoined. -/
theorem comparisonNamed_card_le :
    Fintype.card (Named V) ≤ M ^ (comparisonCountExponent + comparisonWidthFactor + 1) := by
  classical
  have ha : Fintype.card (LeftName V) ≤ M ^ (comparisonCountExponent + comparisonWidthFactor) := by
    refine (kernelCard_sigma_le _ (fun a => (Fintype.card_subtype_le _).trans
      (bitMasks_card_le (comparisonAlice_width C a)))).trans ?_
    exact (Nat.mul_le_mul_right _ (comparison_card_le C).1).trans_eq (pow_add _ _ _).symm
  have hb : Fintype.card (RightName k) ≤ M ^ (comparisonCountExponent + comparisonWidthFactor) := by
    refine (kernelCard_sigma_le _ (fun b => (Fintype.card_subtype_le _).trans
      (bitMasks_card_le (comparisonBob_width C b)))).trans ?_
    exact (Nat.mul_le_mul_right _ (comparison_card_le C).2.1).trans_eq (pow_add _ _ _).symm
  rw [Fintype.card_sum]
  exact (Nat.add_le_add ha hb).trans (double_pow_le_succ _ _ (sizeBase_ge_two n))

instance comparisonFourierTailFintype (t : T V) : Fintype
    (Bits (IxW V t) × Bits (IxA V (aOf V t)) × Bits (IxB (bOf V t))) := inferInstance

instance comparisonFourierDrawFintype : Fintype (FourierDraw V) := by
  change Fintype (Σ t : T V, Bits (IxW V t) × Bits (IxA V (aOf V t)) × Bits (IxB (bOf V t)))
  exact Sigma.instFintype

/-- Polynomially many raw four-letter Fourier rows. Identifying equal words
or restricting to positive mass only shrinks this upper bound. -/
theorem comparisonFourierDraw_card_le :
    Fintype.card (FourierDraw V) ≤ M ^ (comparisonCountExponent + 3 * comparisonWidthFactor) := by
  have ht (t : T V) : Fintype.card
      (Bits (IxW V t) × Bits (IxA V (aOf V t)) × Bits (IxB (bOf V t))) ≤
        M ^ (3 * comparisonWidthFactor) := by
    rw [Fintype.card_prod, Fintype.card_prod]
    calc
      _ ≤ M ^ comparisonWidthFactor *
          (M ^ comparisonWidthFactor * M ^ comparisonWidthFactor) :=
        Nat.mul_le_mul (bitMasks_card_le (comparisonTest_width C t))
          (Nat.mul_le_mul (bitMasks_card_le (comparisonAlice_width C (aOf V t)))
            (bitMasks_card_le (comparisonBob_width C (bOf V t))))
      _ = _ := by rw [← pow_add, ← pow_add]; congr 1
  refine (kernelCard_sigma_le _ ht).trans ?_
  exact (Nat.mul_le_mul_right _ (comparison_card_le C).2.2).trans_eq (pow_add _ _ _).symm

theorem comparisonFourierDraw_natCard_le :
    Nat.card (FourierDraw V) ≤ M ^ (comparisonCountExponent + 3 * comparisonWidthFactor) := by
  rw [Nat.card_eq_fintype_card]
  exact comparisonFourierDraw_card_le C

end Papers.LowTotalDegree.BCSHalting.HaltingLCSCodeRelations
