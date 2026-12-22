module

public import Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelParameters
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-! Exact manuscript choices of the grid dimensions and field order.
This supplies the data for the mathematical verifier, not a native field
construction or an efficiency theorem. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelSampler

open CVY HaltingLCSCodeView

namespace Chosen

def scale (n : ℕ) := max 16 n

def gridSide (n : ℕ) := Nat.clog 2 (scale n)

def gridDimension (n : ℕ) := Nat.clog (gridSide n) (scale n)

theorem scale_gt (n : ℕ) : 1 < scale n := by
  have h := le_max_left 16 n
  exact (show 1 < 16 by decide).trans_le h

theorem gridSide_gt (n : ℕ) : 1 < gridSide n := by
  by_contra! h
  have hh : scale n ≤ 2 ^ 1 := (Nat.clog_le_iff_le_pow (by decide)).mp h
  have hn : 16 ≤ scale n := le_max_left _ _
  norm_num at hh
  omega

theorem gridDimension_pos (n : ℕ) : 0 < gridDimension n :=
  Nat.clog_pos (gridSide_gt n) (scale_gt n)

theorem capacity (n : ℕ) : n ≤ gridSide n ^ gridDimension n :=
  (le_max_right 16 n).trans (Nat.le_pow_clog (gridSide_gt n) (scale n))

def qMin (n : ℕ) := fieldThreshold (gridSide n) (gridDimension n)

def fieldRank (n : ℕ) := Nat.clog 2 (qMin n)

theorem qMin_gt (n : ℕ) : 1 < qMin n := by
  unfold qMin fieldThreshold
  refine (show 1 < 8 * (shapeBound (gridSide n) (gridDimension n) + 1) *
    (honestDegree (gridSide n) (gridDimension n) + 1) by nlinarith : _).trans_le (le_max_left _ _)

theorem fieldRank_pos (n : ℕ) : 0 < fieldRank n := Nat.clog_pos (by decide) (qMin_gt n)

theorem fieldRank_minimal (n t : ℕ) : qMin n ≤ 2 ^ t ↔ fieldRank n ≤ t :=
  (Nat.clog_le_iff_le_pow (by decide)).symm

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

abbrev Field (n : ℕ) := GaloisField 2 (fieldRank n)

noncomputable instance fieldFintype (n : ℕ) : Fintype (Field n) := Fintype.ofFinite _

noncomputable instance fieldDecEq (n : ℕ) : DecidableEq (Field n) := Classical.decEq _

theorem fieldCard (n : ℕ) : Fintype.card (Field n) = 2 ^ fieldRank n := by
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 2 (fieldRank n) (fieldRank_pos n).ne'

theorem rooms (n : ℕ) : fieldThreshold (gridSide n) (gridDimension n) ≤ Fintype.card (Field n) := by
  rw [fieldCard]
  exact Nat.le_pow_clog (by decide) (qMin n)

def concrete {n : ℕ} (C : Submodule Bit (Word n)) :
    ConcreteData (Field n) (Field n) (Fin n) n (gridDimension n)
      (partialNodeCount (gridSide n) (gridDimension n)) (gridSide n) :=
  concreteForCode (F := Field n) C (gridDimension_pos n) (capacity n) (rooms n)

/-- Mathematical existence of the literal first-layer tester for every
binary subspace, with the paper's parameter choices. -/
theorem concrete_correct {n : ℕ} (C : Submodule Bit (Word n)) (μ : PMF (Fin n)) :
    let D := concrete C
    Robust D.viewData.views (law (by omega) μ) C μ D.viewData.inputNames concreteConstant ∧
      ∀ x ∈ C, ∀ q, HaltingLCSCodeView.restrict D.viewData.views q (D.honestTable x) ∈
        D.viewData.views.legal q :=
  codeVerifier (F := Field n) C (gridDimension_pos n) (capacity n) (rooms n) μ

end Chosen

end Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelSampler
