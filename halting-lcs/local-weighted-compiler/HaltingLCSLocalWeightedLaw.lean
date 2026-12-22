import HaltingLCSLocalWeightedLayout
import WeightedRowCopy

/-! An exact executable rational law, with every row retaining its
system/row occurrence, and coinciding with the analytic mixed law. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace HaltingLCS.LocalWeighted

open Finset Papers.LowTotalDegree.BCSHalting
open BaseGame HaltingLCSLocalSystemWeights HaltingLCS.WeightedRowCopy LocalWord
open HaltingGroupWitness (Word Letter)
open scoped BigOperators

variable {I R : Type} [DecidableEq I] [DecidableEq R] [Fintype R]
variable (rels : R → Word I) (W : Word I)

def systemWeightRat (ν : R → ℚ) : R ⊕ Bool → ℚ
  | .inl k => ν k / 2
  | .inr _ => 1 / 4

def rowWeightRat (ν : R → ℚ) (r : GlobalRow rels W) : ℚ :=
  systemWeightRat ν r.1 / (Fintype.card (localRow rels W r.1) : ℚ)

theorem rowWeightRat_cast (ν : R → ℚ) (r : GlobalRow rels W) :
    (rowWeightRat rels W ν r : ℝ) =
      rowWeight (fun k => (ν k : ℝ)) (systemRows rels W) r := by
  unfold rowWeight
  rw [Finset.sum_eq_single r.1]
  · simp only [mem_systemRows, card_systemRows, ↓reduceIte]
    rcases r with ⟨k | b, x⟩ <;> simp [rowWeightRat, systemWeightRat, systemWeight]
  · intro k _ h
    simp [mem_systemRows, Ne.symm h]
  · simp

theorem rowWeightRat_normalized (ν : R → ℚ) (hν : ∑ r, ν r = 1) :
    ∑ r, rowWeightRat rels W ν r = 1 := by
  exact_mod_cast (show (∑ r, (rowWeightRat rels W ν r : ℝ)) = 1 by
    simp only [rowWeightRat_cast]
    exact rowWeight_normalized _ (by exact_mod_cast hν) _ (systemRows_nonempty rels W))

theorem rowWeightRat_pos (ν : R → ℚ) (hν : ∀ k, 0 < ν k) (r : GlobalRow rels W) :
    0 < rowWeightRat rels W ν r := by
  unfold rowWeightRat
  have hc : 0 < Fintype.card (localRow rels W r.1) := Fintype.card_pos
  apply div_pos _ (by exact_mod_cast hc)
  rcases r with ⟨k | b, x⟩
  · exact div_pos (hν k) (by norm_num)
  · norm_num [systemWeightRat]

theorem systemMass (ν : R → ℚ) (s : R ⊕ Bool) :
    ∑ r ∈ systemRows rels W s, rowWeightRat rels W ν r = systemWeightRat ν s := by
  have hc : (Fintype.card (localRow rels W s) : ℚ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (localRow rels W s) ≠ 0)
  simp only [systemRows, Finset.sum_map, Function.Embedding.coeFn_mk, rowWeightRat]
  change (∑ _ : localRow rels W s,
    systemWeightRat ν s / (Fintype.card (localRow rels W s) : ℚ)) = _
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel₀ _ hc

section Game

variable [Fintype I]
variable (ν : R → ℚ) (hν : ∀ r, 0 < ν r) (hν₁ : ∑ r, ν r = 1)

instance globalVarDecEq : DecidableEq (GlobalVar rels W) := by
  let fiber (k : R ⊕ Unit) :=
    {v : WordVar rels W k // readPublic (supportedWord (rewritten rels W k)) v = none}
  letI instFiber (k : R ⊕ Unit) : DecidableEq (fiber k) := by
    letI : DecidableEq (WordVar rels W k) := by
      rcases k with k | k
      · exact localVarDecEq rels W (.inl k)
      · cases k
        exact localVarDecEq rels W (.inr false)
    dsimp only [fiber]
    infer_instance
  letI : DecidableEq (Sigma fiber) := @Sigma.instDecidableEqSigma _ _ inferInstance instFiber
  letI : DecidableEq MarkerAux := inferInstanceAs
    (DecidableEq {v : MarkerVar // v ≠ LocalMarker.publicJ})
  change DecidableEq ((Letter I ⊕ Sigma fiber) ⊕ MarkerAux)
  infer_instance

instance globalVarFintype : Fintype (GlobalVar rels W) := by
  letI (k : R ⊕ Unit) : Fintype (Names (rewritten rels W k)) :=
    inferInstanceAs (Fintype {i : Letter I // i ∈ (rewritten rels W k).toFinset})
  letI (k : R ⊕ Unit) : DecidableEq (Names (rewritten rels W k)) :=
    inferInstanceAs (DecidableEq {i : Letter I // i ∈ (rewritten rels W k).toFinset})
  letI (k : R ⊕ Unit) : Fintype (WordVar rels W k) := inferInstanceAs
    (Fintype (LVar (Names (rewritten rels W k)) (supportedWord (rewritten rels W k)).length))
  change Fintype ((Letter I ⊕ (Σ k : R ⊕ Unit,
    {v : WordVar rels W k // readPublic (supportedWord (rewritten rels W k)) v = none})) ⊕ MarkerAux)
  infer_instance

noncomputable abbrev game :=
  weighted (layout rels W) (fun r => (rowWeightRat rels W ν r : ℝ))
    (fun r => by exact_mod_cast (rowWeightRat_pos rels W ν hν r).le)
    (by exact_mod_cast rowWeightRat_normalized rels W ν hν₁)

theorem game_eq_analytic :
    game rels W ν hν hν₁ =
      weighted (layout rels W) (rowWeight (fun r => (ν r : ℝ)) (systemRows rels W))
        (rowWeight_nonneg _ (fun r => by exact_mod_cast (hν r).le) _)
        (rowWeight_normalized _ (by exact_mod_cast hν₁) _ (systemRows_nonempty rels W)) := by
  simp only [game, rowWeightRat_cast]

theorem questionWeight (r : GlobalRow rels W) (j : GlobalVar rels W) :
    (game rels W ν hν hν₁).questionWeight r j =
      if j ∈ (layout rels W).support r then (rowWeightRat rels W ν r : ℝ) / 3 else 0 := by
  by_cases h : j ∈ (layout rels W).support r <;>
    simp [game, weighted, slot, h, support_card, div_eq_mul_inv]

theorem questionWeight_pos_iff (r : GlobalRow rels W) (j : GlobalVar rels W) :
    0 < (game rels W ν hν hν₁).questionWeight r j ↔ j ∈ (layout rels W).support r := by
  rw [questionWeight]
  split
  · refine iff_of_true (div_pos ?_ (by norm_num)) ‹_›
    exact_mod_cast rowWeightRat_pos rels W ν hν r
  · simp [*]

end Game

end HaltingLCS.LocalWeighted
