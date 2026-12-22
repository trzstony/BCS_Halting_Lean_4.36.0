module

public import Papers.LowTotalDegree.BCSHalting.BaseLayoutNumericCodes
public import Papers.LowTotalDegree.BCSHalting.BaseLayoutWidthArithmetic
public import Papers.LowTotalDegree.BCSHalting.BaseGameGapOrdered
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-! Closed counts for the actual finite dependent alphabets. They depend
only on the source alphabet size and the lengths of the signed relators. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.BaseLayoutCountArithmetic

open HaltingLinearCompiler BaseSlofstraCompiler MatrixMachineCodeOrder
open BaseLayoutWidthArithmetic BaseStrategyApproximationOrdered BaseGameGapOrdered
open scoped BigOperators

def sourceVars (i k L : ℕ) : ℕ := i * i + 3 * i + 5 + 2 * (L + k)
def sourceConj (i L : ℕ) : ℕ := 3 * i + 2 * L + 1
def finalVars (v c : ℕ) : ℕ := 4 * v + 1 + c + 7 * (v + c)
def finalRows (i v c : ℕ) : ℕ := i * i + 1 + 2 * v + c + 6 * (v + c)

section Counts

variable {I K : Type} [Fintype I] [Fintype K] (r : K → List I)

theorem card_var : Fintype.card (Var I K r) =
    sourceVars (Fintype.card I) (Fintype.card K) (∑ k, (r k).length) := by
  rw [Fintype.card_congr (varCode r)]
  simp only [Code, Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_bool,
    Fintype.card_sigma, Fintype.card_fin, sourceVars]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Nat.nsmul_eq_mul]
  ring

theorem card_conj : Fintype.card (ConjIdx r) =
    sourceConj (Fintype.card I) (∑ k, (r k).length) := by
  simp only [ConjIdx, Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_bool,
    Fintype.card_sigma, Fintype.card_fin, ← Finset.mul_sum, sourceConj]
  ring

theorem card_finalVars :
    Fintype.card (FinalVar (Var I K r) (ConjIdx r)) =
      finalVars (Fintype.card (Var I K r)) (Fintype.card (ConjIdx r)) := by
  rw [Fintype.card_congr (sixCode _ _), Fintype.card_sum, Fintype.card_congr (niceCode _ _)]
  simp only [finalVars, Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_fin]
  ring

theorem card_finalRows : Fintype.card (rows r) =
    finalRows (Fintype.card I) (Fintype.card (Var I K r)) (Fintype.card (ConjIdx r)) := by
  simp only [rows, FinalRow, Row, NiceExtra, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_unit, finalRows]
  ring

end Counts

section Incidence

variable {X V : Type} [Fintype X] [Fintype V] [DecidableEq V] (D : BaseGame.Layout X V)

def pairEquiv : IncPair D ≃ Σ x : X, ↥((D.support x).offDiag) where
  toFun p := ⟨p.1.1, ⟨(p.1.2.1, p.1.2.2), Finset.mem_offDiag.mpr p.2⟩⟩
  invFun p := ⟨(p.1, p.2.1.1, p.2.1.2), Finset.mem_offDiag.mp p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_inc :
    Fintype.card (IncPair D) =
      ∑ x, ((D.support x).card * (D.support x).card - (D.support x).card) := by
  classical
  rw [Fintype.card_congr (pairEquiv D), Fintype.card_sigma]
  simp only [Fintype.card_coe, Finset.offDiag_card]

end Incidence

section Compiled

variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
    (r : K → List I) [DecidableEq (ConjIdx r)] (j : I)

set_option maxSynthPendingDepth 45 in
set_option synthInstance.maxSize 650 in
-- The actual check alphabet uses the twice-compiled finite variable type.
theorem card_check_eq :
    Fintype.card (Check (layout r j)) = 7 * Fintype.card (rows r) - 4 := by
  classical
  change Fintype.card (rows r ⊕ IncPair (layout r j)) = _
  rw [Fintype.card_sum, card_inc]
  have h (x : rows r) :
      ((layout r j).support x).card * ((layout r j).support x).card -
        ((layout r j).support x).card = if x = markRow r then 2 else 6 := by
    rw [width_eq]
    split <;> decide
  simp_rw [h]
  have hn : 0 < Fintype.card (rows r) := by
    let _ : Nonempty (rows r) := ⟨markRow r⟩
    exact Fintype.card_pos
  let k := Fintype.card (rows r)
  change k + (∑ x : rows r, (if x = markRow r then 2 else 6)) = 7 * k - 4
  have hi (x : rows r) :
      (if x = markRow r then 2 else 6) + (if x = markRow r then (4 : ℕ) else 0) = 6 := by
    split <;> simp_all
  have hs : (∑ x : rows r, (if x = markRow r then (4 : ℕ) else 0)) = 4 := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hx : (∑ x : rows r, ((if x = markRow r then 2 else 6) +
      (if x = markRow r then (4 : ℕ) else 0))) = ∑ _x : rows r, (6 : ℕ) :=
    Finset.sum_congr rfl (fun x _ => hi x)
  rw [Finset.sum_add_distrib, hs, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul] at hx
  change (∑ x : rows r, (if x = markRow r then 2 else 6)) + 4 = k * 6 at hx
  omega

end Compiled

end Papers.LowTotalDegree.BCSHalting.BaseLayoutCountArithmetic
