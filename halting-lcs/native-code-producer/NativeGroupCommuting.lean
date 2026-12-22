import Papers.LowTotalDegree.BCSHalting.NonhyperlinearCommutingWire
import Papers.LowTotalDegree.BCSHalting.NonhyperlinearCommutingValue
import NativeHaltingLCSNonhyperlinearCore

/-! Adapted from the pinned BCS Halting development NonhyperlinearCommutingWire.
The generalized support law verifies the exact serialized occurrence distribution. -/
open Papers.LowTotalDegree.BCSHalting
namespace HaltingLCS.NativeGroupCommuting
noncomputable section
open NonhyperlinearRegular NonhyperlinearMeasurements NonhyperlinearJoint
open NonhyperlinearCommutingWire
open NonhyperlinearWireGroup NonhyperlinearPresentedRows NumericWireCode VerifierWireFormat
open QuantumParallelRepetition (Game)
open ThreeVariableVerifierCore SampledComparisonGame
open scoped BigOperators

variable {V : Type} [Fintype V]

theorem perfectIndexed {I : Type} [Fintype I] (L : List RowCode) (hJ : marked L ≠ 1)
    (game : Game I V Answer Bool) (eqn : I → Equation V)
    (code : V → ℕ)
    (hSupport : ∀ x v, 0 < game.questionWeight x v →
      ∃ r ∈ L, (∀ j, (realize r).atSlot j = code ((eqn x).1 j)) ∧
        (realize r).rhs = (eqn x).2 ∧ ∃ i, (eqn x).1 i = v)
    (hAccept : ∀ x v a b, 0 < game.questionWeight x v →
      game.predicate x v a b = accept (eqn x) v a b) :
    ∃ S : Strategy I V Answer Bool (SolutionGroup L), winProbability game S = 1 := by
  classical
  let Z := SolutionGroup L
  let f (v : V) : Z := value L (some (code v))
  let X (e : Equation V) (i : Fin 3) := leftVar (f (e.1 i))
  let P (e : Equation V) : PVM Answer Z :=
    if h : ∀ i j, Commute (X e i) (X e j) then
      jointPVM (X e) (fun _ => leftVar_star _) (fun _ => leftVar_square _) h
    else jointPVM (fun _ => 1) (fun _ => star_one _) (fun _ => one_mul _)
      (fun _ _ => Commute.refl 1)
  let Q (v : V) : PVM Bool Z := binary (rightVar (f v)) (rightVar_star _) (rightVar_square _)
  have hComm (e : Equation V) (v : V) (a : Answer) (b : Bool) :
      Commute ((P e).effect a) ((Q v).effect b) := by
    unfold P
    split
    · exact joint_commute_split (fun i => leftVar_rightVar_commute (f (e.1 i)) (f v)) a b
    · exact joint_commute_split (fun _ => Commute.one_left (rightVar (f v))) a b
  let S : Strategy I V Answer Bool Z :=
    ⟨state (marked L), state_norm hJ, P ∘ eqn, Q, fun x => hComm (eqn x)⟩
  refine ⟨S, winsPerfect game S ?_⟩
  intro x v a b hxy hBad
  let e := eqn x
  obtain ⟨r, hr, hSlots, hRhs, i, hi⟩ := hSupport x v hxy
  have hf (j : Fin 3) : f (e.1 j) = rowValue L r j := by
    unfold f rowValue
    rw [hSlots j]
  have hXL (j : Fin 3) : X e j = left (rowValue L r j) := by
    change leftVar (f (e.1 j)) = _
    rw [hf, leftVar, ite_eq_left (rowValue_square hr j)]
  have hc (j l : Fin 3) : Commute (X e j) (X e l) := by
    rw [hXL j, hXL l]
    change left (rowValue L r j) * left (rowValue L r l) =
      left (rowValue L r l) * left (rowValue L r j)
    rw [← left_mul, ← left_mul, (rowValue_commute hr j l).eq]
  have ha : (P e).effect a = joint (X e) a := by
    dsimp only [P]
    rw [dite_eq_left hc]
    rfl
  have hxv : rightVar (f v) (state (marked L)) = X e i (state (marked L)) := by
    rw [← hi, hf, hXL, rightVar, ite_eq_left (rowValue_square hr i)]
    have he := (left_state_agrees (marked_commute_slot hr i)).symm
    rwa [inv_eq_of_mul_eq_one_right (rowValue_square hr i)] at he
  change (P e).effect a ((Q v).effect b (state (marked L))) = 0
  by_cases hParity : parity3 a = e.2
  · have hb : responseAtSlot a i ≠ b := by
      intro hb
      have hh : accept e v a b = true := by
        unfold accept
        exact decide_eq_true ⟨hParity, i, hi, hb⟩
      exact Bool.false_ne_true (hBad.symm.trans ((hAccept x v a b hxy).trans hh))
    have he := (split_vectors_agree _ _ _ hxv b)
    change split (rightVar (f v)) b (state (marked L)) = _ at he
    rw [ha]
    change joint (X e) a (split (rightVar (f v)) b (state (marked L))) = 0
    rw [he]
    change (joint (X e) a * split (X e i) b) (state (marked L)) = 0
    rw [joint_slot_mismatch (X e) (fun j => leftVar_square (f (e.1 j))) hc a i b hb]
    rfl
  · have hp : (X e 0 * (X e 1 * X e 2)) (state (marked L)) =
        bitSign e.2 • state (marked L) := by
      rw [hXL 0, hXL 1, hXL 2, ← left_mul, ← left_mul, rowValue_prod hr]
      change left (if r.2.2.2.1 then marked L else 1) (state (marked L)) =
        bitSign e.2 • state (marked L)
      rw [show r.2.2.2.1 = e.2 from hRhs]
      cases e.2
      · simp [bitSign, left_one]
      · rw [ite_eq_left rfl, left_marked_state (marked_square L)]
        exact (neg_one_smul ℂ _).symm
    have hz := illegal_row_zero (X e) (fun j => leftVar_square (f (e.1 j))) hc a e.2
      (state (marked L)) hp hParity
    change ((P e).effect a * (Q v).effect b) (state (marked L)) = 0
    rw [(hComm e v a b).eq]
    change (Q v).effect b ((P e).effect a (state (marked L))) = 0
    rw [ha, hz, map_zero]


end
end HaltingLCS.NativeGroupCommuting
