module

public import Papers.LowTotalDegree.BCSHalting.NonhyperlinearJoint
public import Papers.LowTotalDegree.BCSHalting.NonhyperlinearPresentedRows
import Mathlib.Tactic

/-! The exact ordinary solution group gives a perfect commuting strategy
for the same positive ordered rational wire questions, without changing
the incidence distribution or pooling different visible rows. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.NonhyperlinearCommutingWire

open NonhyperlinearRegular NonhyperlinearMeasurements NonhyperlinearJoint
open NonhyperlinearWireGroup NonhyperlinearPresentedRows NumericWireCode VerifierWireFormat
open QuantumParallelRepetition (Game)
open ThreeVariableVerifierCore SampledComparisonGame
open scoped BigOperators

variable {V : Type} [Fintype V] [Encodable V]

omit [Fintype V] in
private theorem weight_support (L : List RowCode) (e : Equation V) (v : V)
    (h : 0 < wireWeight (L.map realize) (encodeEquation e) (Encodable.encode v)) :
    ∃ r ∈ L, (∀ j, (realize r).atSlot j = Encodable.encode (e.1 j)) ∧
      (realize r).rhs = e.2 ∧ ∃ i, e.1 i = v := by
  classical
  have he : ∃ r ∈ L.map realize, r.key = encodeEquation e ∧
      ∃ i, r.atSlot i = Encodable.encode v := by
    by_contra! hN
    unfold wireWeight at h
    have hmap : (L.map realize).map (fun (r : WireRow) => ∑ i : Fin 3,
        if r.key = encodeEquation e ∧ r.atSlot i = Encodable.encode v then r.mass / 3 else 0) =
          (L.map realize).map (fun _ => (0 : ℚ)) := by
      apply List.map_congr_left
      intro r hr
      apply Finset.sum_eq_zero
      intro i _
      exact ite_eq_right fun hi => hN r hr hi.1 i hi.2
    rw [hmap] at h
    simp only [List.map_const', List.sum_replicate, nsmul_zero, lt_self_iff_false] at h
  obtain ⟨_, hr, hk, i, hi⟩ := he
  obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hr
  have hh (j : Fin 3) : (realize r).atSlot j = Encodable.encode (e.1 j) := by
    fin_cases j
    · exact congrArg Prod.fst hk
    · exact congrArg (fun a => a.2.1) hk
    · exact congrArg (fun a => a.2.2.1) hk
  exact ⟨r, hr', hh, congrArg (fun a => a.2.2.2) hk, i,
    Encodable.encode_injective ((hh i).symm.trans hi)⟩

section LocalOperators

variable {G : Type} [Group G]

def leftVar (g : G) : Op G := by
  classical
  exact if g * g = 1 then left g else 1
def rightVar (g : G) : Op G := by
  classical
  exact if g * g = 1 then right g else 1

theorem leftVar_star (g : G) : star (leftVar g) = leftVar g := by
  unfold leftVar
  split_ifs with h
  · rw [left_star, inv_eq_of_mul_eq_one_right h]
  · exact star_one _

theorem rightVar_star (g : G) : star (rightVar g) = rightVar g := by
  unfold rightVar
  split_ifs with h
  · rw [right_star, inv_eq_of_mul_eq_one_right h]
  · exact star_one _

theorem leftVar_square (g : G) : leftVar g * leftVar g = 1 := by
  unfold leftVar
  split_ifs with h
  · rw [← left_mul, h, left_one]
  · exact one_mul _

theorem rightVar_square (g : G) : rightVar g * rightVar g = 1 := by
  unfold rightVar
  split_ifs with h
  · rw [← right_mul, h, right_one]
  · exact one_mul _

theorem leftVar_rightVar_commute (g h : G) : Commute (leftVar g) (rightVar h) := by
  unfold leftVar rightVar
  split_ifs
  · exact left_right_commute g h
  · exact Commute.one_right _
  · exact Commute.one_left _
  · exact Commute.one_left _

end LocalOperators

private theorem perfectFromWire (L : List RowCode) (hJ : marked L ≠ 1)
    (game : Game (Equation V) V Answer Bool)
    (hWeight : ∀ e v, (wireWeight (L.map realize) (encodeEquation e) (Encodable.encode v) : ℝ) =
      game.questionWeight e v)
    (hAccept : ∀ e v a b, game.predicate e v a b = accept e v a b) :
    ∃ S : Strategy (Equation V) V Answer Bool (SolutionGroup L), winProbability game S = 1 := by
  classical
  let Z := SolutionGroup L
  let f (v : V) : Z := value L (some (Encodable.encode v))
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
  let S : Strategy (Equation V) V Answer Bool Z :=
    ⟨state (marked L), state_norm hJ, P, Q, hComm⟩
  refine ⟨S, winsPerfect game S ?_⟩
  intro e v a b hxy hBad
  have hxy' : 0 < wireWeight (L.map realize) (encodeEquation e) (Encodable.encode v) := by
    exact_mod_cast ((hWeight e v).symm ▸ hxy)
  obtain ⟨r, hr, hSlots, hRhs, i, hi⟩ := weight_support L e v hxy'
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
      exact Bool.false_ne_true (hBad.symm.trans ((hAccept e v a b).trans hh))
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

theorem perfect_of_wire_law (L : List RowCode) (hJ : marked L ≠ 1)
    (game : Game (Equation V) V Answer Bool)
    (hWeight : ∀ e v, (wireWeight (L.map realize) (encodeEquation e) (Encodable.encode v) : ℝ) =
      game.questionWeight e v)
    (hAccept : ∀ e v a b, game.predicate e v a b = accept e v a b) :
    ∃ S : Strategy (Equation V) V Answer Bool (SolutionGroup L), winProbability game S = 1 :=
  perfectFromWire L hJ game hWeight hAccept

end Papers.LowTotalDegree.BCSHalting.NonhyperlinearCommutingWire
