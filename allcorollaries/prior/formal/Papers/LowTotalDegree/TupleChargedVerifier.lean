module

public import Papers.LowTotalDegree.TupleBinaryOperationCost
public import Papers.LowTotalDegree.TupleSearchedBinaryVerifier
import Mathlib.Tactic

/-! The charged arithmetic backend is tied to the actual Boolean checker.
The source circuit and sampled questions are supplied as inputs. Costs do not
count construction of the source circuit or simulate a Turing machine. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset MvPolynomial Cslib.BitString

variable {F J : Type} [Field F] [DecidableEq F] {h d s : ℕ}

local notation "Pt" => Fin h → F
local notation "Sym" => AnswerIndex h → F

/-- The gate expression uses the executable eight-row order, not a
noncomputably chosen enumeration. -/
def executableGateExpr (G : CircuitCheck J s) (z : J → F) (j : Fin s) : FieldCheckExpr F :=
  .addFin 8 fun r =>
    .mul (.input (bitVal F (decide (gateBits r 2 = G.gate j (gateBits r 0) (gateBits r 1)))))
      (.mulFin 3 fun k => if gateBits r k then .input (z (G.wire j k))
        else .sub (.input 1) (.input (z (G.wire j k))))

omit [DecidableEq F] in
theorem executableGateExpr_eval (G : CircuitCheck (Fin h) s) (z : Pt) (j : Fin s) :
    (executableGateExpr G z j).eval = gateFieldValue G z j := by
  simp only [executableGateExpr, FieldCheckExpr.eval_addFin, FieldCheckExpr.eval,
    FieldCheckExpr.eval_mulFin, gateFieldValue]
  refine sum_congr rfl fun r _ => congrArg (_ * ·) (prod_congr rfl fun k _ => ?_)
  split <;> rfl

omit [DecidableEq F] in
theorem executableGateExpr_cost (G : CircuitCheck J s) (z : J → F) (j : Fin s) :
    (executableGateExpr G z j).cost ≤ 64 := by
  unfold executableGateExpr
  apply FieldCheckExpr.cost_addFin 8 _ 7
  intro r
  have h := FieldCheckExpr.cost_mulFin (F := F) 3
    (fun k => if gateBits r k then .input (z (G.wire j k))
      else .sub (.input 1) (.input (z (G.wire j k)))) 1
    (fun k => by split <;> simp [FieldCheckExpr.cost])
  simp only [FieldCheckExpr.cost]
  omega

def executableIdentityLeftExpr (L : FiveLayout (Fin h)) (G : CircuitCheck (Fin h) s)
    (z : Pt) (a : Sym) : FieldCheckExpr F :=
  .mul (.mul (.input (z G.output)) (.mulFin s (executableGateExpr G z)))
    (.mulFin 5 (fun i => .sub (.input (a (Sum.inl i))) (.input (z (L.literal i)))))

omit [DecidableEq F] in
theorem executableIdentityLeftExpr_eval (L : FiveLayout (Fin h)) (G : CircuitCheck (Fin h) s)
    (z : Pt) (a : Sym) :
    (executableIdentityLeftExpr L G z a).eval =
      z G.output * (∏ j, gateFieldValue G z j) * (∏ i, (a (Sum.inl i) - z (L.literal i))) := by
  simp only [executableIdentityLeftExpr, FieldCheckExpr.eval, FieldCheckExpr.eval_mulFin,
    executableGateExpr_eval]

omit [DecidableEq F] in
theorem executableIdentityExpr_cost (L : FiveLayout (Fin h)) (G : CircuitCheck (Fin h) s)
    (z : Pt) (a : Sym) :
    (executableIdentityLeftExpr L G z a).cost + (identityRightExpr z a).cost ≤
      65 * s + 4 * h + 12 := by
  have h₁ := FieldCheckExpr.cost_mulFin s (executableGateExpr G z) 64 (executableGateExpr_cost G z)
  have h₂ := FieldCheckExpr.cost_mulFin (F := F) 5
    (fun i => .sub (.input (a (Sum.inl i))) (.input (z (L.literal i)))) 1 (fun _ => rfl.le)
  have h₃ := FieldCheckExpr.cost_addFin (F := F) h
    (fun j => .mul (.mul (.input (a (Sum.inr j))) (.input (z j)))
      (.sub (.input 1) (.input (z j)))) 3 (fun _ => rfl.le)
  simp only [executableIdentityLeftExpr, identityRightExpr, FieldCheckExpr.cost]
  omega

/-- Each line component is visited exactly once, in an executable order. -/
def answerIndexList (h : ℕ) : List (AnswerIndex h) :=
  (List.finRange 5).map Sum.inl ++ (List.finRange h).map Sum.inr

theorem answerIndexList_complete (i : AnswerIndex h) : i ∈ answerIndexList h := by
  cases i <;> simp [answerIndexList]

theorem answerIndexList_length (h : ℕ) : (answerIndexList h).length = h + 5 := by
  simp [answerIndexList, Nat.add_comm]

variable (ev : FieldCheckExpr F → F × ℕ) (e : ℕ)

/-- Evaluate the same factored Boolean identity. Charge coefficient
comparisons and the eight one-bit table comparisons at each gate. -/
def chargedIdentityCheck (L : FiveLayout (Fin h)) (G : CircuitCheck (Fin h) s)
    (z : Pt) (b : Sym) : Bool × ℕ :=
  let a := ev (executableIdentityLeftExpr L G z b)
  let c := ev (identityRightExpr z b)
  (decide (a.1 = c.1), a.2 + c.2 + (e + 8 * s))

theorem chargedIdentityCheck_exact (hev : ∀ x, (ev x).1 = x.eval)
    (L : FiveLayout (Fin h)) (G : CircuitCheck (Fin h) s) (z : Pt) (b : Sym) :
    (chargedIdentityCheck ev e L G z b).1 = identityWireCheck L G z b := by
  simp only [chargedIdentityCheck, identityWireCheck, hev, executableIdentityLeftExpr_eval,
    identityRightExpr, FieldCheckExpr.eval_addFin, FieldCheckExpr.eval]

theorem chargedIdentityCheck_cost {C : ℕ} (hev : ∀ x, (ev x).2 ≤ x.cost * C)
    (L : FiveLayout (Fin h)) (G : CircuitCheck (Fin h) s) (z : Pt) (b : Sym) :
    (chargedIdentityCheck ev e L G z b).2 ≤ (65 * s + 4 * h + 12) * C + (e + 8 * s) := by
  unfold chargedIdentityCheck
  dsimp only
  calc
    _ ≤ ((executableIdentityLeftExpr L G z b).cost * C +
        (identityRightExpr z b).cost * C) + (e + 8 * s) :=
      Nat.add_le_add_right (Nat.add_le_add (hev _) (hev _)) _
    _ = ((executableIdentityLeftExpr L G z b).cost +
        (identityRightExpr z b).cost) * C + (e + 8 * s) := by ring
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_right _ (executableIdentityExpr_cost _ _ _ _)) _

/-- In the nonzero line case compute the hidden scalar once, then charge
Horner evaluation and an e-bit equality for each visited component.
The extra 2he counts field-bit comparisons in zero and pivot scans. -/
def chargedLineComparison (z v : Pt) (hv : v ≠ 0)
    (a : AnswerIndex h → Fin (d + 1) → F) (b : Sym) : Bool × ℕ :=
  let j := firstPivot v hv
  let x := ev (.div (.input (z j)) (.input (v j)))
  let rows := countedAll (fun i =>
    let p := ev (wireHorner x.1 (d + 1) (a i))
    (decide (p.1 = b i), p.2 + e)) (answerIndexList h)
  (rows.1, x.2 + rows.2 + 2 * h * e)

theorem chargedLineComparison_exact (hev : ∀ x, (ev x).1 = x.eval)
    (z v : Pt) (hv : v ≠ 0) (a : AnswerIndex h → Fin (d + 1) → F) (b : Sym) :
    (chargedLineComparison ev e z v hv a b).1 = true ↔
      ∀ i, (wireHorner (z (firstPivot v hv) / v (firstPivot v hv)) (d + 1) (a i)).eval = b i := by
  simp only [chargedLineComparison, countedAll_exact, List.all_eq_true, hev,
    FieldCheckExpr.eval, decide_eq_true_eq]
  exact ⟨fun hp i => hp i (answerIndexList_complete i), fun hp i _ => hp i⟩

theorem chargedLineComparison_cost {C : ℕ} (hev : ∀ x, (ev x).2 ≤ x.cost * C)
    (z v : Pt) (hv : v ≠ 0) (a : AnswerIndex h → Fin (d + 1) → F) (b : Sym) :
    (chargedLineComparison ev e z v hv a b).2 ≤
      (1 + (h + 5) * (2 * (d + 1))) * C + (3 * h + 5) * e := by
  let j := firstPivot v hv
  let x : FieldCheckExpr F := .div (.input (z j)) (.input (v j))
  let t (i : AnswerIndex h) :=
    let p := ev (wireHorner (ev x).1 (d + 1) (a i))
    (decide (p.1 = b i), p.2 + e)
  have ht (i : AnswerIndex h) : (t i).2 ≤ (2 * (d + 1)) * C + e := by
    have hh := hev (wireHorner (ev x).1 (d + 1) (a i))
    rw [wireHorner_cost] at hh
    exact Nat.add_le_add_right hh _
  have hrows : (countedAll t (answerIndexList h)).2 ≤ (h + 5) * ((2 * (d + 1)) * C + e) := by
    rw [← answerIndexList_length h]
    exact (countedAll_cost _ _).trans (list_sum_map_le _ _ _ fun i _ => ht i)
  change (ev x).2 + (countedAll t (answerIndexList h)).2 + 2 * h * e ≤ _
  have hx : (ev x).2 ≤ C := by
    simpa only [x, FieldCheckExpr.cost, Nat.zero_add, one_mul] using hev x
  calc
    _ ≤ C + (h + 5) * ((2 * (d + 1)) * C + e) + 2 * h * e :=
      Nat.add_le_add_right (Nat.add_le_add hx hrows) _
    _ = _ := by ring

/-- All eight tags keep the exact Boolean semantics, including a legal zero
direction line reply, prediction tags, dummy replies, and malformed tags. -/
def chargedComparison (z v : Pt) (t : Fin 8) (a : FiveAnswer F h d) (b : Sym) : Bool × ℕ :=
  if ht : t = 0 then
    match a with
    | .line c => if hv : v = 0 then (true, h * e)
      else chargedLineComparison ev e z v hv c b
    | _ => (false, 0)
  else if hl : t.val ≤ 5 then
    let i : Fin 5 := ⟨t.val - 1, by
      have hn : t.val ≠ 0 := fun he => ht (Fin.ext he)
      omega⟩
    match a with
    | .predict x => (decide (x = b (Sum.inl i)), e)
    | _ => (false, 0)
  else
    match a with
    | .dummy => (true, 0)
    | _ => (false, 0)

theorem chargedComparison_exact (hev : ∀ x, (ev x).1 = x.eval)
    (z v : Pt) (t : Fin 8) (a : FiveAnswer F h d) (b : Sym) :
    (chargedComparison ev e z v t a b).1 = comparisonWireCheck z v t a b := by
  by_cases ht : t = 0
  · by_cases hv : v = 0
    · cases a <;> simp [chargedComparison, comparisonWireCheck, ht, hv]
    · cases a with
      | line a =>
        simp only [chargedComparison, comparisonWireCheck, dite_eq_left ht, dite_eq_right hv]
        exact Bool.eq_iff_iff.mpr ((chargedLineComparison_exact ev e hev z v hv a b).trans
          (Iff.of_eq decide_eq_true_eq).symm)
      | predict | dummy => simp [chargedComparison, comparisonWireCheck, ht]
  · by_cases hl : t.val ≤ 5 <;> cases a <;> simp [chargedComparison, comparisonWireCheck, ht, hl]

theorem chargedComparison_cost {C : ℕ} (hev : ∀ x, (ev x).2 ≤ x.cost * C)
    (z v : Pt) (t : Fin 8) (a : FiveAnswer F h d) (b : Sym) :
    (chargedComparison ev e z v t a b).2 ≤
      (1 + (h + 5) * (2 * (d + 1))) * C + (3 * h + 5) * e := by
  have hh : h * e ≤ (3 * h + 5) * e := Nat.mul_le_mul_right _ (by omega)
  have he : e ≤ (3 * h + 5) * e := by
    simpa only [one_mul] using Nat.mul_le_mul_right e (show 1 ≤ 3 * h + 5 by omega)
  unfold chargedComparison
  split
  · cases a with
    | line a =>
      by_cases hv : v = 0
      · simp only [dite_eq_left hv]
        exact hh.trans (Nat.le_add_left _ _)
      · simp only [dite_eq_right hv]
        exact chargedLineComparison_cost ev e hev z v hv a b
    | predict | dummy => exact Nat.zero_le _
  · split
    · cases a with
      | predict => exact he.trans (Nat.le_add_left _ _)
      | line | dummy => exact Nat.zero_le _
    · cases a <;> exact Nat.zero_le _

/-- The identity must hold on every tag; the arithmetic backend is shared
with the independently executable Boolean checker. -/
def chargedFiveCore (L : FiveLayout (Fin h)) (G : CircuitCheck (Fin h) s)
    (z v : Pt) (t : Fin 8) (a : FiveAnswer F h (4 * h)) (b : Sym) : Bool × ℕ :=
  let p := chargedIdentityCheck ev e L G z b
  let q := chargedComparison ev e z v t a b
  (p.1 && q.1, p.2 + q.2)

theorem chargedFiveCore_exact (hev : ∀ x, (ev x).1 = x.eval)
    (L : FiveLayout (Fin h)) (G : CircuitCheck (Fin h) s)
    (z v : Pt) (t : Fin 8) (a : FiveAnswer F h (4 * h)) (b : Sym) :
    (chargedFiveCore ev e L G z v t a b).1 =
      fiveWireVerifier L (fun _ : Unit => G) () z v t a b := by
  simp only [chargedFiveCore, fiveWireVerifier, chargedIdentityCheck_exact ev e hev,
    chargedComparison_exact ev e hev]

theorem chargedFiveCore_cost {C : ℕ} (hev : ∀ x, (ev x).2 ≤ x.cost * C)
    (L : FiveLayout (Fin h)) (G : CircuitCheck (Fin h) s)
    (z v : Pt) (t : Fin 8) (a : FiveAnswer F h (4 * h)) (b : Sym) :
    (chargedFiveCore ev e L G z v t a b).2 ≤
      verifierFieldOps h s * C + (3 * h + 6) * e + 8 * s := by
  have hi := chargedIdentityCheck_cost ev e hev L G z b
  have hc := chargedComparison_cost ev e hev z v t a b
  apply (Nat.add_le_add hi hc).trans
  unfold verifierFieldOps answerWireSymbols
  ring_nf
  rfl

end Papers.LowTotalDegree.Tuple
