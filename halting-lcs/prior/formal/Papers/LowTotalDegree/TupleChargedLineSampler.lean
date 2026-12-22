module

public import Papers.LowTotalDegree.TupleSearchedConditionalScheduler
public import Papers.LowTotalDegree.TupleSearchedVerifierCost
import Mathlib.Tactic

/-! Charged evaluation of the nontrivial field-arithmetic stage of the exact
question scheduler. Projections, source-sampler computation, and bit indexing
are not charged as field arithmetic. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset

variable {F : Type} [Field F] [DecidableEq F] {h : ℕ}

local notation "Pt" => Fin h → F

variable (ev : FieldCheckExpr F → F × ℕ) (e : ℕ)

/-- Compute the shared normalization once and materialize all representative
coordinates. The zero branch requires no multiplication or division. -/
def chargedLineRepresentative (v z : Pt) : Pt × ℕ :=
  if hv : v = 0 then (0, h * e)
  else
    let j := firstPivot v hv
    let a := ev (.div (.input (z j)) (.input (v j)))
    let r := Vector.ofFn (fun i : Fin h =>
      ev (.sub (.input (z i)) (.mul (.input a.1) (.input (v i)))))
    (fun i => (r.get i).1, a.2 + (∑ i : Fin h, (r.get i).2) + 2 * h * e)

theorem chargedLineRepresentative_exact [Algebra (ZMod 2) F]
    (hev : ∀ x, (ev x).1 = x.eval) (v z : Pt) :
    (chargedLineRepresentative ev e v z).1 = conditionalRepresentative v z := by
  rw [conditionalRepresentative_apply]
  unfold chargedLineRepresentative
  by_cases hv : v = 0
  · rw [dite_eq_left hv, dite_eq_left hv]
  · rw [dite_eq_right hv, dite_eq_right hv]
    funext i
    let j := firstPivot v hv
    let a := ev (.div (.input (z j)) (.input (v j)))
    let f (i : Fin h) := ev (.sub (.input (z i)) (.mul (.input a.1) (.input (v i))))
    change ((Vector.ofFn f).get i).1 = representativeLinear v j z i
    have hi : (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt
    rw [hi]
    simp only [f, a, hev, FieldCheckExpr.eval, representativeLinear_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]

theorem chargedLineRepresentative_cost {C : ℕ} (hev : ∀ x, (ev x).2 ≤ x.cost * C) (v z : Pt) :
    (chargedLineRepresentative ev e v z).2 ≤ (1 + 2 * h) * C + 2 * h * e := by
  unfold chargedLineRepresentative
  by_cases hv : v = 0
  · rw [dite_eq_left hv]
    exact (show h * e ≤ 2 * h * e by nlinarith).trans (Nat.le_add_left _ _)
  · rw [dite_eq_right hv]
    let j := firstPivot v hv
    let a := ev (.div (.input (z j)) (.input (v j)))
    let f (i : Fin h) := ev (.sub (.input (z i)) (.mul (.input a.1) (.input (v i))))
    let r := Vector.ofFn f
    have ha : a.2 ≤ C := by
      simpa [a, FieldCheckExpr.cost] using hev (.div (.input (z j)) (.input (v j)))
    have hf (i : Fin h) : (f i).2 ≤ 2 * C := by
      simpa [f, FieldCheckExpr.cost] using
        hev (.sub (.input (z i)) (.mul (.input a.1) (.input (v i))))
    have hr (i : Fin h) : (r.get i).2 ≤ 2 * C := by
      have hi : r.get i = f i := Vector.getElem_ofFn i.isLt
      rw [hi]
      exact hf i
    change a.2 + (∑ i : Fin h, (r.get i).2) + 2 * h * e ≤ _
    calc
      _ ≤ C + (∑ _i : Fin h, 2 * C) + 2 * h * e :=
        Nat.add_le_add_right (Nat.add_le_add ha (sum_le_sum fun i _ => hr i)) _
      _ = _ := by simp; ring

/-- A charged implementation of the actual pair of line stages with the
searched field's coefficient wires, including the zero-direction case. -/
theorem searchedChargedLineRun (n s : ℕ) (hs : s ≤ n)
    (modulus : Vector (ZMod 2) (fieldExponent n s + 1))
    (hv : searchBinaryModulus (fieldExponent n s) = some modulus)
    (w : BinaryWord ((Fin n × Fin (fieldExponent n s)) ⊕ (Fin n × Fin (fieldExponent n s)))) :
    letI := searchedExecutableBinaryField n s modulus hv
    letI := searchedBinaryCharacteristic n s modulus hv
    letI := ZMod.algebra (BinaryVerifierSymbol n s) 2
    let e := searchedBinaryLinear n s modulus hv
    let p := pointBitLinear (J := Fin n) e
    let v := p.symm (w ∘ Sum.inl)
    let z := p.symm (w ∘ Sum.inr)
    let r := chargedLineRepresentative (chargedFieldExpr modulus) (fieldExponent n s) v z
    (lineStages e).run w = (v, r.1) ∧
    r.2 ≤ (1 + 2 * n) * (33 * (25600 * (n + 1))^3) + 2 * n * fieldExponent n s := by
  let _ := searchedExecutableBinaryField n s modulus hv
  let _ := searchedBinaryCharacteristic n s modulus hv
  let _ := ZMod.algebra (BinaryVerifierSymbol n s) 2
  constructor
  · rw [run_lineStages,
      chargedLineRepresentative_exact _ _ (searchedFieldExpr_exact n s modulus hv)]
  · exact (chargedLineRepresentative_cost _ _ (chargedFieldExpr_cost modulus) _ _).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (chosenFieldOpCharge_cubic hs)) _)

end Papers.LowTotalDegree.Tuple
