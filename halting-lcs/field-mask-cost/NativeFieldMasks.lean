import Papers.LowTotalDegree.TupleNativeBinaryModulus
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import Mathlib.Tactic

/-! Native finite-field setup and field-vector mask tables used by the
Halting-LCS §§3–4 constructions. The field target is unary because it is
a proved polynomially bounded public layout quantity; output coefficients
are binary little-endian words. -/

namespace HaltingLCS.NativeFieldMasks

open Papers.LowTotalDegree.Tuple
open Turing.MultiTapeTM ComputableInPolyTime
open Polynomial

def fieldWidth (target : ℕ) : ℕ := Nat.clog 2 (max 2 target)

def fieldOrder (target : ℕ) : ℕ := 2 ^ fieldWidth target

theorem fieldWidth_pos (target : ℕ) : 0 < fieldWidth target :=
  Nat.clog_pos (by decide) (lt_of_lt_of_le (by decide : 1 < 2) (le_max_left _ _))

theorem target_le_order (target : ℕ) : max 2 target ≤ fieldOrder target :=
  Nat.le_pow_clog (by decide) _

theorem order_lt_double (target : ℕ) : fieldOrder target < 2 * max 2 target := by
  have hp : 2 ^ (fieldWidth target).pred < max 2 target :=
    Nat.pow_pred_clog_lt_self 2 (lt_of_lt_of_le (by decide : 1 < 2) (le_max_left 2 target))
  have hw : (fieldWidth target).pred + 1 = fieldWidth target :=
    Nat.succ_pred_eq_of_pos (fieldWidth_pos target)
  calc
    fieldOrder target = 2 ^ ((fieldWidth target).pred + 1) := congrArg (2 ^ ·) hw.symm
    _ = 2 ^ (fieldWidth target).pred * 2 := Nat.pow_succ 2 _
    _ < max 2 target * 2 := Nat.mul_lt_mul_of_pos_right hp (by decide)
    _ = 2 * max 2 target := Nat.mul_comm _ _

theorem order_le_public_budget (target : ℕ) :
    fieldOrder target ≤ nativeLayoutFieldBudget target := by
  have h := order_lt_double target
  unfold nativeLayoutFieldBudget
  omega

theorem fieldWidth_polytime : ComputableInPolyTime fieldWidth encUnary encUnary := by
  have hm : ComputableInPolyTime (fun n : ℕ => max 2 n) encUnary encUnary :=
    unary_max.comp ((const 2).prod id')
  exact binary_clog_two.comp (unary_to_binary.comp hm)

/-- Concrete output: degree, first irreducible binary monic modulus,
and the full coefficient alphabet in the original bit order. -/
def fieldSetup (target : ℕ) : ℕ × Option (List Bool) × List (List Bool) :=
  let e := fieldWidth target
  (e, nativeSearchModulus (target, e), nativeBoundedEnumeration (target, e))

def fieldSetupEncoding : (ℕ × Option (List Bool) × List (List Bool)) ↪ List Bool :=
  encPair encUnary (encPair (encOption encBits) (encList encBits))

theorem fieldSetup_polytime :
    ComputableInPolyTime fieldSetup encUnary fieldSetupEncoding := by
  have hi : ComputableInPolyTime (fun t => (t, fieldWidth t)) encUnary nativeEnumerationEncoding :=
    id'.prod fieldWidth_polytime
  exact fieldWidth_polytime.prod
    ((nativeSearchModulus_polytime.comp hi).prod (nativeBoundedEnumeration_polytime.comp hi))

theorem fieldSetup_alphabet_exact (target : ℕ) :
    (fieldSetup target).2.2 = Cslib.BitString.enumList (fieldWidth target) := by
  change Cslib.BitString.enumList (nativeBoundedWidth (target, fieldWidth target)) = _
  rw [nativeBoundedWidth_exact (order_le_public_budget target)]

theorem fieldSetup_modulus_exact (target : ℕ) :
    (fieldSetup target).2.1 =
      (searchBinaryModulus (fieldWidth target)).map residueBoolWord := by
  change nativeSearchModulus (target, fieldWidth target) = _
  rw [nativeSearchModulus_counted (order_le_public_budget target), chargedSearchModulus_exact]

private theorem irreducible_monic_exists {k : ℕ} (hk : 0 < k) :
    ∃ p : Polynomial (ZMod 2), p.Monic ∧ Irreducible p ∧ p.natDegree = k := by
  let P := Field.powerBasisOfFiniteOfSeparable (ZMod 2) (GaloisField 2 k)
  have hDim : P.dim = k := by
    calc
      P.dim = Fintype.card (Fin P.dim) := (Fintype.card_fin _).symm
      _ = Module.finrank (ZMod 2) (GaloisField 2 k) :=
        (Module.finrank_eq_card_basis P.basis).symm
      _ = k := GaloisField.finrank 2 (Nat.ne_of_gt hk)
  exact ⟨_, minpoly.monic P.isIntegral_gen, minpoly.irreducible P.isIntegral_gen,
    P.natDegree_minpoly.trans hDim⟩

/-- Adapt the older completeness proof from its one public exponent to
every positive binary field width. -/
theorem searchModulus_complete_any {k : ℕ} (hk : 0 < k) :
    ∃ v, searchBinaryModulus k = some v := by
  obtain ⟨p, hm, hi, hd⟩ := irreducible_monic_exists hk
  cases hh : searchBinaryModulus k with
  | some v => exact ⟨v, rfl⟩
  | none =>
    let w : Vector (ZMod 2) k := Vector.ofFn fun j => p.coeff j
    have hw : (w.push (1 : ZMod 2)).get (Fin.last k) = 1 := Vector.getElem_push_eq
    have hP : polynomialFromWire (w.push 1).get = p := by
      rw [polynomialFromWire_push_one]
      have he : w.get = fun j : Fin k => p.coeff j := by
        funext j
        change (Vector.ofFn (fun j : Fin k => p.coeff j.val))[j.val] = _
        exact Vector.getElem_ofFn j.isLt
      rw [he, ← hd]
      exact monicBinaryCandidate_surjective hm
    have hmem : w.push 1 ∈ (binaryTailVectors k).map (fun t => t.push 1) :=
      List.mem_map.mpr ⟨w, binaryTailVectors_complete k w, rfl⟩
    have hn := (List.find?_eq_none.mp hh) _ hmem
    have hr := (checkBinaryModulus_exact hk _ hw).mpr (hP.symm ▸ hi)
    exact (hn hr).elim

theorem fieldSetup_correct (target : ℕ) :
    ∃ v : Vector (ZMod 2) (fieldWidth target + 1),
      (fieldSetup target).2.1 = some (residueBoolWord v) ∧
      (polynomialFromWire v.get).Monic ∧ Irreducible (polynomialFromWire v.get) ∧
      (polynomialFromWire v.get).natDegree = fieldWidth target := by
  obtain ⟨v, hv⟩ := searchModulus_complete_any (fieldWidth_pos target)
  exact ⟨v, by simp [fieldSetup_modulus_exact, hv],
    searchBinaryModulus_sound (fieldWidth_pos target) hv⟩

end HaltingLCS.NativeFieldMasks

#print axioms HaltingLCS.NativeFieldMasks.fieldSetup_polytime
#print axioms HaltingLCS.NativeFieldMasks.fieldSetup_alphabet_exact
#print axioms HaltingLCS.NativeFieldMasks.fieldSetup_correct
