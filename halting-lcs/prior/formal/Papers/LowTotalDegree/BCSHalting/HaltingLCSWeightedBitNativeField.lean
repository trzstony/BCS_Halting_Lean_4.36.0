module

public import Papers.LowTotalDegree.BCSHalting.HaltingLCSWeightedBitResources
public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeLayout
public import Papers.LowTotalDegree.TupleNativeBinaryModulus
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import Mathlib.Tactic

/-! Executable field-selection slice of the weighted CVY construction.
The input size convention is unary k, corresponding to the supplied k
coordinate weights. This does not enumerate the tests or their maps. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.CVY.Weighted.NativeField

set_option exponentiation.threshold 1024

open Turing.MultiTapeTM
open Polynomial

theorem paddedCount_polytime : ComputableInPolyTime bitPaddedCount encUnary encUnary :=
  ComputableInPolyTime.unary_max' (.const 16) .id'

theorem gridSide_polytime : ComputableInPolyTime bitGridSide encUnary encUnary :=
  ProjectionPCPFieldBitNativeLayout.base_polytime.comp paddedCount_polytime

theorem outerDim_polytime : ComputableInPolyTime bitOuterDim encUnary encUnary :=
  ProjectionPCPFieldBitNativeLayout.outerDim_polytime.comp paddedCount_polytime

theorem outerDegree_polytime : ComputableInPolyTime bitOuterDegree encUnary encUnary :=
  ProjectionPCPFieldBitNativeLayout.outerDegree_polytime.comp paddedCount_polytime

theorem innerDim_polytime : ComputableInPolyTime bitInnerDim encUnary encUnary := by
  unfold bitInnerDim bitLiftWidth
  exact (ComputableInPolyTime.unary_clog_const 2).comp
    (ComputableInPolyTime.unary_add' outerDegree_polytime (.const 1))

theorem testDegree_polytime : ComputableInPolyTime bitOuterTestDegree encUnary encNat := by
  change ComputableInPolyTime (fun k => bitInnerDim k * 2 ^ (bitInnerDim k - 1)) encUnary encNat
  exact ComputableInPolyTime.binary_mul.comp
    ((ComputableInPolyTime.unary_to_binary.comp innerDim_polytime).prod
      (ComputableInPolyTime.binary_two_pow.comp
        (ComputableInPolyTime.unary_sub' innerDim_polytime (.const 1))))

private theorem binary_max {T : Type} {enc : T ↪ List Bool} {a b : T → ℕ}
    (ha : ComputableInPolyTime a enc encNat) (hb : ComputableInPolyTime b enc encNat) :
    ComputableInPolyTime (fun x => max (a x) (b x)) enc encNat := by
  have h := (ComputableInPolyTime.binary_lt' ha hb).ite hb ha
  refine h.of_enc_eq (fun x => ?_)
  by_cases hx : a x < b x
  · simp [hx, max_eq_right hx.le]
  · simp [hx, max_eq_left (le_of_not_gt hx)]

def request (k : ℕ) : ℕ :=
  max (bitGridSide k)
    (8 * (bitOuterDim k + bitInnerDim k + 1) * (bitOuterTestDegree k + 1) ^ 2)

theorem request_eq (k : ℕ) : request k = bitFieldTarget (manuscriptFactor k) k :=
  (manuscript_target k).symm

theorem request_polytime : ComputableInPolyTime request encUnary encNat := by
  have hb := ComputableInPolyTime.binary_add' testDegree_polytime (.const 1)
  have hbs := ComputableInPolyTime.binary_mul.comp (hb.prod hb)
  have hc := ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' outerDim_polytime innerDim_polytime) (.const 1))
  have hr := ComputableInPolyTime.binary_mul.comp
    ((ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 8).prod hc)).prod hbs)
  refine (binary_max (ComputableInPolyTime.unary_to_binary.comp gridSide_polytime) hr).of_enc_eq
    (fun k => ?_)
  apply congrArg encNat
  simp only [request, pow_two, Function.comp_apply]

def width (k : ℕ) : ℕ := (request k - 1).size

theorem width_eq (k : ℕ) : width k = bitFieldExponent (manuscriptFactor k) k := by
  have hn : 0 < request k := by
    exact (lt_of_lt_of_le (by decide : 0 < 4) (bitGridSide_ge_four k)).trans_le (le_max_left _ _)
  have hclog : Nat.clog 2 (request k) = (request k - 1).size := by
    have hmin := Nat.le_pow_clog (by decide : 1 < 2) (request k)
    have hsize := Nat.lt_size_self (request k - 1)
    exact le_antisymm (Nat.clog_le_of_le_pow (by omega)) (Nat.size_le.mpr (by omega))
  rw [width, ← hclog, request_eq, bitFieldExponent]

theorem width_polytime : ComputableInPolyTime width encUnary encUnary :=
  ComputableInPolyTime.binary_size.comp
    (ComputableInPolyTime.binary_sub' request_polytime (.const 1))

def budget (k : ℕ) : ℕ := (2 * bitPaddedCount k) ^ 792

theorem budget_polytime : ComputableInPolyTime budget encUnary encUnary :=
  (ComputableInPolyTime.unary_pow 792).comp
    (ComputableInPolyTime.unary_mul' (.const 2) paddedCount_polytime)

theorem enumeration_bound (k : ℕ) : 2 ^ width k ≤ Tuple.nativeLayoutFieldBudget (budget k) := by
  have h := (manuscript_log_products k).2
  have hw : bitFieldExponent (manuscriptFactor k) k ≤ 792 * bitGridSide k := by
    refine le_trans ?_ h
    exact Nat.le_mul_of_pos_left _ (by omega)
  calc
    _ ≤ (2 ^ bitGridSide k) ^ 792 := by
      rw [width_eq, ← pow_mul, mul_comm (bitGridSide k)]
      exact Nat.pow_le_pow_right (by decide) hw
    _ ≤ budget k := Nat.pow_le_pow_left (cvyTwoPowGridSide_le k) 792
    _ ≤ _ := by unfold Tuple.nativeLayoutFieldBudget; omega

def modulus (k : ℕ) : Option (List Bool) :=
  Tuple.nativeSearchModulus (budget k, width k)

theorem modulus_polytime : ComputableInPolyTime modulus encUnary (encOption encBits) :=
  Tuple.nativeSearchModulus_polytime.comp (budget_polytime.prod width_polytime)

theorem modulus_exact (k : ℕ) :
    modulus k = (Tuple.searchBinaryModulus (width k)).map Tuple.residueBoolWord := by
  rw [modulus, Tuple.nativeSearchModulus_counted (enumeration_bound k),
    Tuple.chargedSearchModulus_exact]

/-- Concrete field-coordinate words, in the old exact native enumeration
order, available for a subsequent line/test emitter. -/
def fieldWords (k : ℕ) : List (List Bool) :=
  Tuple.nativeBoundedEnumeration (budget k, width k)

theorem fieldWords_polytime : ComputableInPolyTime fieldWords encUnary (encList encBits) :=
  Tuple.nativeBoundedEnumeration_polytime.comp (budget_polytime.prod width_polytime)

theorem fieldWords_exact (k : ℕ) :
    fieldWords k = (Tuple.binaryTailVectors (width k)).map Tuple.residueBoolWord := by
  rw [fieldWords, Tuple.nativeBoundedEnumeration_exact (enumeration_bound k),
    Tuple.chargedBinaryTails_exact]

theorem modulus_is_irreducible (k : ℕ) :
    ∃ m : Vector (ZMod 2) (width k + 1),
      modulus k = some (Tuple.residueBoolWord m) ∧
        (Tuple.polynomialFromWire m.get).Monic ∧ Irreducible (Tuple.polynomialFromWire m.get) ∧
        (Tuple.polynomialFromWire m.get).natDegree = width k := by
  let e := width k
  have he : 0 < e := by
    simpa only [e, width_eq] using bitFieldExponent_pos (manuscriptFactor k) k
  let P := Field.powerBasisOfFiniteOfSeparable (ZMod 2) (GaloisField 2 e)
  let p := minpoly (ZMod 2) P.gen
  have hm : p.Monic := minpoly.monic P.isIntegral_gen
  have hi : Irreducible p := minpoly.irreducible P.isIntegral_gen
  have hd : p.natDegree = e := by
    rw [show p.natDegree = P.dim from P.natDegree_minpoly]
    exact (Fintype.card_fin P.dim).symm.trans
      ((Module.finrank_eq_card_basis P.basis).symm.trans (GaloisField.finrank 2 he.ne'))
  have hfound : ∃ v, Tuple.searchBinaryModulus e = some v := by
    cases hsearch : Tuple.searchBinaryModulus e with
    | some v => exact ⟨v, rfl⟩
    | none =>
      let w : Vector (ZMod 2) e := Vector.ofFn fun j => p.coeff j
      have hw : (w.push (1 : ZMod 2)).get (Fin.last e) = 1 := by
        change (w.push (1 : ZMod 2))[e] = 1
        exact Vector.getElem_push_eq
      have hP : Tuple.polynomialFromWire (w.push 1).get = p := by
        rw [Tuple.polynomialFromWire_push_one]
        have heval : w.get = fun j : Fin e => p.coeff j := by
          funext j
          change (Vector.ofFn (fun j : Fin e => p.coeff j.val))[j.val] = _
          exact Vector.getElem_ofFn j.isLt
        rw [heval]
        change Tuple.monicBinaryCandidate (fun j : Fin e => p.coeff j) = p
        rw [← hd]
        exact Tuple.monicBinaryCandidate_surjective hm
      have hmem : w.push 1 ∈ (Tuple.binaryTailVectors e).map (fun v => v.push 1) :=
        List.mem_map.mpr ⟨w, Tuple.binaryTailVectors_complete e w, rfl⟩
      have hn := (List.find?_eq_none.mp hsearch) _ hmem
      have hr := (Tuple.checkBinaryModulus_exact he _ hw).mpr (hP.symm ▸ hi)
      exact (hn hr).elim
  obtain ⟨m, hm'⟩ := hfound
  have hvalid := Tuple.searchBinaryModulus_sound he hm'
  refine ⟨m, ?_, hvalid⟩
  rw [modulus_exact, hm']
  rfl

end Papers.LowTotalDegree.BCSHalting.CVY.Weighted.NativeField
