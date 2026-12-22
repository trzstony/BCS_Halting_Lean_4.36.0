module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativePowers
public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeCodec
public import Papers.LowTotalDegree.ProjectionPCPFieldBitEvalBasis
import Mathlib.Tactic

/-! The powers and basis multiplication native packets are exactly the
columns of the mathematical evaluation relation, in the chosen field. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitEvalNativeBridge

open Polynomial Papers.LowTotalDegree.Tuple
open ProjectionPCPFieldBitNativePowers ProjectionPCPFieldBitNativeColumns
open ProjectionPCPFieldBitNativeCodec ProjectionPCPFieldBitEvalBasis
open ProjectionPCPFieldBitCoefficients ProjectionPCPFieldBitDual

local notation "Bit" => ZMod 2

theorem basisVector_get {k : ℕ} (i : Fin k) : (basisVector i).get = unitBit i := by
  funext j
  have h : (basisVector i).get j = if j = i then 1 else 0 := by
    change (Vector.ofFn (fun a : Fin k => if a = i then (1 : ZMod 2) else 0))[j.val] = _
    exact Vector.getElem_ofFn j.isLt
  rw [h]
  simp [unitBit, Pi.single_apply]

variable {k d w : ℕ} (m : Vector Bit (k + 1)) [Fact (Irreducible (Modulus m))]
variable (hk : 0 < k) (hm : (Modulus m).Monic) (hd : (Modulus m).natDegree = k)
variable (hLead : m.get (Fin.last k) = 1) (v : Vector Bit k)

include hk hLead in
theorem column_is_eval (i : Fin (d + 1)) (r : Fin k) :
    binaryEval (coefficientBasis m hm hd) (residueDecode m v)
      (unitBit (.inl (i, r) : Index d k (Fin w))) =
        (residueMul m (basisVector r) (residuePower m v i.val)).get := by
  have hdeg : (Modulus m).degree = (k : WithBot ℕ) := by
    rw [degree_eq_natDegree hm.ne_zero, hd]
  have hbase : (coefficientBasis m hm hd).symm (unitBit r) = residueDecode m (basisVector r) := by
    rw [← basisVector_get]
    exact coefficientBasis_symm_apply m hm hd (basisVector r)
  unfold binaryEval
  rw [LinearMap.comp_apply]
  change coefficientBasis m hm hd (fieldEval (coefficientBasis m hm hd) (residueDecode m v)
    (unitBit (.inl (i, r) : Index d k (Fin w)))) = _
  rw [fieldEval_unit_inl, hbase, ← residuePower_decode m v hk hLead hm hdeg,
    ← residueMul_decode m _ _ hLead hm hdeg, coefficientBasis_decode]

omit hk hLead in
theorem auxiliary_column_zero (a : Fin w) :
    binaryEval (coefficientBasis m hm hd) (residueDecode m v)
      (unitBit (.inr a : Index d k (Fin w))) = 0 := by
  unfold binaryEval
  rw [LinearMap.comp_apply, fieldEval_unit_inr, map_zero]

include hk hLead in
theorem nativeEval_exact_matrix :
    nativeEvalColumns (((k, residueBoolWord m), residueBoolWord v), d) =
      (List.ofFn (fun i : Fin (d + 1) => List.ofFn (fun r : Fin k =>
        List.ofFn (fun j : Fin k => nativeFieldBit
          (binaryEval (coefficientBasis m hm hd) (residueDecode m v)
            (unitBit (.inl (i, r) : Index d k (Fin w))) j))))).flatten := by
  rw [nativeEvalColumns_exact, List.flatMap_def, List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg (List.ofFn (n := d + 1))
  funext i
  apply congrArg (List.ofFn (n := k))
  funext r
  rw [column_is_eval m hk hm hd hLead v]
  rfl

end Papers.LowTotalDegree.ProjectionPCPFieldBitEvalNativeBridge
