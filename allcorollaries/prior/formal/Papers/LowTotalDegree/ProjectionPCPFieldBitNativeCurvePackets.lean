module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeCurveVector
public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeFieldOrder
public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeMoments
import Mathlib.Tactic

/-! Native scalar-array evaluation on the actual field-word encoding,
including the Frobenius target packets of the inner curve. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitNativeCurvePackets

open Polynomial Papers.LowTotalDegree.Tuple ProjectionPCPFieldCurves ProjectionPCPCurves
open ProjectionPCPFieldBitNativeFieldOrder ProjectionPCPFieldBitNativeCodec
open ProjectionPCPFieldBitNativeFieldLabel ProjectionPCPFieldBitNativeLineCandidateExact
open ProjectionPCPFieldBitNativeCurveVector ProjectionPCPFieldBitNativeMoments

variable {k d p : ℕ} (m : Vector (ZMod 2) (k + 1))
variable (hm : (Modulus m).Monic) (hd : (Modulus m).natDegree = k)

local notation "FQ" => AdjoinRoot (Modulus m)

theorem zipped_ofFn {A B : Type} (a : Fin p → A) (b : Fin p → B) :
    (List.ofFn a).zip (List.ofFn b) = List.ofFn (fun i => (a i, b i)) := by
  apply List.ext_getElem (by simp)
  intro j hj hj'
  simp only [List.getElem_zip, List.getElem_ofFn]

def packedCurveQuery (h : ℕ) (nodes : Fin p → FQ) (values : Fin p → Fin d → FQ)
    (noise : Fin d → FQ) (u : FQ) : VectorQuery :=
  (((h, k, residueBoolWord m), encodedFieldWord m hm hd u),
    (List.ofFn (fun i => encodedFieldWord m hm hd (nodes i))).zip
      (List.ofFn (fun i => encodePoint m hm hd (values i))),
    encodePoint m hm hd noise)

theorem encodedWord_eq (x : FQ) :
    encodedFieldWord m hm hd x = residueBoolWord (residueEncode m hm hd x) := rfl

variable [Fact (Irreducible (Modulus m))]

theorem nativeCurveVector_value_exact {h : ℕ} (hk : 0 < k)
    (he : 2 ^ k ≤ nativeLayoutFieldBudget h) (hLead : m.get (Fin.last k) = 1)
    (nodes : Fin p → FQ) (values : Fin p → Fin d → FQ)
    (noise : Fin d → FQ) (u : FQ) (hNodes : Function.Injective nodes) :
    nativeCurveVector (packedCurveQuery m hm hd h nodes values noise u) =
      encodePoint m hm hd (point nodes values noise u) := by
  have hN : Function.Injective (fun i => residueDecode m (residueEncode m hm hd (nodes i))) := by
    simpa only [residueDecode_encode] using hNodes
  have hw := nativeCurveVector_exact m hk he hLead hm hd
    (fun i => residueEncode m hm hd (nodes i))
    (fun i j => residueEncode m hm hd (values i j))
    (fun i => residueEncode m hm hd (noise i)) (residueEncode m hm hd u) hN
  simpa only [packedCurveQuery, zipped_ofFn, vectorQuery, residueDecode_encode,
    encodePoint, encodedWord_eq] using hw

theorem nativeMoments_value_exact (hLead : m.get (Fin.last k) = 1) (s : ℕ) (t : FQ) :
    nativeMoments (((k, residueBoolWord m), encodedFieldWord m hm hd t), s) =
      encodePoint m hm hd (moment s t) := by
  have hdeg : (Modulus m).degree = (k : WithBot ℕ) := by rw [degree_eq_natDegree hm.ne_zero, hd]
  have hdeg : (Modulus m).degree = (k : WithBot ℕ) := by rw [degree_eq_natDegree hm.ne_zero, hd]
  change nativeMoments (((k, residueBoolWord m), residueBoolWord (residueEncode m hm hd t)), s) = _
  rw [nativeMoments_exact]
  unfold encodePoint
  apply congrArg List.ofFn
  funext i
  apply congrArg residueBoolWord
  apply (Function.LeftInverse.injective (residueEncode_decode m hm hd))
  rw [residueFrob_decode m _ hLead hm hdeg, residueDecode_encode, residueDecode_encode]
  rfl

end Papers.LowTotalDegree.ProjectionPCPFieldBitNativeCurvePackets
