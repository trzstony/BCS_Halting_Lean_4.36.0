module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeCoefficientMasks
import Mathlib.Tactic

/-! Literal-node and auxiliary masks of the two clause tests, for the
same power-basis coefficient word and original three literal nodes. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitNativeClauseMasks

open Turing.MultiTapeTM Polynomial Papers.LowTotalDegree.Tuple
open ProjectionPCPFieldBitNativeCodec ProjectionPCPFieldBitNativeMaskCodec
open ProjectionPCPFieldBitNativePowers ProjectionPCPFieldBitNativeColumns
open ProjectionPCPFieldBitNativeCoefficientMasks ProjectionPCPFieldBitEvalNativeBridge
open ProjectionPCPFieldBitCoefficients ProjectionPCPFieldBitDual ProjectionPCPFieldBitClauses

local notation "Bit" => ZMod 2

variable {k d : ℕ} (m : Vector Bit (k + 1)) (hm : (Modulus m).Monic)
variable (hd : (Modulus m).natDegree = k) (hk : 0 < k)

def firstCoeff : AdjoinRoot (Modulus m) →ₗ[Bit] Bit :=
  (LinearMap.proj (⟨0, hk⟩ : Fin k)).comp (coefficientBasis m hm hd).toLinearMap

theorem firstCoeff_one : firstCoeff m hm hd hk 1 = 1 := by
  change coefficientBasis m hm hd 1 ⟨0, hk⟩ = 1
  rw [← residueOne_decode m hk, coefficientBasis_decode]
  change (Vector.ofFn (fun i : Fin k => if i.val = 0 then (1 : Bit) else 0))[0]'hk = 1
  rw [Vector.getElem_ofFn]
  rfl

def nativeLiteralMask (p : PowerInput) : List Bool :=
  nativeCoefficientMask ((p, basisWord (p.1.1.1, 0)), 1)

theorem nativeLiteralMask_polytime :
    ComputableInPolyTime nativeLiteralMask powerEncoding encBits := by
  apply nativeCoefficientMask_polytime.comp
  have h₁ : ComputableInPolyTime (fun p : PowerInput => (p.1.1.1, 0))
      powerEncoding (encPair encUnary encUnary) := by
    unfold powerEncoding fieldPEncoding
    fun_prop
  exact (ComputableInPolyTime.id'.prod (basisWord_polytime.comp h₁)).prod (.const 1)

variable [Fact (Irreducible (Modulus m))]
variable (hLead : m.get (Fin.last k) = 1)

include hLead in
theorem nativeLiteralMask_exact (x : Vector Bit k) :
    nativeLiteralMask (((k, residueBoolWord m), residueBoolWord x), d) =
      packedMask (formMask ((firstCoeff m hm hd hk).comp
        (fieldEval (d := d) (W := Fin 1) (coefficientBasis m hm hd) (residueDecode m x)))) := by
  unfold nativeLiteralMask
  rw [basisWord_exact (⟨0, hk⟩ : Fin k), nativeCoefficientMask_exact m hm hd hk hLead,
    basisVector_get]
  apply congrArg packedMask
  funext i
  change (binaryEval (coefficientBasis m hm hd) (residueDecode m x)
    (unitBit i)) ⬝ᵥ unitBit ⟨0, hk⟩ = _
  rw [dotProduct_comm, dot_unit]
  rfl

def nativeWitnessMask (p : ℕ × ℕ) : List Bool :=
  List.replicate ((p.1 + 1) * p.2) false ++ [true]

theorem nativeWitnessMask_polytime :
    ComputableInPolyTime nativeWitnessMask (encPair encUnary encUnary) encBits := by
  apply ComputableInPolyTime.bitsAppend _ (.const [true])
  apply (ComputableInPolyTime.bitsReplicate false).comp
  fun_prop

theorem nativeWitnessMask_exact (s k : ℕ) :
    nativeWitnessMask (4 * s, k) = packedMask (witnessMask s k).val := by
  rw [packedMask_packet]
  have hL (i : Fin (4 * s + 1)) (j : Fin k) :
      nativeFieldBit ((witnessMask s k).val (.inl (i, j))) = false := by
    simp [witnessMask, formMask, witnessForm, unitBit, nativeFieldBit]
  have hR (j : Fin 1) : nativeFieldBit ((witnessMask s k).val (.inr j)) = true := by
    fin_cases j
    simp [witnessMask, formMask, witnessForm, unitBit, nativeFieldBit]
  simp [nativeWitnessMask, hL, hR, List.ofFn_const]
  ring

end Papers.LowTotalDegree.ProjectionPCPFieldBitNativeClauseMasks
