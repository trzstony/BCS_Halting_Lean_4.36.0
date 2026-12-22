module

public import Papers.LowTotalDegree.BCSHalting.NumericLocalIndices
public import Papers.LowTotalDegree.BCSHalting.NumericComparisonIndices
public import Papers.LowTotalDegree.BCSHalting.SerializedRevisedVerifier

/-! The full ordered wire row-index list, before evaluating the row at each
index. Its code order is the same order used by the original serializer. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.NumericVerifierIndices

open Primrec Encodable Turing BaseCodeRecognition FiniteWireCodes PrimitiveGaussianCodes
open NumericComparisonIndices NumericLocalIndices NumericRepetitionCount
open MatrixMachineVerifier
open PrecisionMachineChecks (checks)

section Typed

open RationalComparisonRows RationalLocalRows

variable {F X Y : Type} [Field F] [Fintype F] [DecidableEq F]
  [Fintype X] [Fintype Y] [Encodable X] [Encodable Y] {q k : ℕ}

set_option synthInstance.maxSize 850 in
def typedIndexCodes (e : F ≃ Fin q) (D : AffineGameReuse.Data X Y k) (b : ℕ) : List ℕ :=
  letI : Encodable F := Encodable.ofEquiv (Fin q) e
  finiteCodes (A := SerializedRevisedVerifier.Index (F := F) (b := b) D)

set_option synthInstance.maxSize 850 in
theorem typedIndexCodes_eq (e : F ≃ Fin q) (D : AffineGameReuse.Data X Y k) (b : ℕ) :
    letI : Encodable F := Encodable.ofEquiv (Fin q) e
    typedIndexCodes e D b =
      canonicalCodes (taggedCodes
        (finiteCodes (A := RowIndex X Y F b k))
        (taggedCodes (finiteCodes (A := LeftRow (F := F) D))
          (finiteCodes (A := RightRow Y F k)))) := by
  let : Encodable F := Encodable.ofEquiv (Fin q) e
  symm
  exact canonicalCodes_exact (taggedCodes_cover (covers_finiteCodes (RowIndex X Y F b k))
    (taggedCodes_cover (covers_finiteCodes (LeftRow (F := F) D))
      (covers_finiteCodes (RightRow Y F k))))

end Typed

variable {Γ Λ F : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Primcodable Γ] [Primcodable Λ] [Fintype Γ] [Fintype Λ]
  [Field F] [Fintype F] [DecidableEq F]

def tapeIndexCodes {q : ℕ} (e : F ≃ Fin q) (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ)
    (C : RatCode) (u : List Γ) : List ℕ :=
  letI : Encodable F := Encodable.ofEquiv (Fin q) e
  canonicalCodes (taggedCodes (tapeComparisonCodes F n k hk M C u)
    (taggedCodes (tapeLeftCodes e n k hk M C u) (tapeRightCodes e n k hk M C u)))

theorem tapeIndexCodes_computable {q : ℕ} (e : F ≃ Fin q) (n k : ℕ) (hk : 0 < k)
    (M : TM0.Machine Γ Λ) (C : RatCode) : Computable (tapeIndexCodes e n k hk M C) := by
  let : Encodable F := Encodable.ofEquiv (Fin q) e
  exact canonicalCodes_rec.to_comp.comp (taggedCodes_rec.to_comp.comp
    (tapeComparisonCodes_computable F n k hk M C) (taggedCodes_rec.to_comp.comp
      (tapeLeftCodes_computable e n k hk M C) (tapeRightCodes_computable e n k hk M C)))

set_option maxSynthPendingDepth 45 in
set_option synthInstance.maxSize 850 in
theorem tapeIndexCodes_exact {q : ℕ} (e : F ≃ Fin q) (n k : ℕ) (hk : 0 < k)
    (M : TM0.Machine Γ Λ) (C : RatCode) (u : List Γ) :
    let c := checks n k hk (EJPrecisionBounds.bounds n) M u
    letI := variableOrder (n + 1) c M u
    let D := MatrixMachineBase.layout (n + 1) c M u
    let V := MatrixMachineBase.Variable (n + 1) (MatrixMachineBase.signedRelators (n + 1) c M u)
    let r := copies n k hk M C u
    tapeIndexCodes e n k hk M C u =
      typedIndexCodes e (RepeatedAffineData.data (BaseAffineData.data D) r) (r *
        Fintype.card V) := by
  let : Encodable F := Encodable.ofEquiv (Fin q) e
  unfold tapeIndexCodes
  rw [tapeComparisonCodes_exact, tapeLeftCodes_exact, tapeRightCodes_exact]
  exact (typedIndexCodes_eq e _ _).symm

end Papers.LowTotalDegree.BCSHalting.NumericVerifierIndices
