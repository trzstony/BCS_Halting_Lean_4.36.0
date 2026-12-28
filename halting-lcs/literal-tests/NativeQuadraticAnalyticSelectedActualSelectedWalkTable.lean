import NativeQuadraticAnalyticSelectedSpec
import NativeQuadraticAnalyticSelectedActualAmplifiedV1Boundary
import ActualSelectedDiagonalTable
import NativeQuadraticAnalyticSelectedActualCornerIdentities

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1450000
open scoped Topology Matrix.Norms.Frobenius

/-! Keep the exact projection and use the original first-block walk's
canonical literal polar factors for its tower of varying sections. -/
namespace HaltingLCS.QuadraticSelected
open HaltingLCS.LiteralTests
open Filter Matrix Papers.LowTotalDegree.BCSHalting
open HaltingLCS.AuxiliaryGap HaltingLCS.ActualCornerErrors HaltingLCS.ActualSelectedBlock
open HaltingLCS.DetectingSupport
open HaltingLCSExtendSplits HaltingLCSExtendInput HaltingLCSExtendGerm HaltingLCSExtendCornerGerm
open CornerBasisTransfer CornerWordTransport CornerCoordinateMatrix
open ParabolicFromExtension (color)
open EffectiveConjugationError SlofstraSixRows

noncomputable section
variable (Ω : Ultrafilter ℕ)
variable (T : ℕ → Spec) (r : ℕ) (hr : 4 < r)

def firstPairLiteral (p : GermFirstBlock.FirstPairs r) : Root r hr :=
  ⟨(p.val.1.val,p.val.2.val), Subtype.val_injective.ne p.property,
    (GermFirstBlock.first_same_block (hr := hr) p.val.1 p.val.2).le⟩

def firstWalkName (i : ℕ) (s : GermFirstBlock.FirstPairs r × V1 (T i)) : Names (T i) r hr :=
  .root s.1.val.1.val s.1.val.2.val (firstPairLiteral r hr s.1).property (firstInclude (T i) s.2).val

variable (mark : ∀ i, Mark (T i)) (dim : ℕ → ℕ)
variable (U₀ : ∀ i, JN (T i) r hr (mark i) → BaseRestrictionGap.U (Fin (dim i)))
variable (π : ∀ i, PairRepr (D := Fin (dim i)) (T i) r hr)
variable (hd : ∀ i, 0 < dim i)
variable (hMean : Tendsto (fun i => rootMean (T i) r hr (mark i) (U₀ i) (π i)) (Ω : Filter ℕ) (𝓝 0))
local notation "nd" => actualAmplificationNeed T
local notation "dd" => dimensions dim nd
local notation "V" => actualAmplifiedAssignment T r hr mark dim nd U₀ π
local notation "walk" => actualAmplifiedFirstWalk Ω T r hr mark dim U₀ π hd hMean
local notation "PP" => GermFirstBlock.FirstPairs r

theorem actual_first_walk_literal (i : ℕ) (s : PP × V1 (T i)) :
    walk i s = V i (firstWalkName T r hr i s) := by
  obtain ⟨p,a⟩ := s
  let q := firstPairLiteral r hr p
  have hp : color q.val.1 = 0 ∧ color q.val.2 = 0 := ⟨p.val.1.property,p.val.2.property⟩
  exact amplified_v1_root_P Ω T r hr mark dim U₀ π hd hMean i q a hp

def actualWalkPolar {I : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    (Q : ∀ i, Matrix (I i) (I i) ℂ)
    (P₀ : ∀ i, Names (T i) r hr → CornerUnitary (Q i))
    (i : ℕ) (s : GermFirstBlock.FirstPairs r × V1 (T i)) : CornerUnitary (Q i) :=
  P₀ i (firstWalkName T r hr i s)

theorem actual_literal_walk_table {S : Type}
    (Q : ∀ i, Matrix (Fin (dd i)) (Fin (dd i)) ℂ)
    (C : ∀ i, CornerCoordinates (Q i))
    (P₀ : ∀ i, Names (T i) r hr → CornerUnitary (Q i))
    (R : CornerRoots (Ω : Filter ℕ) (fun i => rank (C i))
      (fun i => V1 (T i)) (fun i => V2 (T i)) (manuscriptGeometry r hr))
    (coords : Coordinates S ≃ₗ[ZMod 2] CoeffGerm (Ω : Filter ℕ) (fun i => V1 (T i)))
    (hunit : coords (basisDigit none) = cls (Ω : Filter ℕ) (fun i => V1 (T i)) R.unit)
    (hInclude : ∀ i a, R.includeD i a = firstInclude (T i) a)
    (hCompat : ∀ i (q : Root r hr) (a : V2 (T i)), R.T i q.val.1 q.val.2 a =
      compressedName T r hr dd Q C P₀ i (.root q.val.1 q.val.2 q.property a.val))
    (u : ∀ i, GermFirstBlock.FirstPairs r × V1 (T i)) :
    ∃ g : diagonalSubgroup r hr (R.extensionInput coords hunit),
      (diagonalSubgroup r hr (R.extensionInput coords hunit)).subtype g =
        TracialUnitaryQuotient.q (Ω : Filter ℕ) (fun i => rank (C i))
          (fun i => cornerUnitary (C i) (actualWalkPolar T r hr Q P₀ i (u i))) := by
  let W (i : ℕ) (s : GermFirstBlock.FirstPairs r × V1 (T i)) :=
    cornerUnitary (C i) (actualWalkPolar T r hr Q P₀ i s)
  apply actual_diagonal_sections_table Ω _ R coords hunit W _ u
  intro p a
  unfold fixedKind varyingKind
  apply congrArg (TracialUnitaryQuotient.q (Ω : Filter ℕ) (fun i => rank (C i)))
  funext i
  rw [hInclude i (a i)]
  exact (hCompat i (firstPairLiteral r hr p) (firstInclude (T i) (a i))).symm

end
end HaltingLCS.QuadraticSelected

#print axioms HaltingLCS.QuadraticSelected.actual_first_walk_literal
#print axioms HaltingLCS.QuadraticSelected.actual_literal_walk_table
