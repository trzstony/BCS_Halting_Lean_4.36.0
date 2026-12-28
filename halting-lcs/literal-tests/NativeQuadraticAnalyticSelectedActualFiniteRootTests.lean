import NativeQuadraticAnalyticSelectedSpec
import ActualDiagonalGroup
import Section8FiniteTransferDefect
import NativeQuadraticAnalyticSelectedActualSecondRoots

set_option autoImplicit false
set_option synthInstance.checkSynthOrder false
set_option quotPrecheck false
set_option maxHeartbeats 1550000
set_option maxRecDepth 4000

namespace HaltingLCS.QuadraticSelected
open HaltingLCS.ActualCornerErrors
open HaltingLCS.LiteralTests
open Filter Matrix Papers.LowTotalDegree.BCSHalting
open HaltingLCS.LiteralTests HaltingLCS.SpectralRoots
open HaltingLCSRootWords
open HaltingLCSExtendSplits HaltingLCSExtendGerm HaltingLCSExtendInput HaltingLCSExtendWords.Base
open HaltingLCSExtendCornerGerm HaltingLCSExtendTraceGerm
open HaltingLCS.SpectralRoots.Section8FiniteTransferDefect
open BaseRestrictionGap SlofstraSixRows

noncomputable section
variable (T : ℕ → Spec) (r : ℕ) (hr : 4 < r)
variable (Ω : Ultrafilter ℕ) (dim : ℕ → ℕ)
variable (R : CornerRoots (Ω : Filter ℕ) dim (fun n => V1 (T n)) (fun n => V2 (T n))
  (manuscriptGeometry r hr))
variable {S : Type} (coords : Coordinates S ≃ₗ[ZMod 2] CoeffGerm (Ω : Filter ℕ) (fun n => V1 (T n)))
variable (hunit : coords (basisDigit none) = cls (Ω : Filter ℕ) (fun n => V1 (T n)) R.unit)

local notation "A" => R.extensionInput coords hunit
local notation "P" => diagonalSubgroup r hr A

local instance : RootSystem (Fin r) (BinaryAlgebra S) (diagonalSubgroup r hr A) :=
  diagonalRootSystem r hr A

abbrev TestPair (i : Fin r) := {p : Fin r × Fin r // p.1 ≠ p.2 ∧ p.2 ≠ i}

variable (i : Fin r)

def freezePair (t : ∀ n : ℕ, TestPair r i × V1 (T n)) : TestPair r i :=
  Classical.choose ((Ultrafilter.eventually_exists_iff (f := Ω)).mp
    (Eventually.of_forall (fun n => ⟨(t n).1,rfl⟩) :
      ∀ᶠ n in (Ω : Filter ℕ), ∃ p : TestPair r i, (t n).1 = p))

theorem freezePair_eq (t : ∀ n : ℕ, TestPair r i × V1 (T n)) :
    ∀ᶠ n in (Ω : Filter ℕ), (t n).1 = freezePair T r Ω i t :=
  Classical.choose_spec ((Ultrafilter.eventually_exists_iff (f := Ω)).mp
    (Eventually.of_forall (fun n => ⟨(t n).1,rfl⟩) :
      ∀ᶠ n in (Ω : Filter ℕ), ∃ p : TestPair r i, (t n).1 = p))

def headCoefficient : (∀ n, V1 (T n)) →ₗ[ZMod 2] BinaryAlgebra S :=
  first.comp (coords.symm.toLinearMap.comp (cls (Ω : Filter ℕ) (fun n => V1 (T n))))

def actualVaryingRootTests :
    letI := diagonalRootSystem r hr A
    VaryingTests dim Ω (P).subtype i (LinearMap.range (first (S := S))) (fun n => TestPair r i × V1 (T n)) := by
  letI := diagonalRootSystem r hr A
  refine ⟨(fun n t => R.T n (.inl t.1.val.1) (.inl t.1.val.2) (R.includeD n t.2)),
    (fun t => diagonalRoot r hr A (freezePair T r Ω i t).val.1 (freezePair T r Ω i t).val.2
      (freezePair T r Ω i t).property.1 (headCoefficient T Ω coords (fun n => (t n).2))), ?_, ?_, ?_⟩
  · intro t
    let p := freezePair T r Ω i t
    have he : TracialUnitaryQuotient.q Ω dim
      (fun n => R.T n (.inl (t n).1.val.1) (.inl (t n).1.val.2) (R.includeD n (t n).2)) =
      TracialUnitaryQuotient.q Ω dim
      (fun n => R.T n (.inl p.val.1) (.inl p.val.2) (R.includeD n (t n).2)) := by
      apply (TracialUnitaryQuotient.q_eq_iff Ω dim _ _).mpr
      apply tendsto_const_nhds.congr'
      filter_upwards [freezePair_eq T r Ω i t] with n hn
      rw [hn]
      exact (TracialUnitaryQuotient.distance_self _).symm
    refine he.trans ?_
    exact (R.extend_cls coords hunit (topAllowed p.property.1) (fun n => (t n).2)).symm
  · intro t
    let p := freezePair T r Ω i t
    refine ⟨p.val.1,p.val.2,p.property.1,p.property.2,_,?_,rfl⟩
    exact ⟨coords.symm (cls (Ω : Filter ℕ) (fun n => V1 (T n)) (fun n => (t n).2)),rfl⟩
  · intro g hg
    rcases hg with ⟨j,k,hjk,hki,s,hs,rfl⟩
    obtain ⟨w,rfl⟩ := hs
    obtain ⟨a,ha⟩ := cls_surjective (Ω : Filter ℕ) (fun n => V1 (T n)) (coords w)
    let p : TestPair r i := ⟨(j,k),hjk,hki⟩
    let t (n : ℕ) := (p,a n)
    have hp : freezePair T r Ω i t = p := by
      by_contra hn
      exact (Eventually.exists (freezePair_eq T r Ω i t)).elim (fun _ he => hn he.symm)
    refine ⟨t, ?_⟩
    have hw : headCoefficient T Ω coords (fun n => (t n).2) = first w := by
      change first (coords.symm (cls (Ω : Filter ℕ) (fun n => V1 (T n)) a)) = first w
      rw [ha, LinearEquiv.symm_apply_apply]
    simp only [hp,hw]
    rfl

end
end HaltingLCS.QuadraticSelected

#print axioms HaltingLCS.QuadraticSelected.actualVaryingRootTests
