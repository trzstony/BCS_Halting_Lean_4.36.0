import NativeActualNestedEnumeration
import NativeActualNestedRobust
import NativeGeneralComparisonPointLaw
import NativeGeneralComparisonShortLaw

/-! Join the occurrence law and designated locations in the same dense
namespace used by the actual packet producer. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000
namespace HaltingLCS.NativeActualNestedMass

open Papers.LowTotalDegree.BCSHalting CVY HaltingLCSCodeView
open HaltingLCS.NativeConcreteKernelSetup
open HaltingLCS.NativeKernelCanonicalTable HaltingLCS.NativeKernelOrderedDraws
open HaltingLCS.NativeActualNestedShape HaltingLCS.NativeActualNestedEnumeration
open HaltingLCS.NativeActualNestedRobust (outerLaw)
open HaltingLCS.NativeKernelNestedViews (globalCount shortTable)
open HaltingLCS.NativeRootMassArithmetic (Fraction)
open HaltingLCS.NativeLegalViewPackets (CoefficientView)
open HaltingLCS.NativeNestedOccurrenceLaw (mass expect)
open HaltingLCS.NativeCVYOccurrenceLaw (expectation)

noncomputable section

attribute [local irreducible] nth ordinal indexedLaw ws outerAt innerAt
  NativeKernelViews.table shortTable

private theorem map_symm_apply {Q I : Type} (e : I ≃ Q) (p : PMF Q) (i : I) :
    (p.map e.symm) i = p (e i) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (e i)]
  · rw [ite_eq_left (e.symm_apply_apply i).symm]
  · intro q hq
    exact ite_eq_right (fun h => hq ((e.apply_symm_apply q).symm.trans (congrArg e h.symm)))

variable {n : ℕ} (S : Selected n) (mat : List NativeCoefficientRows.Row) (budget : ℕ)
variable (μs : Fin n → Fraction)
local notation "I" => Fin (ws S mat budget μs).length
local notation "W" => ws S mat budget μs
local notation "o" => outerAt S mat budget μs
local notation "T" => innerIndex S mat budget μs

def designated (j : Fin n) : Fin (globalCount n+(W).sum) :=
  NativeNestedDenseModel.outerName (widths := W) (numericInput S j)

theorem designated_val (j : Fin n) : (designated S mat budget μs j).val = j.val :=
  (NativeNestedDenseEquiv.equiv_input (globalCount n) W (numericInput S j)).trans
    (numericInput_val S j)

variable (S' : ∀ i : Fin (ws S mat budget μs).length, Selected (outerArity S mat budget μs i))
variable (μ : PMF (Fin n))

def jointLaw : PMF (Σ i, T i) :=
  flatLaw (outerLaw S mat budget μs μ)
    (fun i => NativeActualNestedLaw.innerLaw (o i) (S' i) (outer_pos S mat budget μs i))

private theorem expect_bridge (vs : List CoefficientView) (f : CoefficientView → ℝ) :
    expectation (vs.map (fun u => (u,u.2.2.2.2))) f = expect vs f := by
  simp only [expectation, expect, List.map_map, Function.comp_def,
    NativeCVYOccurrenceLaw.mass, mass, NativeKernelRealDrawLaw.value]

private theorem outer_mass (hμ : ∀ i, NativeKernelRealDrawLaw.value (μs i) = (μ i).toReal)
    (i : I) : mass (o i) = (outerLaw S mat budget μs μ i).toReal := by
  unfold NativeActualNestedRobust.outerLaw outerAt outerIndex
  rw [map_symm_apply]
  exact NativeKernelCanonicalLaw.nth_mass S mat budget μs μ hμ _

private theorem inner_mass_at (i : I) (t : T i) :
    mass (innerAt S mat budget μs S' i t) =
      (NativeActualNestedLaw.innerLaw (o i) (S' i) (outer_pos S mat budget μs i) t).toReal := by
  unfold innerAt
  exact NativeActualNestedLaw.inner_mass (o i) (S' i) (outer_pos S mat budget μs i) t

private theorem flat_mass (s : Σ i, T i) :
    mass (flatAt S mat budget μs S' s) =
      mass (o s.1) * mass (innerAt S mat budget μs S' s.1 s.2) := by
  unfold flatAt
  exact NativeNestedOccurrenceLaw.flatten_mass
    (((W,globalCount n),(s.1.val,0)),(o s.1,innerAt S mat budget μs S' s.1 s.2))

theorem short_exact_expect (hμ : ∀ i, NativeKernelRealDrawLaw.value (μs i) = (μ i).toReal)
    (f : CoefficientView → ℝ) :
    expect (shortTable (n,NativeKernelViews.table ((budget,n,mat),List.ofFn μs))) f =
      bitRealExpect (jointLaw S mat budget μs S' μ) (f ∘ flatAt S mat budget μs S') := by
  let vs := shortTable (n,NativeKernelViews.table ((budget,n,mat),List.ofFn μs))
  let e := (finSigmaFinEquiv (n := lengthAt S mat budget μs)).symm
  let p := outerLaw S mat budget μs μ
  let q := fun i : I => NativeActualNestedLaw.innerLaw (o i) (S' i) (outer_pos S mat budget μs i)
  have hm (s : Σ i, T i) : NativeCVYOccurrenceLaw.mass (flatAt S mat budget μs S' s).2.2.2.2 =
      (p s.1).toReal * (q s.1 s.2).toReal :=
    (flat_mass S mat budget μs S' s).trans
      (congrArg₂ (· * ·) (outer_mass S mat budget μs μ hμ s.1) (inner_mass_at S mat budget μs S' s.1 s.2))
  exact (expect_bridge vs f).symm.trans
    (NativeGeneralComparison.shortViews_expectation e p q (flatAt S mat budget μs S') vs
      (shortTable_exact S mat budget μs S') hm f)

theorem cvy_exact_locations (hμ : ∀ i, NativeKernelRealDrawLaw.value (μs i) = (μ i).toReal)
    (f : ℕ → ℝ) :
    let vs := shortTable (n,NativeKernelViews.table ((budget,n,mat),List.ofFn μs))
    expectation (NativeKernelPacketTable.cvyMasses (((n,mat),List.ofFn μs),vs)) f =
      bitRealExpect (mixedLaw (dense S mat budget μs S') (jointLaw S mat budget μs S' μ)
        (designated S mat budget μs) μ) (fun i => f i.val) := by
  let vs := shortTable (n,NativeKernelViews.table ((budget,n,mat),List.ofFn μs))
  let P := jointLaw S mat budget μs S' μ
  let V := dense S mat budget μs S'
  let q := designated S mat budget μs
  have hi (b : ℕ → ℝ) :
      expectation (NativeKernelDraws.weightedNames (List.ofFn μs)) b =
        bitRealExpect μ (fun i => b (q i).val) :=
    NativeGeneralComparison.weightedNames_expectation μs q μ hμ (designated_val S mat budget μs) b
  have hv (b : CoefficientView → ℝ) :
      expectation (vs.map (fun u => (u,u.2.2.2.2))) b =
        bitRealExpect P (b ∘ flatAt S mat budget μs S') := by
    exact (expect_bridge vs b).trans (short_exact_expect S mat budget μs S' μ hμ b)
  exact NativeGeneralComparison.cvyMasses_expectation (((n,mat),List.ofFn μs)) vs V
    (flatAt S mat budget μs S') (flat_witness S mat budget μs S') P q μ hi hv f

end
end HaltingLCS.NativeActualNestedMass

#print axioms HaltingLCS.NativeActualNestedMass.short_exact_expect
#print axioms HaltingLCS.NativeActualNestedMass.cvy_exact_locations
