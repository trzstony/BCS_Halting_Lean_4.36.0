import NativeActualNestedShape
import NativeActualNestedLaw
import NativeKernelCoordinateCast

/-! Robustness at the sampled view ordinals of the actual outer and
inner verifier tables. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
namespace HaltingLCS.NativeActualNestedRobust

open Papers.LowTotalDegree.BCSHalting CVY HaltingLCSCodeView
open HaltingLCSKernelSampler (concreteConstant)
open HaltingLCS.NativeConcreteKernelSetup
open HaltingLCS.NativeKernelCanonicalTable HaltingLCS.NativeKernelOrderedDraws
open HaltingLCS.NativeActualNestedShape
open HaltingLCS.NativeKernelNestedViews (globalCount)
open HaltingLCS.NativeRootMassArithmetic (Fraction)
open HaltingLCS.NativeOrderedViewFidelity (Witness)

noncomputable section

attribute [local irreducible] nth ordinal

private def pull {a : ℕ} {I R : Type} (e : I ≃ R) (X : Views a R) : Views a I where
  width i := X.width (e i)
  positive i := X.positive (e i)
  index i := X.index (e i)
  legal i := X.legal (e i)

private theorem pull_witness {a : ℕ} {I R : Type} (e : I ≃ R) (X : Views a R)
    {i : I} {v : NativeLegalViewPackets.CoefficientView}
    (H : Witness X (e i) v) : Witness (pull e X) i v :=
  ⟨H.size_eq,H.exactIndex,H.exactRange⟩

private theorem pull_robust {a l : ℕ} {I R : Type} [Fintype I] [Fintype R]
    (e : I ≃ R) (X : Views a R) (p : PMF R) (C : Submodule Bit (Word l))
    (μ : PMF (Fin l)) (q : Fin l → Fin a) (K : ℝ) (H : Robust X p C μ q K) :
    Robust (pull e X) (p.map e.symm) C μ q K := by
  intro w
  erw [bitRealExpect_map]
  have h : ((fun i => viewDistance (pull e X) i (restrict (pull e X) i w)) ∘ e.symm) =
      fun r => viewDistance X r (restrict X r w) := by
    funext r
    change viewDistance X (e (e.symm r)) (restrict X (e (e.symm r)) w) = _
    rw [e.apply_symm_apply]
  rw [h]
  exact H w

variable {n : ℕ} (S : Selected n) (mat : List NativeCoefficientRows.Row) (budget : ℕ)
variable (μs : Fin n → Fraction)
local notation "I" => Fin (ws S mat budget μs).length
local notation "E" => (finCongr (ws_length S mat budget μs))
local notation "o" => outerAt S mat budget μs

def outerModel : Views (globalCount n) I :=
  pull E (indexedViews S mat)

def outerLaw (μ : PMF (Fin n)) : PMF I :=
  (indexedLaw S μ).map (E).symm

theorem outer_witness (i : I) : Witness (outerModel S mat budget μs) i (o i) :=
  pull_witness E (indexedViews S mat) (indexedWitness S mat budget μs (outerIndex S mat budget μs i))

theorem outer_robust (hmat : mat.length ≤ n) (μ : PMF (Fin n)) :
    Robust (outerModel S mat budget μs) (outerLaw S mat budget μs μ)
      (NativeBinaryNullspace.equations n mat) μ (numericInput S) concreteConstant :=
  pull_robust E (indexedViews S mat) (indexedLaw S μ) _ μ _ _
    (indexedRobust S mat hmat μ)

theorem local_equations (i : I) :
    let p := o i
    let H := outer_witness S mat budget μs i
    NativeBinaryNullspace.equations (outerArity S mat budget μs i)
      (NativeNestedKernelInput.innerData p).2.2.1 =
      ((outerModel S mat budget μs).legal i).comap
        (NativeKernelCoordinateCast.toWidth H.size_eq) := by
  dsimp only [outerAt, outerArity, outerSlots]
  let r := outerIndex S mat budget μs i
  have H := nth_innerLegal S mat budget μs r
  exact H

theorem local_distance (i : I) (a : Word (outerArity S mat budget μs i)) :
    let p := o i
    let X := outerModel S mat budget μs
    let H := outer_witness S mat budget μs i
    letI : Nonempty (Fin (outerArity S mat budget μs i)) :=
      ⟨⟨0,outer_pos S mat budget μs i⟩⟩
    inputDistance
      (NativeBinaryNullspace.equations (outerArity S mat budget μs i)
        (NativeNestedKernelInput.innerData p).2.2.1)
      (bitUniform (Fin (outerArity S mat budget μs i))) a =
      inputDistance ((X).legal i) (viewUniform X i) (NativeKernelCoordinateCast.toWidth H.size_eq a) := by
  dsimp only
  let X := outerModel S mat budget μs
  let _ : Nonempty (Fin (X.width i)) := ⟨⟨0,X.positive i⟩⟩
  let _ : Nonempty (Fin (outerArity S mat budget μs i)) := ⟨⟨0,outer_pos S mat budget μs i⟩⟩
  let w := outerArity S mat budget μs i
  let C := NativeBinaryNullspace.equations w (NativeNestedKernelInput.innerData (o i)).2.2.1
  let c := NativeKernelCoordinateCast.toWidth (outer_witness S mat budget μs i).size_eq
  have hC : C = (X.legal i).comap c := local_equations S mat budget μs i
  change inputDistance C (bitUniform (Fin w)) a =
    inputDistance (X.legal i) (viewUniform X i) (c a)
  exact (congrArg (fun L => inputDistance L (bitUniform (Fin w)) a) hC).trans
    (@NativeKernelCoordinateCast.uniform_inputDistance
      (o i).2.2.1.length (X.width i)
      (outer_witness S mat budget μs i).size_eq
      ⟨⟨0, outer_pos S mat budget μs i⟩⟩ ⟨⟨0, X.positive i⟩⟩ (X.legal i) a)

theorem local_robust (i : I) (A : Selected (outerArity S mat budget μs i)) :
    let p := o i
    let w := outerArity S mat budget μs i
    letI : Nonempty (Fin w) := ⟨⟨0,outer_pos S mat budget μs i⟩⟩
    let rows := (NativeNestedKernelInput.innerData p).2.2.1
    Robust (indexedViews A rows) (indexedLaw A (bitUniform (Fin w)))
      (NativeBinaryNullspace.equations w rows) (bitUniform (Fin w)) (numericInput A) concreteConstant :=
  indexedRobust A _ (NativeNestedKernelInput.innerData_rows (o i)) _

end
end HaltingLCS.NativeActualNestedRobust

#print axioms HaltingLCS.NativeActualNestedRobust.outer_robust
#print axioms HaltingLCS.NativeActualNestedRobust.local_distance
#print axioms HaltingLCS.NativeActualNestedRobust.local_robust
