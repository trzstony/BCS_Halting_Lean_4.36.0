import NativeActualNestedMass

/-! Apply the two-layer robustness theorem to the actual local check
matrices and original designated names. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
namespace HaltingLCS.NativeActualNestedComposition

open Papers.LowTotalDegree.BCSHalting CVY HaltingLCSCodeView
open HaltingLCSKernelSampler (concreteConstant)
open HaltingLCS.NativeConcreteKernelSetup
open HaltingLCS.NativeKernelCanonicalTable HaltingLCS.NativeKernelOrderedDraws
open HaltingLCS.NativeActualNestedShape HaltingLCS.NativeActualNestedRobust
open HaltingLCS.NativeActualNestedMass (jointLaw designated)
open HaltingLCS.NativeKernelNestedViews (globalCount)
open HaltingLCS.NativeNestedDenseModel (LocalSize inputName)
open HaltingLCS.NativeRootMassArithmetic (Fraction)
open HaltingLCS.NativeOrderedViewFidelity (Witness)

noncomputable section

private def castView {a b : ℕ} {R : Type} (h : a = b) (X : Views a R) : Views b R where
  width := X.width
  positive := X.positive
  index r j := Fin.cast h (X.index r j)
  legal := X.legal

private theorem cast_robust {a b l : ℕ} {R : Type} [Fintype R]
    (h : a = b) (X : Views a R) (p : PMF R)
    (C : Submodule Bit (Word l)) (μ : PMF (Fin l)) (q : Fin l → Fin a)
    (K : ℝ) (H : Robust X p C μ q K) :
    Robust (castView h X) p C μ (fun i => Fin.cast h (q i)) K := by
  subst b
  have hX : castView (rfl : a = a) X = X := by cases X; rfl
  rw [hX]
  simpa only [Fin.cast_eq_self] using H

variable {n : ℕ} (S : Selected n) (mat : List NativeCoefficientRows.Row) (budget : ℕ)
variable (μs : Fin n → Fraction)
local notation "I" => Fin (ws S mat budget μs).length
local notation "o" => outerAt S mat budget μs
local notation "X" => outerModel S mat budget μs
local notation "a" => outerArity S mat budget μs
local notation "slots" => outerSlots S mat budget μs
local notation "hw" => fun i => (outer_witness S mat budget μs i).size_eq

variable (S' : ∀ i : Fin (ws S mat budget μs).length, Selected (outerArity S mat budget μs i))

private theorem local_size (i : I) :
    globalCount (a i) = LocalSize slots i :=
  congrArg (a i + ·) (width_at S mat budget μs i).symm

private def innerInput (i : I) (j : Fin (a i)) : Fin (LocalSize slots i) :=
  Fin.cast (local_size S mat budget μs i) (numericInput (S' i) j)

private theorem finSum_left_value {m n : ℕ} (j : Fin m) :
    (finSumFinEquiv (Sum.inl j : Fin m ⊕ Fin n)).val = j.val := rfl

attribute [local irreducible] numericInput ws in
private theorem innerInput_eq (i : I) (j : Fin ((X).width i)) :
    innerInput S mat budget μs S' i (Fin.cast ((hw) i).symm j) =
      inputName X slots hw i j := by
  apply Fin.ext
  simp only [innerInput, inputName, Fin.val_cast, numericInput_val, finSum_left_value]
  exact Fin.val_cast ((hw) i).symm j

theorem inner_legal_robust (i : I) :
    Robust (innerModel S mat budget μs S' i)
      (NativeActualNestedLaw.innerLaw (o i) (S' i) (outer_pos S mat budget μs i))
      ((X).legal i) (viewUniform X i) (inputName X slots hw i) concreteConstant := by
  let _ : Nonempty (Fin (a i)) := ⟨⟨0,outer_pos S mat budget μs i⟩⟩
  have H := cast_robust (local_size S mat budget μs i)
    (indexedViews (S' i) (NativeNestedKernelInput.innerData (o i)).2.2.1)
    (indexedLaw (S' i) (bitUniform (Fin (a i))))
    (NativeBinaryNullspace.equations (a i) (NativeNestedKernelInput.innerData (o i)).2.2.1)
    (bitUniform (Fin (a i))) (numericInput (S' i)) concreteConstant
    (local_robust S mat budget μs i (S' i))
  intro table
  have h := H table
  have hd := local_distance S mat budget μs i (table ∘ innerInput S mat budget μs S' i)
  have he : NativeKernelCoordinateCast.toWidth ((hw) i) (table ∘ innerInput S mat budget μs S' i) =
      table ∘ inputName X slots hw i := by
    funext j
    exact congrArg table (innerInput_eq S mat budget μs S' i j)
  -- The domain cast preserves legal coordinates; only the input distance changes.
  have hh := hd.trans (congrArg (inputDistance ((X).legal i) (viewUniform X i)) he)
  exact hh.symm.le.trans h

theorem actual_dense_robust (hmat : mat.length ≤ n) (μ : PMF (Fin n))
    (hK : 0 ≤ concreteConstant) :
    Robust (dense S mat budget μs S') (jointLaw S mat budget μs S' μ)
      (NativeBinaryNullspace.equations n mat) μ (designated S mat budget μs)
      (concreteConstant * concreteConstant) :=
  NativeActualDenseViewJoin.denseRobust o (outer_bound S mat budget μs)
    (innerModel S mat budget μs S') X hw (fun i => (outer_witness S mat budget μs i).exactIndex)
    (outerLaw S mat budget μs μ)
    (fun i => NativeActualNestedLaw.innerLaw (o i) (S' i) (outer_pos S mat budget μs i))
    (NativeBinaryNullspace.equations n mat) μ (numericInput S)
    hK (outer_robust S mat budget μs hmat μ) (inner_legal_robust S mat budget μs S')

end
end HaltingLCS.NativeActualNestedComposition

#print axioms HaltingLCS.NativeActualNestedComposition.inner_legal_robust
#print axioms HaltingLCS.NativeActualNestedComposition.actual_dense_robust
