import NativeKernelCanonicalTable
import NativeKernelShortOrdinals
import NativeNestedOccurrenceLaw
import NativeNestedDenseModel

/-! The actual kernel table and the actual nested enumeration use the
same probability law as their typed view families, at occurrence level. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace HaltingLCS.NativeKernelCanonicalLaw

open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting CVY
open HaltingLCS.NativeConcreteKernelSetup
open HaltingLCS.NativeConcreteKernel (K)
open HaltingLCSKernelSampler (Query Pt law)
open HaltingLCS.NativeKernelDrawSemantics (dimension)
open Papers.LowTotalDegree.ProjectionPCPFieldBitNativeCodec (Modulus)
open HaltingLCS.NativeKernelCanonicalTable HaltingLCS.NativeKernelOrderedDraws
open HaltingLCS.NativeRootMassArithmetic (Fraction)
open HaltingLCS.NativeLegalViewPackets (CoefficientView)
open HaltingLCS.NativeNestedOccurrenceLaw (expect mass)
open HaltingLCS.NativeKernelShortOrdinals (shortAt short_exact)
open HaltingLCSCodeView (flatLaw expect_flatLaw)
open scoped BigOperators

noncomputable section

attribute [local instance] NativeConcreteKernel.nativeFintype NativeConcreteKernel.nativeDecEq
attribute [local irreducible] occurrence ordinal

private theorem map_symm_apply {Q I : Type} (e : I ≃ Q) (p : PMF Q) (i : I) :
    (p.map e.symm) i = p (e i) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (e i)]
  · rw [ite_eq_left (e.symm_apply_apply i).symm]
  · intro q hq
    exact ite_eq_right (fun h => hq ((e.apply_symm_apply q).symm.trans (congrArg e h.symm)))

private theorem view_mass (x : NativeKernelViews.Input) :
    (NativeKernelViews.view x).2.2.2.2 = x.2.1.2 := by
  unfold NativeKernelViews.view
  split_ifs <;> rfl

private theorem nth_weight {n : ℕ} (S : Selected n) (mat : List NativeCoefficientRows.Row)
    (budget : ℕ) (μs : Fin n → Fraction) (i : Fin (layerCount n)) :
    (nth S mat budget μs i).2.2.2.2 = (occurrence S μs (ordinal S i)).2 := by
  unfold nth NativeKernelEmittedBranchFidelity.emitted
  exact view_mass (NativeKernelEmittedBranchFidelity.raw S mat budget i.val
    (occurrence S μs (ordinal S i)).2 (ordinal S i))

variable {n : ℕ} (S : Selected n)
local instance : Fact (Irreducible (Modulus S.modulus)) := ⟨S.irreducible⟩
local instance : Fact ((Modulus S.modulus).Monic) := ⟨S.monic⟩
local instance : Fact ((Modulus S.modulus).natDegree =
  NativeFieldMasks.fieldWidth (NativeFieldMasks.kernelTarget n)) := ⟨S.degree⟩
local notation "R" => Query (K S.modulus) (Pt (K S.modulus) (dimension (n := n) false))
  (dimension (n := n) true) n

private def kernelLaw (μ : PMF (Fin n)) : PMF R :=
  law (show 1 ≤ dimension (n := n) true by simp [dimension]) μ

private theorem indexedLaw_map (μ : PMF (Fin n)) :
    indexedLaw S μ = (kernelLaw S μ).map (ordinal S).symm := rfl

private theorem kernel_mass (μs : Fin n → Fraction) (μ : PMF (Fin n))
    (hμ : ∀ i, NativeKernelRealDrawLaw.value (μs i) = (μ i).toReal)
    (q : R) :
    NativeKernelRealDrawLaw.value (occurrence S μs q).2 = (kernelLaw S μ q).toReal :=
  occurrence_mass S μs μ hμ q

attribute [local irreducible] nth indexedLaw kernelLaw in
theorem nth_mass (mat : List NativeCoefficientRows.Row)
    (budget : ℕ) (μs : Fin n → Fraction) (μ : PMF (Fin n))
    (hμ : ∀ i, NativeKernelRealDrawLaw.value (μs i) = (μ i).toReal)
    (i : Fin (layerCount n)) :
    mass (nth S mat budget μs i) = (indexedLaw S μ i).toReal := by
  unfold mass
  rw [nth_weight, indexedLaw_map S μ, map_symm_apply (ordinal S) (kernelLaw S μ) i]
  exact kernel_mass S μs μ hμ (ordinal S i)

theorem table_expect {n : ℕ} (S : Selected n) (mat : List NativeCoefficientRows.Row)
    (budget : ℕ) (μs : Fin n → Fraction) (μ : PMF (Fin n))
    (hμ : ∀ i, NativeKernelRealDrawLaw.value (μs i) = (μ i).toReal)
    (f : CoefficientView → ℝ) :
    expect (NativeKernelViews.table ((budget,n,mat),List.ofFn μs)) f =
      bitRealExpect (indexedLaw S μ) (f ∘ nth S mat budget μs) := by
  rw [exactTable S mat budget μs]
  simp only [expect, List.map_ofFn, List.sum_ofFn, Function.comp_apply, bitRealExpect,
    nth_mass S mat budget μs μ hμ]

theorem short_expect {n r : ℕ} {l : Fin r → ℕ}
    (outer : Fin r → CoefficientView) (inner : ∀ i, Fin (l i) → CoefficientView)
    (p : PMF (Fin r)) (q : ∀ i, PMF (Fin (l i)))
    (hTable : ∀ i, NativeKernelViews.table (NativeKernelNestedViews.inputFor (outer i)) =
      List.ofFn (inner i))
    (hOuter : ∀ i, mass (outer i) = (p i).toReal)
    (hInner : ∀ i j, mass (inner i j) = (q i j).toReal)
    (f : CoefficientView → ℝ) :
    expect (NativeKernelNestedViews.shortTable (n,List.ofFn outer)) f =
      bitRealExpect (flatLaw p q) (f ∘ shortAt (n := n) outer inner) := by
  rw [short_exact outer inner hTable, expect_flatLaw]
  simp only [expect, List.map_ofFn, List.sum_ofFn, Function.comp_apply, bitRealExpect]
  let g (t : Σ i, Fin (l i)) := mass (shortAt (n := n) outer inner t) *
    f (shortAt (n := n) outer inner t)
  have h (t : Σ i, Fin (l i)) : mass (shortAt (n := n) outer inner t) =
      (p t.1).toReal * (q t.1 t.2).toReal := by
    change NativeKernelRealDrawLaw.value (shortAt (n := n) outer inner t).2.2.2.2 = _
    have hm := NativeNestedOccurrenceLaw.flatten_mass
      (((NativeKernelNestedViews.widths (List.ofFn outer),NativeKernelNestedViews.globalCount n),
        (t.1.val,0)),(outer t.1,inner t.1 t.2))
    exact hm.trans (congrArg₂ (· * ·) (hOuter t.1) (hInner t.1 t.2))
  calc
    _ = ∑ t, g t :=
      Fintype.sum_equiv finSigmaFinEquiv.symm (fun j => g (finSigmaFinEquiv.symm j)) g
        (fun _ => rfl)
    _ = _ := by
      simp only [g, Fintype.sum_sigma, h, mul_assoc, Finset.mul_sum]

end
end HaltingLCS.NativeKernelCanonicalLaw

#print axioms HaltingLCS.NativeKernelCanonicalLaw.nth_mass
#print axioms HaltingLCS.NativeKernelCanonicalLaw.table_expect
#print axioms HaltingLCS.NativeKernelCanonicalLaw.short_expect
