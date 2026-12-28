module

public import Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelLineWiring
public import Papers.LowTotalDegree.BCSHalting.HaltingLCSRevisedTracialKernelCorrection
public import Papers.LowTotalDegree.BCSHalting.RecoveryLineExtension
import Mathlib.Tactic

/-! Exact bridge from a closest legal line word to the ordinary-line
corrector on its affine-incidence law. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSRevisedTracialKernel

open Finset MvPolynomial CVY CVY.Weighted HaltingLCSCodeView HaltingLCSKernelLineCorrection
open HaltingLCSKernelCurveCorrection (relDist relDist_prod)
open scoped BigOperators

variable {F B J : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype B]
  {n m p : ℕ}

open HaltingLCSKernelSampler

variable [Algebra Bit F] [Nonempty B]

theorem closestLineRepair (S : ViewData F B J n m p)
    (table : Word (Fintype.card (Name F B n m))) (coord : S.coordinate = lineCoord)
    (bit : Bit → Bool) (hinj : Function.Injective bit) (hm : 1 ≤ m)
    (hq : 3200 * (S.degree + 1) ≤ Fintype.card F ∨
      (max m (2*S.degree+1) ≤ Fintype.card F ∧ (S.degree+1)^2 ≤ 2*Fintype.card F))
    (he : ∀ x y, x ≠ y → 2 * hammingDist (fun b => bit (S.encode b x))
      (fun b => bit (S.encode b y)) = Fintype.card B) :
    ∃ Q : MvPolynomial (Fin m) F, Q.totalDegree ≤ S.degree ∧
      (𝔼 z : Pt F m, relDist (fun b => bit (typedProof table z b))
        (fun b => bit (S.encode b (eval z Q)))) ≤
      (1 + 2 * (HaltingLCSRevisedTracial.exceptionalIncidences : ℝ)) *
        (𝔼 l : Line F m, viewDistance S.views (Sum.inl l)
          (HaltingLCSCodeView.restrict S.views (Sum.inl l) table)) := by
  classical
  obtain ⟨f, hf, h⟩  := HaltingLCSRevisedTracialKernelCorrection.encodedLineCorrection hm hq _ he _ _
    (closestLineField_legal S table)
  rw [encodedLineError_eq_closest S table coord bit hinj] at h
  obtain ⟨Q,hQ,hfQ⟩ := (mem_filter.mp hf).2
  refine ⟨Q, hQ, ?_⟩
  simp only [hfQ] at h
  rw [Fintype.expect_eq_sum_div_card]
  rw [← sum_div] at h
  simpa only [relDist, blockError] using h

end Papers.LowTotalDegree.BCSHalting.HaltingLCSRevisedTracialKernel

#print axioms Papers.LowTotalDegree.BCSHalting.HaltingLCSRevisedTracialKernel.closestLineRepair
