module

public import Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelResiduals
public import Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelCode
import Mathlib.Tactic

/-! Closing the extraction bridge from zero residual polynomials to the
original prescribed weighted input positions. The padded matrix values
remain explicit mathematical assumptions. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelSampler

open Finset MvPolynomial HaltingLCSKernelCode
open scoped BigOperators

variable {F A I J : Type} [Field F] [Fintype A] [Fintype J] [Algebra CVY.Bit F] {m : ℕ}

def inputSlice (gammaX : F) (Q : MvPolynomial (Fin ((m + m) + 1)) F) (j : Pt F m) : F :=
  eval (tagged gammaX 0 j) Q

def rowSlice (gamma : Fin (m + 1) → F)
    (Q : MvPolynomial (Fin ((m + m) + 1)) F) (i : Pt F m)
    (t : ℕ) (j : Pt F m) : F :=
  if h : t ≤ m then eval (tagged (gamma ⟨t, by omega⟩) i j) Q else 0

theorem checks_from_zero_residuals (e : A → F) (gammaX : F) (gamma : Fin (m + 1) → F)
    (coef : MvPolynomial (Fin (m + m)) F)
    (Q : MvPolynomial (Fin ((m + m) + 1)) F)
    (hzero : ∀ r, checkedResidual e gammaX gamma coef Q r = 0) (i : Pt F m) :
    Nonempty (PartialChecks e (fun j => eval (Fin.addCases i j) coef * inputSlice gammaX Q j)) := by
  let s := rowSlice gamma Q i
  have hpoint (j : Pt F m) := (checkedResidual_eval e gammaX gamma coef Q
    (Fin.addCases i j)).mp (fun r => by rw [hzero, map_zero])
  simp only [Fin.addCases_left, Fin.addCases_right] at hpoint
  simp only [partialSpace_iff, partialPoints] at hpoint
  refine ⟨⟨s, ?_, ?_, ?_⟩⟩
  · funext j
    simpa [s, rowSlice, inputSlice] using (hpoint j).1
  · intro t ht j
    have h := (hpoint j).2.2 ⟨t, ht⟩
    have hm : t + 1 ≤ m := by omega
    have ht' : t ≤ m := ht.le
    simpa [s, rowSlice, hm, ht'] using h
  · intro j
    simpa [s, rowSlice, Fin.last] using (hpoint j).2.1

/-- The fixed binary-linear extraction on the original columns produces
a genuine kernel vector whenever the corrected residuals vanish. -/
theorem original_kernel_from_zero_residuals (e : A → F) (gammaX : F)
    (gamma : Fin (m + 1) → F) (coef : MvPolynomial (Fin (m + m)) F)
    (Q : MvPolynomial (Fin ((m + m) + 1)) F)
    (hzero : ∀ r, checkedResidual e gammaX gamma coef Q r = 0)
    (M : I → J → CVY.Bit) (col : J ↪ (Fin m → A)) (row : I → Pt F m)
    (lambda : F →ₗ[CVY.Bit] CVY.Bit)
    (hdata : ∀ i a, eval (Fin.addCases (row i) (e ∘ col a)) coef =
      algebraMap CVY.Bit F (M i a))
    (hpad : ∀ i b, b ∉ Set.range col → eval (Fin.addCases (row i) (e ∘ b)) coef = 0) :
    ∀ i, (∑ a, M i a * lambda (inputSlice gammaX Q (e ∘ col a))) = 0 :=
  binary_kernel_of_partial_checks e M col row (fun i j => eval (Fin.addCases i j) coef)
    (inputSlice gammaX Q) lambda
    (fun i => Classical.choice (checks_from_zero_residuals e gammaX gamma coef Q hzero (row i)))
    hdata hpad

end Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelSampler
