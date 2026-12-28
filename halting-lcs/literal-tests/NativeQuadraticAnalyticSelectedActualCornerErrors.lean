import NativeQuadraticAnalyticSelectedSpec
import MeanPatterns
import CornerDetectingAssembly
import CornerDetectingLimit
import Papers.LowTotalDegree.BCSHalting.CornerWordTable
import Papers.LowTotalDegree.BCSHalting.CVYFullCornerWord

set_option autoImplicit false
open scoped BigOperators Matrix.Norms.Frobenius ComplexOrder

/-! The literal five-family mean decomposes exactly over the original
projection columns. In a selected corner, pass the same signed words
to the already chosen polar family, with no loss involving the
dimension, individual coefficient masses, or projection mass. -/
namespace HaltingLCS.QuadraticSelected
open HaltingLCS.LiteralTests

open Matrix Finset
open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.LiteralTests HaltingLCS.DetectingSupport
open HaltingLCSCornerBoundary CornerWordTransport UniformWordProjections
open CVYFullCornerWord
open HaltingGroupWitness (Word value)

noncomputable section

variable {n Y A : Type} [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n ℂ

section Columns
variable [Fintype Y] [Nonempty n]

def mass (e : M) : ℝ := e.trace.re / (Fintype.card n : ℝ)

omit [Nonempty n] [Fintype Y] in
theorem mass_eq_frobenius (e : M) (he : e.IsHermitian) (hid : e * e = e) :
    mass e = ‖e‖ ^ 2 / (Fintype.card n : ℝ) := by
  rw [mass, PolarCornerError.norm_sq_gram, he.eq, hid]

theorem projected_corner_mass (q : Y → M) (hq : Partition q) (hn : ∀ y, q y ≠ 0)
    (X : M) :
    (∑ y, mass (q y) * atCorner (q y) X ‖q y‖ ^ 2) = ‖X‖ ^ 2 / (Fintype.card n : ℝ) := by
  calc
    _ = ∑ y, ‖X * q y‖ ^ 2 / (Fintype.card n : ℝ) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [mass_eq_frobenius (q y) (hq.pos y).isHermitian (hq.idem y), atCorner]
      have hh : ‖q y‖ ≠ 0 := norm_ne_zero_iff.mpr (hn y)
      field_simp
    _ = _ := by rw [← Finset.sum_div, CornerWordTable.projected_energy hq]
end Columns

variable (T : Spec) (r : ℕ) (hr : 4 < r)

def literalMean (f : ActualSeed T r hr → ℝ) : ℝ :=
  ∑ s, (seedWeight r hr _ _ _ s : ℝ) * f s

theorem literalMean_nonneg (f : ActualSeed T r hr → ℝ) (hf : ∀ a, 0 ≤ f a) :
    0 ≤ literalMean T r hr f :=
  Finset.sum_nonneg fun a _ => mul_nonneg (by exact_mod_cast (seedWeight_pos r hr _ _ _ a).le) (hf a)

theorem literalMean_sum_weights :
    (∑ s : ActualSeed T r hr, (seedWeight r hr _ _ _ s : ℝ)) = 1 := by
  exact_mod_cast seedWeight_normalized r hr (relLaw T).Seed (firstLaw T).Seed
    ((firstLaw T).Seed × (firstLaw T).Seed)

def rawDefect (U : Names T r hr → unitary M) (s : ActualSeed T r hr) : M :=
  ((value U (wordFor T r hr s) : unitary M) : M) - 1

theorem fiveFamily_mean_on_partition [Fintype Y] [Nonempty n]
    (q : Y → M) (hq : Partition q) (hn : ∀ y, q y ≠ 0) (U : Names T r hr → unitary M) :
    (∑ y, mass (q y) * literalMean T r hr (fun s => atCorner (q y)
      (rawDefect T r hr U s) ‖q y‖ ^ 2)) =
      literalMean T r hr (fun s => ‖rawDefect T r hr U s‖ ^ 2 / (Fintype.card n : ℝ)) := by
  unfold literalMean
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  simp_rw [mul_left_comm (mass _) ((seedWeight r hr _ _ _ s : ℝ)), ← Finset.mul_sum]
  rw [projected_corner_mass q hq hn]

theorem signedWord_atCorner_bound {e : M} (he : e ≠ 0) (hP : e.IsHermitian) (hPP : e * e = e)
    (U : A → unitary M) (P : A → CornerUnitary e) (w : Word A) {α : ℝ}
    (hPolar : ∀ a : A × Bool,
      ‖(signedUnitary U a : M) * e - (signedCorner hP P a).val‖ ≤ α * ‖e‖) :
    ‖(word hP hPP (signedCorner hP P) w).val - e‖ / ‖e‖ ≤
      (w.length : ℝ) * α + atCorner e (((value U w : unitary M) : M) - 1) ‖e‖ := by
  have h := CornerWordTable.local_pair_bound hP hPP (signedUnitary U) (signedCorner hP P)
    w [] hPolar
  have hh : ‖e‖ > 0 := norm_pos_iff.mpr he
  change ‖(word hP hPP (signedCorner hP P) w).val - e‖ ≤
    (((w.length + 0 : ℕ) : ℝ)) * (α * ‖e‖) +
      ‖((((w.map (signedUnitary U)).prod : unitary M) : M) - 1) * e‖ at h
  unfold atCorner
  apply (div_le_iff₀ hh).mpr
  rw [add_mul, div_mul_cancel₀ _ hh.ne', mul_assoc]
  exact h

theorem compressed_literal_mean {e : M} (he : e ≠ 0)
    (hP : e.IsHermitian) (hPP : e * e = e)
    (U : Names T r hr → unitary M) (P : Names T r hr → CornerUnitary e)
    {α : ℝ} (hα : 0 ≤ α)
    (hPolar : ∀ a : Names T r hr × Bool,
      ‖(signedUnitary U a : M) * e - (signedCorner hP P a).val‖ ≤ α * ‖e‖) :
    literalMean T r hr (fun a =>
      (‖(word hP hPP (signedCorner hP P) (wordFor T r hr a)).val - e‖ / ‖e‖) ^ 2) ≤
      2 * literalMean T r hr (fun a => atCorner e (rawDefect T r hr U a) ‖e‖ ^ 2) +
        50 * α ^ 2 := by
  have hterm (a : ActualSeed T r hr) :
      (‖(word hP hPP (signedCorner hP P) (wordFor T r hr a)).val - e‖ / ‖e‖) ^ 2 ≤
        2 * atCorner e (rawDefect T r hr U a) ‖e‖ ^ 2 + 50 * α ^ 2 := by
    have h := signedWord_atCorner_bound he hP hPP U P (wordFor T r hr a) hPolar
    have hlen : ((wordFor T r hr a).length : ℝ) ≤ 5 := by
      exact_mod_cast actualWords_length T r hr a.1 a.2
    let c := atCorner e (rawDefect T r hr U a) ‖e‖
    have hc : 0 ≤ c := by unfold c atCorner; positivity
    have h' : _ ≤ 5 * α + c := h.trans
      (add_le_add (mul_le_mul_of_nonneg_right hlen hα) le_rfl)
    have hsq := pow_le_pow_left₀ (by positivity) h' 2
    change _ ≤ 2 * c ^ 2 + 50 * α ^ 2
    nlinarith only [hsq, sq_nonneg (5 * α - c)]
  unfold literalMean
  calc
    _ ≤ ∑ a : ActualSeed T r hr, (seedWeight r hr _ _ _ a : ℝ) *
        (2 * atCorner e (rawDefect T r hr U a) ‖e‖ ^ 2 + 50 * α ^ 2) :=
      Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (hterm a) (by exact_mod_cast (seedWeight_pos r hr _ _ _ a).le)
    _ = _ := by
      have eq (a : ActualSeed T r hr) :
          (seedWeight r hr _ _ _ a : ℝ) *
            (2 * atCorner e (rawDefect T r hr U a) ‖e‖ ^ 2 + 50 * α ^ 2) =
          2 * ((seedWeight r hr _ _ _ a : ℝ) * atCorner e (rawDefect T r hr U a) ‖e‖ ^ 2) +
            (seedWeight r hr _ _ _ a : ℝ) * (50 * α ^ 2) := by ring
      simp_rw [eq]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        literalMean_sum_weights T r hr, one_mul]

end
end HaltingLCS.QuadraticSelected
