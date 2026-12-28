module

public import Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelLineCorrection
public import Papers.LowTotalDegree.BCSHalting.HaltingLCSRevisedTracial
public import Papers.LowTotalDegree.BCSHalting.HaltingLCSTracialLine
public import Papers.LowTotalDegree.BCSHalting.HaltingLCSCodeViewModel
import Mathlib.Tactic

/-! Global low-degree correction from the Hadamard-encoded ordinary-line
branch of the actual kernel-code proof. This isolates the first classical
soundness stage from the later curve-identity tests. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSRevisedTracialKernelCorrection

open Finset FilterIteration
open HaltingLCSKernelViews (nearest_decode_quarter)
open scoped BigOperators

open HaltingLCSKernelLineCorrection

section Encoded

variable {F B : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype B] [Nonempty B]
  {m d : ℕ}

local notation "Pt" => (Fin m → F)
local notation "μ" => (EndToEnd.lineLaw (F := F) (m := m))
local notation "code" => (EndToEnd.code F m d)
local notation "nb" => (Fintype.card B : ℝ)
local notation "nx" => (Fintype.card Pt : ℝ)

/-- The decoded binary table is close to the encoding of a true global
low-degree word. The bound uses the actual uniform affine-incidence law
and does not assume that the raw proof blocks were legal. -/
theorem encodedLineCorrection (hm : 1 ≤ m)
    (hq : 3200 * (d + 1) ≤ Fintype.card F ∨
      (max m (2*d+1) ≤ Fintype.card F ∧ (d+1)^2 ≤ 2*Fintype.card F))
    (enc : F → B → Bool)
    (henc : ∀ x y, x ≠ y → 2 * hammingDist (enc x) (enc y) = Fintype.card B)
    (raw : Pt → B → Bool) (g : Finset Pt → Pt → F)
    (hg : ∀ S, μ S ≠ 0 → EndToEnd.Legal code S (g S)) :
    ∃ f ∈ code,
      (∑ x, blockError (raw x) (enc (f x)) / nx) ≤
        (1 + 2 * (HaltingLCSRevisedTracial.exceptionalIncidences : ℝ)) *
          encodedLineError enc raw g := by
  classical
  let R : ℝ := HaltingLCSRevisedTracial.exceptionalIncidences
  let e := encodedLineError enc raw g
  let near (x : Pt) : F :=
    (HaltingLCSCodeView.bestExists (fun a : F => (hammingDist (raw x) (enc a) : ℝ))).choose
  have hnear (x : Pt) (a : F) :
      hammingDist (raw x) (enc (near x)) ≤ hammingDist (raw x) (enc a) := by
    have h : (hammingDist (raw x) (enc (near x)) : ℝ) ≤ hammingDist (raw x) (enc a) :=
      (HaltingLCSCodeView.bestExists
        (fun b : F => (hammingDist (raw x) (enc b) : ℝ))).choose_spec a
    exact_mod_cast h
  have hμ : IsPairLaw (μ : Finset Pt → ℝ) := EndToEnd.lineLaw_isPairLaw hm
  have hnb : 0 < nb := by positivity
  have hn (x : Pt) (a : F) : blockError (raw x) (enc (near x)) ≤ blockError (raw x) (enc a) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hnear x a) hnb.le
  have hNearAvg : (∑ x, blockError (raw x) (enc (near x)) / nx) ≤ e := by
    rw [← incidentMean_points hμ]
    exact incidentMean_mono hμ (fun S x => hn x (g S x))
  let lossIndicator (S : Finset Pt) (x : Pt) := if g S x ≠ near x then (1 : ℝ) else 0
  have hLossEq : incidentMean μ lossIndicator = EndToEnd.loss μ g near := by
    rw [incidentMean_sections]
    unfold EndToEnd.loss
    simp only [lossIndicator, Finset.sum_boole]
  have hquarter : EndToEnd.loss μ g near ≤ 4 * e := by
    change EndToEnd.loss μ g near ≤ 4 * incidentMean μ _
    rw [← hLossEq, ← incidentMean_mul]
    refine incidentMean_mono hμ (fun S x => ?_)
    by_cases h : g S x ≠ near x
    · have hc := nearest_decode_quarter enc henc (raw x) (near x) (g S x) (hnear x _)
        (Ne.symm h)
      change lossIndicator S x ≤ 4 * blockError (raw x) (enc (g S x))
      rw [show lossIndicator S x = 1 by simp [lossIndicator, h], blockError, ← mul_div_assoc]
      apply (le_div_iff₀ hnb).mpr
      rw [one_mul]
      exact_mod_cast hc
    · rw [show lossIndicator S x = 0 by simp [lossIndicator, h], blockError]
      positivity
  obtain ⟨f, hf, hfDist⟩ := HaltingLCSRevisedTracial.classical_either hm hq g hg near
  have hR : 0 ≤ R := by positivity
  have hfDist' : ((univ.filter fun x => f x ≠ near x).card : ℝ) / nx ≤ R * (4 * e) :=
    hfDist.trans (mul_le_mul_of_nonneg_left hquarter hR)
  have hhalf (x : Pt) :
      blockError (enc (near x)) (enc (f x)) = (if f x ≠ near x then (1 : ℝ) else 0) / 2 := by
    by_cases h : f x = near x
    · simp [h, blockError]
    · simp only [h, ne_eq, not_false_eq_true, ite_true, blockError]
      have hk := henc (near x) (f x) (Ne.symm h)
      have hk' : 2 * (hammingDist (enc (near x)) (enc (f x)) : ℝ) = nb := by exact_mod_cast hk
      apply (div_eq_iff hnb.ne').mpr
      linarith only [hk']
  refine ⟨f, hf, ?_⟩
  calc
    _ ≤ ∑ x, (blockError (raw x) (enc (near x)) + blockError (enc (near x)) (enc (f x))) / nx :=
      sum_le_sum fun x _ => div_le_div_of_nonneg_right (blockError_triangle _ _ _) (by positivity)
    _ = (∑ x, blockError (raw x) (enc (near x)) / nx) +
        (((univ.filter fun x => f x ≠ near x).card : ℝ) / nx) / 2 := by
      simp only [add_div, sum_add_distrib, hhalf, ← sum_div, Finset.sum_boole]
      ring
    _ ≤ e + (R * (4 * e)) / 2 :=
      add_le_add hNearAvg (div_le_div_of_nonneg_right hfDist' (by norm_num))
    _ = _ := by change e + (R * (4 * e)) / 2 = (1 + 2 * R) * e; ring

end Encoded

end Papers.LowTotalDegree.BCSHalting.HaltingLCSRevisedTracialKernelCorrection

#print axioms Papers.LowTotalDegree.BCSHalting.HaltingLCSRevisedTracialKernelCorrection.encodedLineCorrection
