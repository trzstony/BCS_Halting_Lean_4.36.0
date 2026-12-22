module

public import Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelViews
public import Papers.LowTotalDegree.BCSHalting.HaltingLCSTracialLine
public import Papers.LowTotalDegree.BCSHalting.HaltingLCSCodeViewModel
import Mathlib.Tactic

/-! Global low-degree correction from the Hadamard-encoded ordinary-line
branch of the actual kernel-code proof. This isolates the first classical
soundness stage from the later curve-identity tests. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelLineCorrection

open Finset FilterIteration
open HaltingLCSKernelViews (nearest_decode_quarter)
open scoped BigOperators

variable {X : Type} [Fintype X] [DecidableEq X]

def incidentMean (μ : Finset X → ℝ) (f : Finset X → X → ℝ) : ℝ :=
  ∑ j : Finset X × X, queryWeight μ j * f j.1 j.2

theorem incidentMean_sections (μ : Finset X → ℝ) (f : Finset X → X → ℝ) :
    incidentMean μ f = ∑ S, μ S * ((∑ x ∈ S, f S x) / S.card) := by
  unfold incidentMean
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun S _ => ?_
  calc
    (∑ x, queryWeight μ (S, x) * f S x) =
        ∑ x ∈ S, (μ S * (S.card : ℝ)⁻¹) * f S x := by
      calc
        _ = ∑ x ∈ S, queryWeight μ (S,x) * f S x := by
          symm
          apply sum_subset (subset_univ _)
          intro x _ hx
          simp [queryWeight, hx]
        _ = _ := by
          refine sum_congr rfl fun x hx => ?_
          simp [queryWeight, hx, div_eq_mul_inv, mul_assoc]
    _ = _ := by rw [← mul_sum, div_eq_mul_inv]; ring

theorem incidentMean_points {μ : Finset X → ℝ} (hμ : IsPairLaw μ) (f : X → ℝ) :
    incidentMean μ (fun _ => f) = ∑ x, f x / Fintype.card X := by
  unfold incidentMean
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine sum_congr rfl fun x _ => ?_
  change (∑ S, queryWeight μ (S, x) * f x) = _
  rw [← sum_mul, show (∑ S, queryWeight μ (S, x)) = 1 / Fintype.card X from hμ.marginal_eq x]
  ring

theorem incidentMean_mono {μ : Finset X → ℝ} (hμ : IsPairLaw μ)
    {f g : Finset X → X → ℝ} (h : ∀ s x, f s x ≤ g s x) :
    incidentMean μ f ≤ incidentMean μ g :=
  sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j.1 j.2) (query_nonneg hμ j)

theorem incidentMean_mul (μ : Finset X → ℝ) (a : ℝ) (f : Finset X → X → ℝ) :
    incidentMean μ (fun s x => a * f s x) = a * incidentMean μ f := by
  unfold incidentMean
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

section Encoded

variable {F B : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype B] [Nonempty B]
  {m d : ℕ}

local notation "Pt" => (Fin m → F)
local notation "μ" => (EndToEnd.lineLaw (F := F) (m := m))
local notation "code" => (EndToEnd.code F m d)
local notation "nb" => (Fintype.card B : ℝ)
local notation "nx" => (Fintype.card Pt : ℝ)

def blockError (x y : B → Bool) : ℝ := hammingDist x y / nb

theorem blockError_triangle (x y z : B → Bool) :
    blockError x z ≤ blockError x y + blockError y z := by
  rw [blockError, blockError, blockError, ← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hammingDist_triangle x y z) (by positivity)

def encodedLineError (enc : F → B → Bool) (raw : Pt → B → Bool)
    (g : Finset Pt → Pt → F) : ℝ :=
  incidentMean μ (fun S x => blockError (raw x) (enc (g S x)))

/-- The decoded binary table is close to the encoding of a true global
low-degree word. The bound uses the actual uniform affine-incidence law
and does not assume that the raw proof blocks were legal. -/
theorem encodedLineCorrection (hm : 1 ≤ m)
    (hq : 3200 * (d + 1) ≤ Fintype.card F ∨
      8 * (m + 1) * (d + 1) ^ 2 ≤ Fintype.card F)
    (enc : F → B → Bool)
    (henc : ∀ x y, x ≠ y → 2 * hammingDist (enc x) (enc y) = Fintype.card B)
    (raw : Pt → B → Bool) (g : Finset Pt → Pt → F)
    (hg : ∀ S, μ S ≠ 0 → EndToEnd.Legal code S (g S)) :
    ∃ f ∈ code,
      (∑ x, blockError (raw x) (enc (f x)) / nx) ≤
        (1 + 2 * (HaltingLCSTracialLine.exceptionalIncidences : ℝ)) *
          encodedLineError enc raw g := by
  classical
  let R : ℝ := HaltingLCSTracialLine.exceptionalIncidences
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
  obtain ⟨f, hf, hfDist⟩ := HaltingLCSTracialLine.classical_either hm hq g hg near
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

end Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelLineCorrection
