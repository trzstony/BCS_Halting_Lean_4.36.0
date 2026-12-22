module

public import Papers.LowTotalDegree.TupleIndividualMalformed
public import Papers.LowTotalDegree.TupleIndividualCode
public import Papers.LowTotalDegree.FriedlSudanSampling
import Mathlib.Tactic

/-! Exact reindexing between the original balanced wire label and the
formal verifier's independent uniform axis and within-fiber label.
The observed raw direction is never changed by this reindexing. -/

@[expose] public section
namespace Papers.LowTotalDegree.Tuple

open Finset DiagonalSampling Matrix Cslib.Quantum BCSHalting EndToEnd StrategyMatrix
open scoped ComplexOrder

private theorem avg_label_prod {J L T K : Type} [Fintype J] [Fintype L] [Fintype T] [Fintype K]
    (e : K ≃ J × L) (f : K → T → ℝ) :
    avg univ (fun p : J × T => avg univ (fun l => f (e.symm (p.1, l)) p.2)) =
      avg univ (fun k => avg univ (f k)) := by
  simp only [avg, card_univ]
  change FriedlSudanSampling.avg
    (fun p : J × T => FriedlSudanSampling.avg (fun l => f (e.symm (p.1, l)) p.2)) =
    FriedlSudanSampling.avg (fun k => FriedlSudanSampling.avg (f k))
  rw [FriedlSudanSampling.avg_prod]
  rw [← FriedlSudanSampling.avg_equiv e.symm
    (fun k => FriedlSudanSampling.avg (f k)), FriedlSudanSampling.avg_prod]
  congr 1
  funext j
  exact avg_swap univ univ (fun t l => f (e.symm (j, l)) t)

section Packing

variable {K J : Type} [Fintype K] [DecidableEq J] (axis : K → J) {n : ℕ}

/-- Choose within-fiber labels with no change to the axis decoded from
a given original wire label. -/
noncomputable def balancedLabelPacking
    (h : ∀ j, Fintype.card {k // axis k = j} = n) : K ≃ J × Fin n :=
  (Equiv.sigmaFiberEquiv axis).symm.trans
    (Equiv.sigmaEquivProdOfEquiv
      (fun j => Fintype.equivOfCardEq ((h j).trans (Fintype.card_fin n).symm)))

theorem balancedLabelPacking_axis (h : ∀ j, Fintype.card {k // axis k = j} = n) (k : K) :
    (balancedLabelPacking axis h k).1 = axis k := rfl

end Packing

section Wire

variable {F I K L ι κ H : Type} [Field F] [Fintype F] [DecidableEq F]
  [Fintype I] [DecidableEq I] [Fintype K] [Fintype L] [Nonempty L]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype H] [DecidableEq H] {m d : ℕ}

local notation "Pt" => (Fin (m + 1) → F)
local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ

/-- A wire player receives the original label itself, the axis line or
diagonal line representative, and the full raw direction on a diagonal. -/
structure RawLabelPlayer (F I K H : Type) [Field F] [Fintype F] [DecidableEq F]
    [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H] (m d : ℕ) where
  point : (Fin (m + 1) → F) → POVM (Option (I → F)) H
  axis : K → (Fin m → F) → POVM (Option (I → Fin (d + 1) → F)) H
  diagonal : K → (Fin (m + 1) → F) → (Fin (m + 1) → F) →
    POVM (Option (I → Fin ((m + 1) * d + 1) → F)) H

def RawLabelPlayer.atLabel (M : RawLabelPlayer F I K H m d) (k : K) :
    RawIndividualPlayer F I Unit H m d :=
  ⟨M.point, fun _ _ => M.axis k, fun _ _ => M.diagonal k⟩

def RawLabelPlayer.reindex (M : RawLabelPlayer F I K H m d) (e : K ≃ Fin (m + 1) × L) :
    RawIndividualPlayer F I L H m d :=
  ⟨M.point, fun l j => M.axis (e.symm (j, l)), fun l j => M.diagonal (e.symm (j, l))⟩

omit [Fintype K] in
private theorem rawBranch_fiber (M : RawLabelPlayer F I K ι m d)
    (N : RawLabelPlayer F I K κ m d) (ρ : Density) (e : K ≃ Fin (m + 1) × L)
    (p : Fin (m + 1) × Fin 3 × Fin 3) :
    rawIndividualBranchReject ρ (M.reindex e) (N.reindex e) p =
      avg univ (fun l =>
        rawIndividualBranchReject ρ (M.atLabel (e.symm (p.1, l)))
          (N.atLabel (e.symm (p.1, l))) p) := by
  obtain ⟨j, a, b⟩ := p
  simp only [rawIndividualBranchReject]
  split_ifs <;> simp only [RawLabelPlayer.reindex, RawLabelPlayer.atLabel, avg_const univ_nonempty]

/-- The rejection law with one uniform original wire label and independent
uniform question tags; branch probabilities still average the original
point and raw direction and compare the original submitted replies. -/
noncomputable def rawLabelVerifierReject (ρ : Density) (axis : K → Fin (m + 1))
    (M : RawLabelPlayer F I K ι m d) (N : RawLabelPlayer F I K κ m d) : ℝ :=
  avg univ (fun k => avg univ (fun t : Fin 3 × Fin 3 =>
    rawIndividualBranchReject ρ (M.atLabel k) (N.atLabel k) (axis k, t)))

theorem rawIndividualVerifierReject_reindex (ρ : Density) (axis : K → Fin (m + 1))
    (M : RawLabelPlayer F I K ι m d) (N : RawLabelPlayer F I K κ m d)
    (e : K ≃ Fin (m + 1) × L) (he : ∀ k, (e k).1 = axis k) :
    rawIndividualVerifierReject ρ (M.reindex e) (N.reindex e) =
      rawLabelVerifierReject ρ axis M N := by
  have h (p : Fin (m + 1) × Fin 3 × Fin 3) (l : L) :
      axis (e.symm (p.1, l)) = p.1 := by rw [← he, e.apply_symm_apply]
  let g (k : K) (t : Fin 3 × Fin 3) :=
    rawIndividualBranchReject ρ (M.atLabel k) (N.atLabel k) (axis k, t)
  have hCard : ((Fintype.card (Fin (m + 1) × Fin 3 × Fin 3) : ℕ) : ℝ) =
      (9 : ℝ) * (m + 1 : ℕ) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    ring
  calc
    _ = avg univ (fun p : Fin (m + 1) × Fin 3 × Fin 3 =>
        avg univ (fun l => g (e.symm (p.1, l)) p.2)) := by
      unfold rawIndividualVerifierReject avg
      simp only [card_univ, hCard]
      congr 1
      apply sum_congr rfl
      intro p _
      simp_rw [g, h]
      exact rawBranch_fiber M N ρ e p
    _ = _ := avg_label_prod e g

end Wire


section Endpoint

variable {F I K ι κ : Type} [Field F] [Fintype F] [DecidableEq F]
  [Fintype I] [DecidableEq I] [Nonempty I] [Fintype K] [Nonempty K]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {m d n : ℕ}

local notation "Pt" => (Fin (m + 1) → F)
local notation "Word" => (Pt → I → F)
local notation "D" => ((m + 1) * d)
local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ

set_option maxHeartbeats 1000000 in
-- Matching the dependent answer types across the exact balanced law and decoder.
theorem simultaneous_individual_degree_balanced_raw
    (hq : 2 * D + 1 ≤ Fintype.card F) {R : ℝ} (hR : 1 ≤ R)
    (hcl : EndToEnd.Classical (EndToEnd.code F (m + 1) D) lineLaw R)
    {ρ : Density} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (axis : K → Fin (m + 1)) (hBalanced : ∀ j, Fintype.card {k // axis k = j} = n)
    (M : RawLabelPlayer F I K ι m d) (N : RawLabelPlayer F I K κ m d)
    (hM : ∀ k y, IsProjPOVM (M.axis k y)) (hN : ∀ x, IsProjPOVM (N.point x)) :
    let δ := rawLabelVerifierReject ρ axis M N
    let B := (756 * sharpBlockConstant (6 * R) + 252) * (m + 1 : ℕ) * δ
    ∃ GA : POVM Word ι, ∃ GB : POVM Word κ, IsProjPOVM GA ∧ IsProjPOVM GB ∧
      (∀ w, ¬(∀ i, ∃ p : MvPolynomial (Fin (m + 1)) F, (∀ j, p.degreeOf j ≤ d) ∧
        ∀ x, w x i = MvPolynomial.eval x p) → GA.effect w = 0 ∧ GB.effect w = 0) ∧
      avg univ (fun x => MixedBlock.prob ρ GA (N.point x)
        (fun w b => b ≠ some (w x))) ≤ B ∧
      avg univ (fun x => MixedBlock.prob ρ (M.point x) GB
        (fun a w => a ≠ some (w x))) ≤ B ∧
      MixedBlock.prob ρ GA GB (· ≠ ·) ≤ B := by
  let e := balancedLabelPacking axis hBalanced
  let : Nonempty (Fin n) := ⟨(e (Classical.choice inferInstance)).2⟩
  have hs := simultaneous_individual_degree_raw hq hR hcl hρ hρ1 (M.reindex e) (N.reindex e)
    (fun l j y => hM (e.symm (j, l)) y) hN
  have hδ := rawIndividualVerifierReject_reindex ρ axis M N e
    (balancedLabelPacking_axis axis hBalanced)
  rw [hδ] at hs
  obtain ⟨GA, GB, hGA, hGB, hsup, hA, hB, hAB⟩ := hs
  refine ⟨GA, GB, hGA, hGB, ?_, hA, hB, hAB⟩
  intro w hw
  exact hsup w fun h => hw
    ((individualTuple_iff_polynomials (d := d) (by omega : D < Fintype.card F) w).mp h)

end Endpoint

end Papers.LowTotalDegree.Tuple

