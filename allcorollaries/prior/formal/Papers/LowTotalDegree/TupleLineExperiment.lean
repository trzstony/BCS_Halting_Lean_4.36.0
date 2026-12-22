module

public import Papers.LowTotalDegree.TupleBlock
public import Papers.LowTotalDegree.TupleSampling
public import Papers.LowTotalDegree.BCSHalting.RecoveryBlockMixture
import Mathlib.Tactic

/-! Same-state strategy transport from the manuscript's labeled line branch to the
uniform-line block experiment. No projectivity assumption on the raw line answers. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset EndToEnd DiagonalSampling Matrix Cslib.Quantum FilterIteration BCSHalting
open BCSHalting.RecoveryTripleDesign (uniformPOVM prob_uniformPOVM)
open scoped ComplexOrder

variable {F I : Type} [Field F] [Fintype F] [DecidableEq F]
  [Fintype I] [DecidableEq I] {m d : ℕ}
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local notation "Pt" => (Fin m → F)
local notation "Sym" => (I → F)
local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ

/-- Alice's uniform mixture over the raw nonzero directions available on her line.
Unsupported lines can be given any fixed answer. -/
noncomputable def averageDirections
    (M : Finset Pt → Pt → POVM (Pt → Sym) ι) (s : Finset Pt) : POVM (Pt → Sym) ι :=
  if hs : (lineDirs s).Nonempty then uniformPOVM _ hs (M s) else POVM.const (fun _ _ => 0)

theorem averageDirections_legal (M : Finset Pt → Pt → POVM (Pt → Sym) ι)
    (hM : ∀ s v, v ∈ lineDirs s → ∀ g, ¬Legal (tupleCode F I m d) s g →
      (M s v).effect g = 0)
    (s : Finset Pt) (hs : lineLaw s ≠ 0) (g : Pt → Sym)
    (hg : ¬Legal (tupleCode F I m d) s g) :
    (averageDirections M s).effect g = 0 := by
  have hs' : s ∈ (lines : Finset (Finset Pt)) := by
    by_contra h
    exact hs (by simp [lineLaw, h])
  have hn : (lineDirs s).Nonempty := card_pos.mp (by
    rw [lineDirs_card hs']
    have := two_le_card_F (F := F)
    omega)
  simp only [averageDirections, dite_eq_left hn, uniformPOVM]
  rw [sum_eq_zero (fun _ hv => hM _ _ hv _ hg), smul_zero]

/-- Conditional raw test loss on a fixed seed, with the comparison omitted at zero. -/
noncomputable def labeledLineLoss (ρ : Density) (M : Finset Pt → Pt → POVM (Pt → Sym) ι)
    (B : Pt → POVM Sym κ) : ℝ :=
  avg univ fun x : Pt => avg univ fun v : Pt => if v = 0 then 0 else
    MixedBlock.prob ρ (M (line x v) v) (B x) (fun a b => a x ≠ b)

theorem labeledLineLoss_eq (hm : 0 < m) (ρ : Density)
    (M : Finset Pt → Pt → POVM (Pt → Sym) ι) (B : Pt → POVM Sym κ) :
    labeledLineLoss ρ M B =
      (1 - ((Fintype.card F : ℝ) ^ m)⁻¹) * MixedBlock.loss ρ lineLaw (averageDirections M) B := by
  classical
  unfold labeledLineLoss
  rw [rawAvg_labeled hm (fun s v x => MixedBlock.prob ρ (M s v) (B x) (fun a b => a x ≠ b))]
  congr 1
  unfold uniformLineAvg MixedBlock.loss
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => ?_
  by_cases hs : s ∈ (lines : Finset (Finset Pt))
  · have hn : (lineDirs s).Nonempty := card_pos.mp (by
      rw [lineDirs_card hs]
      have := two_le_card_F (F := F)
      omega)
    let err : Pt → ℝ := fun x => ∑ v ∈ lineDirs s,
      MixedBlock.prob ρ (M s v) (B x) (fun a b => a x ≠ b)
    simp only [queryWeight, avg, averageDirections, dite_eq_left hn, prob_uniformPOVM]
    change lineLaw s * ((∑ x ∈ s, err x / (lineDirs s).card) / s.card) =
      ∑ x : Pt, lineLaw s * ((if x ∈ s then (1 : ℝ) else 0) / s.card) *
        (((lineDirs s).card : ℝ)⁻¹ * err x)
    rw [Finset.sum_div, Finset.mul_sum]
    have he (x : Pt) :
        lineLaw s * ((if x ∈ s then (1 : ℝ) else 0) / s.card) *
          (((lineDirs s).card : ℝ)⁻¹ * err x) =
          if x ∈ s then lineLaw s * ((err x / (lineDirs s).card) / s.card) else 0 := by
      split_ifs
      · simp only [div_eq_mul_inv, one_mul]
        ring
      · simp
    simp only [he, ← sum_filter, filter_mem_eq_inter, univ_inter]
  · simp [queryWeight, lineLaw, hs]

/-- With the manuscript's unchanged state and original spaces, the line branch itself
suffices to decode a projective tuple at cost (2 K_{6R}) times its loss. -/
theorem simultaneous_labeled_total_degree (hm : 1 ≤ m) (hq : 2 * d + 1 ≤ Fintype.card F)
    {R : ℝ} (hR : 1 ≤ R) (hcl : EndToEnd.Classical (EndToEnd.code F m d) lineLaw R)
    {ρ : Density} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (M : Finset Pt → Pt → POVM (Pt → Sym) ι) (B : Pt → POVM Sym κ)
    (hM : ∀ s v, v ∈ lineDirs s → ∀ g, ¬Legal (tupleCode F I m d) s g →
      (M s v).effect g = 0) :
    MixedBlock.ThreeBounds ρ (tupleCode F I m d) lineLaw (averageDirections M) B
      (sharpBlockConstant (6 * R)) (2 * labeledLineLoss ρ M B) := by
  have h := simultaneous_total_degree hm hq hR hcl hρ hρ1 _ B (averageDirections_legal M hM)
  obtain ⟨P, Q, hP, hQ, hPC, hQC, h₁, h₂, h₃⟩ := h
  have hu : 0 ≤ MixedBlock.loss ρ lineLaw (averageDirections M) B := by
    unfold MixedBlock.loss
    refine sum_nonneg fun j _ => mul_nonneg (query_nonneg (lineLaw_isPairLaw hm) j) ?_
    classical
    unfold MixedBlock.prob
    exact sum_nonneg fun a _ => sum_nonneg fun b _ => by
      split
      · exact Comparison.re_trace_mul_nonneg (( (averageDirections M j.1).posSemidef a).kronecker
          ((B j.2).posSemidef b)) hρ
      · exact le_rfl
  have ht : MixedBlock.loss ρ lineLaw (averageDirections M) B ≤ 2 * labeledLineLoss ρ M B := by
    rw [labeledLineLoss_eq hm]
    have hh := mul_le_mul_of_nonneg_right (raw_nonzero_mass_ge_half (F := F) hm) hu
    linarith
  have hK : 0 ≤ sharpBlockConstant (6 * R) := by
    unfold sharpBlockConstant
    have ht' : 0 ≤ (2 : ℝ) ^ 122 := by positivity
    have hh : 0 ≤ (1 + 6 * R) * (2 : ℝ) ^ 122 := mul_nonneg (by linarith) ht'
    linarith
  have hb := mul_le_mul_of_nonneg_left ht hK
  exact ⟨P, Q, hP, hQ, hPC, hQC, h₁.trans hb, h₂.trans hb, h₃.trans hb⟩

end Papers.LowTotalDegree.Tuple
