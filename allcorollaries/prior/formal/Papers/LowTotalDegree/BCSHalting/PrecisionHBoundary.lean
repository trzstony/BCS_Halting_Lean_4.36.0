module

public import Papers.LowTotalDegree.BCSHalting.PrecisionHSelected
public import Papers.LowTotalDegree.BCSHalting.TracialActionGeometry
import Mathlib.Tactic

/-! Uniform limiting commutation of signed block projections with
the fixed H generators implies the summed H-polar cost vanishes. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionHBoundary

open Filter Matrix Finset Cslib.BitString
open UniformWordMatrix UniformWordProjections EffectiveConjugationError
open TracialMatrixQuotient TracialActionGeometry
open scoped Topology BigOperators Matrix.Norms.Frobenius ComplexOrder

variable {N : ℕ → ℕ} {Y : ℕ → Type} [∀ i, Fintype (Y i)]
variable (Q : ∀ i, Y i → M N i)

def signedBlocks (hp : ∀ i, Partition (Q i)) (σ : ∀ i, Y i → Bool) : BSeq N :=
  ⟨(fun i => weighted (Q i) (fun y => signVal (σ i y))), ⟨1, zero_le_one, fun i X => by
    have hc := weighted_contraction (hp i) (fun y => signVal (σ i y))
      (fun y => (signVal_sq (σ i y)).le)
    exact ⟨by simpa only [one_mul] using left_contraction _ X hc.1,
      by simpa only [one_mul] using right_contraction _ X hc.2⟩⟩⟩

variable (l : Filter ℕ) (hp : ∀ i, Partition (Q i))

open scoped Classical in
omit hp in
theorem mean_signed_sq (i : ℕ) (U : M N i) :
    (𝔼 σ : Y i → Bool,
      ‖derivative U (weighted (Q i) (fun y => signVal (σ y)))‖ ^ 2) =
      ∑ y, ‖derivative U (Q i y)‖ ^ 2 := by
  unfold weighted
  simp_rw [map_sum, map_smul]
  exact expect_norm_sum_signVal_smul_sq (fun y => derivative U (Q i y))

variable {I : Type} [Fintype I]

set_option maxHeartbeats 900000 in
-- Select each finite coordinate maximizer before taking the limit.
theorem energy_from_commuting_signed (U : I → TracialUnitaryQuotient.Seqs N)
    (hComm : ∀ σ j, Commute (q N l (unitaryMatrix N (U j))) (q N l (signedBlocks Q hp σ))) :
    Tendsto (fun i => ∑ y, ∑ j, ‖derivative (U j i).val (Q i y)‖ ^ 2) l (𝓝 0) := by
  classical
  have hchoose (j : I) (i : ℕ) :
      ∃ t : Y i → Bool, ∀ σ : Y i → Bool,
        ‖derivative (U j i).val (weighted (Q i) (fun y => signVal (σ y)))‖ ^ 2 ≤
          ‖derivative (U j i).val (weighted (Q i) (fun y => signVal (t y)))‖ ^ 2 := by
    obtain ⟨t, _, ht⟩ := exists_max_image univ (fun σ : Y i → Bool =>
      ‖derivative (U j i).val (weighted (Q i) (fun y => signVal (σ y)))‖ ^ 2) univ_nonempty
    exact ⟨t, fun σ => ht σ (mem_univ _)⟩
  choose t ht using hchoose
  have hEnergy (j : I) : Tendsto (fun i => ∑ y, ‖derivative (U j i).val (Q i y)‖ ^ 2) l (𝓝 0) := by
    have hmax := (commute_iff_vanishing N l (unitaryMatrix N (U j)) (signedBlocks Q hp (t j))).mp
      (hComm (t j) j)
    have hmax' : Tendsto (fun i =>
        ‖derivative (U j i).val (weighted (Q i) (fun y => signVal (t j i y)))‖ ^ 2) l (𝓝 0) := by
      have hh := hmax.pow 2
      simp only [zero_pow (by decide : 2 ≠ 0)] at hh
      simp only [norm_derivative, Fintype.card_fin]
      exact hh
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmax'
      (fun i => sum_nonneg (fun _ _ => sq_nonneg _))
    intro i
    change (∑ y, ‖derivative (U j i).val (Q i y)‖ ^ 2) ≤ _
    rw [← mean_signed_sq Q i (U j i).val]
    have hmean := Finset.expect_le_expect (s := (univ : Finset (Y i → Bool)))
      (fun σ _ => ht j i σ)
    simpa only [Fintype.expect_const] using hmean
  have he := tendsto_finsetSum univ (fun j (_ : j ∈ univ) => hEnergy j)
  simpa only [Finset.sum_const_zero, Finset.sum_comm (s := (univ : Finset I)) (t := univ)] using he

end Papers.LowTotalDegree.BCSHalting.PrecisionHBoundary
