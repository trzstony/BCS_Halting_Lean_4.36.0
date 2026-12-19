module

public import Papers.LowTotalDegree.BCSHalting.CenterFiniteTwirlLimit
import Mathlib.Tactic

/-! A coordinate-dependent finite twirl preserves the same two-sided
operator bound on bounded matrix sequences. No common bound on the
sizes of the coordinate families is used. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterBoundedTwirl
open Filter Matrix Finset TracialMatrixQuotient CenterSpectralContraction
open CenterFiniteTwirlLimit SlofstraSixRows
open scoped BigOperators Matrix.Norms.Frobenius

variable {ι : Type} (dim : ι → ℕ)
variable {S : ι → Type} [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
variable (V : ∀ i, S i → unitary (M dim i))

def avg (X : Seqs dim) : Seqs dim := fun i =>
  ((Fintype.card (S i) : ℝ)⁻¹) • ∑ s, conjugate (V i s) (X i)

theorem avg_bounded (X : BSeq dim) : Bounded dim (avg dim V X.val) := by
  obtain ⟨K, hK, hX⟩ := X.property
  refine ⟨K, hK, fun i Y => ?_⟩
  have hLeft (s : S i) : ‖conjugate (V i s) (X.val i) * Y‖ ≤ K * ‖Y‖ := by
    rw [conjugate, mul_assoc, mul_assoc, frobenius_unitary_mul, ← Unitary.coe_star]
    exact ((hX i ((star (V i s)).val * Y)).1).trans_eq
      (congrArg (K * ·) (frobenius_unitary_mul (star (V i s)) Y))
  have hRight (s : S i) : ‖Y * conjugate (V i s) (X.val i)‖ ≤ K * ‖Y‖ := by
    rw [conjugate, ← mul_assoc, ← mul_assoc, ← Unitary.coe_star, frobenius_mul_unitary]
    exact ((hX i (Y * (V i s).val)).2).trans_eq
      (congrArg (K * ·) (frobenius_mul_unitary (V i s) Y))
  constructor
  · rw [avg, smul_mul_assoc, sum_mul]
    have hn := norm_dist_of_average dim (S i) i (0 : M dim i) _
      (fun s => conjugate (V i s) (X.val i) * Y) rfl (K * ‖Y‖)
      (fun s => by simpa only [zero_sub, norm_neg] using hLeft s)
    simpa only [zero_sub, norm_neg] using hn
  · rw [avg, mul_smul_comm, mul_sum]
    have hn := norm_dist_of_average dim (S i) i (0 : M dim i) _
      (fun s => Y * conjugate (V i s) (X.val i)) rfl (K * ‖Y‖)
      (fun s => by simpa only [zero_sub, norm_neg] using hRight s)
    simpa only [zero_sub, norm_neg] using hn

def twirl (X : BSeq dim) : BSeq dim := ⟨avg dim V X.val, avg_bounded dim V X⟩

theorem eq_twirl_of_commute (l : Filter ι) (X : BSeq dim)
    (hcomm : ∀ s : ∀ i, S i,
      Commute (q dim l (unitaryMatrix dim (fun i => V i (s i)))) (q dim l X)) :
    q dim l X = q dim l (twirl dim V X) :=
  twirl_tendsto dim l V X (twirl dim V X) (fun _ => rfl) hcomm

end Papers.LowTotalDegree.BCSHalting.CenterBoundedTwirl
