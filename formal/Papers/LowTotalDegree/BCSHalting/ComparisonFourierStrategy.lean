module

public import Papers.LowTotalDegree.BCSHalting.TraceFourierMeasurement
public import Papers.LowTotalDegree.BCSHalting.UpstreamGame
import Mathlib.Tactic

/-! Exact extension-field Fourier effects make genuine POVMs in the same
mixed-state model as the repeated affine game. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.TraceCharacter

open QuantumParallelRepetition
open scoped ComplexOrder MatrixOrder Kronecker

variable {F I d : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] [Fintype I]
  [Fintype d] [DecidableEq d]

open Classical in
theorem exists_completed_povm (f : (I → F) → Matrix d d ℂ)
    (hf : ∀ x, star (f x) * f x ≤ 1) (a₀ : I → F) :
    ∃ M : POVM (I → F) d, ∀ a, star (coeff f a) * coeff f a ≤ M.effect a := by
  obtain ⟨M, hM⟩ := exists_completed_measurement f hf a₀
  exact ⟨⟨M.effect, fun a => Matrix.nonneg_iff_posSemidef.mp (M.nonneg a), M.sum_effect⟩, hM⟩

omit [Fintype d] [DecidableEq d] in
/-- Enlarging positive local effects enlarges their tensor product. -/
theorem kronecker_mono_effect {n m : Type}
    {A A' : Matrix n n ℂ} {B B' : Matrix m m ℂ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : A ≤ A') (hb : B ≤ B') :
    A ⊗ₖ B ≤ A' ⊗ₖ B' := by
  have hleft : A ⊗ₖ B ≤ A' ⊗ₖ B := by
    have he : A + (A' - A) = A' := by abel
    rw [← he, Matrix.add_kronecker]
    have hp := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr ha)).kronecker
      (Matrix.nonneg_iff_posSemidef.mp hB)
    exact le_add_of_nonneg_right (Matrix.nonneg_iff_posSemidef.mpr hp)
  have hright : A' ⊗ₖ B ≤ A' ⊗ₖ B' := by
    have he : B + (B' - B) = B' := by abel
    rw [← he, Matrix.kronecker_add]
    have hp := (Matrix.nonneg_iff_posSemidef.mp (hA.trans ha)).kronecker
      (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hb))
    exact le_add_of_nonneg_right (Matrix.nonneg_iff_posSemidef.mpr hp)
  exact hleft.trans hright

omit [Fintype d] [DecidableEq d] in
/-- Comparison of the Born masses uses the same density matrix. -/
theorem born_mono_effect {n m : Type} [Fintype n] [Fintype m]
    (ρ : DensityMatrix (n × m)) {A A' : Matrix n n ℂ} {B B' : Matrix m m ℂ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : A ≤ A') (hb : B ≤ B') :
    (Matrix.trace (ρ.matrix * (A ⊗ₖ B))).re ≤
      (Matrix.trace (ρ.matrix * (A' ⊗ₖ B'))).re := by
  classical
  exact sub_nonneg.mp (by
    simpa only [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] using
      trace_mul_posSemidef_nonneg ρ.positive (Matrix.nonneg_iff_posSemidef.mp
        (sub_nonneg.mpr (kronecker_mono_effect hA hB ha hb))))

omit [Fintype d] [DecidableEq d] in
open Classical in
/-- Completed Fourier effects dominate the accepted mass of the uncompleted
effects on the very same density matrix. This is the mass that appears as
the second factor in comparison-row Cauchy–Schwarz. -/
theorem fourier_accepting_mass_le_value
    {X Y J n m : Type} [Fintype X] [Fintype Y] [Fintype J]
    [Fintype n] [Fintype m]
    (G : Game X Y (I → F) (J → F)) (ρ : DensityMatrix (n × m))
    (A : X → (I → F) → Matrix n n ℂ) (B : Y → (J → F) → Matrix m m ℂ)
    (hA : ∀ x a, star (A x a) * A x a ≤ 1) (hB : ∀ y b, star (B y b) * B y b ≤ 1) :
    (∑ x, ∑ y, G.questionWeight x y * ∑ a, ∑ b,
      if G.predicate x y a b = true then
        (Matrix.trace (ρ.matrix *
          ((star (coeff (A x) a) * coeff (A x) a) ⊗ₖ
            (star (coeff (B y) b) * coeff (B y) b)))).re else 0) ≤ entangledValue G := by
  classical
  choose MA hMA using fun x => exists_completed_povm (A x) (hA x) 0
  choose MB hMB using fun y => exists_completed_povm (B y) (hB y) 0
  let S : Strategy G :=
    { Alice := n, Bob := m, state := ρ, aliceMeasurement := MA, bobMeasurement := MB }
  refine le_trans ?_ (le_csSup (winProbabilities_bddAbove G) ⟨S, rfl⟩)
  unfold Strategy.winProbability
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (G.weight_nonneg x y)
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  split
  · exact born_mono_effect ρ (star_mul_self_nonneg _) (star_mul_self_nonneg _) (hMA x a) (hMB y b)
  · exact le_rfl

omit [Fintype d] [DecidableEq d] in
open Classical in
/-- When acceptance is the graph of a map, the raw accepted mass is a single
sum over the free answer. No injectivity of the map is required. -/
theorem fourier_graph_mass_le_value
    {X Y J n m : Type} [Fintype X] [Fintype Y] [Fintype J]
    [Fintype n] [Fintype m]
    (G : Game X Y (I → F) (J → F)) (ρ : DensityMatrix (n × m))
    (f : X → Y → (I → F) → (J → F))
    (hG : ∀ x y a b, G.predicate x y a b = true ↔ b = f x y a)
    (A : X → (I → F) → Matrix n n ℂ) (B : Y → (J → F) → Matrix m m ℂ)
    (hA : ∀ x a, star (A x a) * A x a ≤ 1) (hB : ∀ y b, star (B y b) * B y b ≤ 1) :
    (∑ x, ∑ y, G.questionWeight x y * ∑ a,
      (Matrix.trace (ρ.matrix *
        ((star (coeff (A x) a) * coeff (A x) a) ⊗ₖ
          (star (coeff (B y) (f x y a)) * coeff (B y) (f x y a))))).re) ≤
      entangledValue G := by
  simpa only [hG, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using
    fourier_accepting_mass_le_value G ρ A B hA hB

end Papers.LowTotalDegree.BCSHalting.TraceCharacter
