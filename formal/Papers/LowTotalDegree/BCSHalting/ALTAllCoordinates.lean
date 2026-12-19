module

public import Papers.LowTotalDegree.BCSHalting.ALTCoordinateExpansion
import Mathlib.Tactic

/-! Total coordinate choices for ALT Theorem 4.3. Outside the large set
the pair is the identity and the partition consists of rank-one atoms. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTAllCoordinates

open Filter Matrix Round SlofstraSixRows ALTNormalizedCoarea ALTProjectionThreshold
open ALTRankOneRefinement ALTFiniteExpandingPartition ALTCoordinateExpansion
open ALTTracialTransition ALTTracialEnergy ALTActualGapSmoothing TracialHilbertAction
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius Topology

variable {d k : Type} [Fintype d] [DecidableEq d] [Fintype k] [Nonempty k]
local notation "M" => Matrix d d ℂ

theorem norm_one_sq : ‖(1 : M)‖ ^ 2 = Fintype.card d := by
  rw [frobenius_sq_trace, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.trace_one,
    Complex.natCast_re]

theorem unitary_identity_edit (U : unitary M) :
    ‖(U : M) - (1 : M)‖ ^ 2 / Fintype.card d ≤ 4 := by
  have h := norm_sub_le (U : M) (1 : M)
  have hU : ‖(U : M)‖ = ‖(1 : M)‖ := by
    simpa only [Matrix.mul_one] using frobenius_unitary_mul U (1 : M)
  rw [hU, ← two_mul] at h
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, norm_one_sq] at h2
  by_cases h0 : Fintype.card d = 0
  · simp [h0]
  · have hd : (0 : ℝ) < Fintype.card d := by exact_mod_cast Nat.pos_of_ne_zero h0
    apply (div_le_iff₀ hd).mpr
    linarith only [h2]

omit [Nonempty k] in
theorem identity_fallback (U : k → unitary M) (gap : ℝ) :
    Nonempty (ExpandingPartition U gap (8 * (Fintype.card k : ℝ))) := by
  let W : k × Bool → unitary M := fun _ => 1
  have hP : IsProj (1 : M) := ⟨Matrix.conjTranspose_one, Matrix.mul_one _⟩
  have hW (j : k × Bool) : (W j : M) * 1 = 1 ∧ (1 : M) * (W j : M) = 1 := by
    simp [W]
  obtain ⟨A, hA, hO, hS, hU, hGap⟩ := refined_identity_corner W 1 hP hW gap
  let P : Fin 0 ⊕ Fin (1 : M).rank → M := Sum.elim Fin.elim0 A
  refine ⟨⟨0, (1 : M).rank, P, ?_, ?_, ?_, W, ?_, ?_, ?_⟩⟩
  · intro i
    rcases i with i | i
    · exact i.elim0
    · exact (hA i).1
  · intro i l hi
    rcases i with i | i
    · exact i.elim0
    rcases l with l | l
    · exact l.elim0
    · exact hO i l (fun h => hi (congrArg Sum.inr h))
  · rw [Fintype.sum_sum_type]
    change (∑ _ : Fin 0, _) + (∑ i, A i) = 1
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, hS]
  · intro j i
    rcases i with i | i
    · exact i.elim0
    · exact (hU j i).1.trans (hU j i).2.symm
  · have h := Finset.sum_le_sum (s := (Finset.univ : Finset (k × Bool))) fun j _ =>
      unitary_identity_edit (U j.1)
    have hh : (∑ _ : k × Bool, (4 : ℝ)) = 8 * (Fintype.card k : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
        nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
      ring
    rwa [hh] at h
  · intro i _ X hLX hRX
    rcases i with i | i
    · exact i.elim0
    · exact hGap i X hLX hRX

theorem actual_all_coordinates (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ) (U : k → Units dim)
    (κ : ℝ) (hκ : 0 < κ) (hκ' : κ ≤ 1) (hΩ : (↑Ω : Filter ℕ) ≤ atTop)
    (hdim : ∀ᶠ i in (↑Ω : Filter ℕ), 0 < dim i)
    (hg : ∀ x ∈ (HilbertFixedProjection.fixedSubspace (isoFamily dim Ω U))ᗮ,
      κ * ‖x‖ ^ 2 ≤ completedEnergy dim Ω U x) :
    ∃ β : ℕ → ℝ, Tendsto β Ω (𝓝 0) ∧
      ∀ i, Nonempty (ExpandingPartition (fun j => U j i) (κ ^ 2 / 2 ^ (28 : ℕ)) (β i)) := by
  classical
  obtain ⟨b, hb, hGood⟩ := actual_eventual_expansion dim Ω U κ hκ hκ' hΩ hdim hg
  let G (i : ℕ) :=
    Nonempty (ExpandingPartition (fun j => U j i) (κ ^ 2 / 2 ^ (28 : ℕ)) (b i))
  let β (i : ℕ) := if G i then b i else 8 * (Fintype.card k : ℝ)
  have he : ∀ᶠ i in (↑Ω : Filter ℕ), b i = β i := hGood.mono fun i hi =>
    (ite_eq_left (show G i from hi)).symm
  refine ⟨β, hb.congr' he, fun i => ?_⟩
  by_cases hi : G i
  · rw [show β i = b i from ite_eq_left hi]
    exact hi
  · rw [show β i = 8 * (Fintype.card k : ℝ) from ite_eq_right hi]
    exact identity_fallback _ _

end Papers.LowTotalDegree.BCSHalting.ALTAllCoordinates
