module
public import Papers.LowTotalDegree.BCSHalting.CenterPolarErgodic
public import Papers.LowTotalDegree.BCSHalting.CornerCoordinateMatrix
public import Papers.LowTotalDegree.BCSHalting.TracialActionGeometry
import Mathlib.Tactic

/-! Transfer exact fixedness of bounded selected-center representatives
in the tracial quotient to asymptotic scalarity in the actual corner
coordinates. This uses the selected corner's normalized trace. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialPolarErgodic
open Filter Matrix Finset TracialMatrixQuotient TracialActionGeometry TracialCoordinateTrace
open TracialQuotientAction
open CornerBasisTransfer CornerCoordinateMatrix CornerWordTransport
open CenterSignRounding CenterMarkovBoundary CenterMarkovNormalized CenterBlockVariance
open HeldRestrictedKernel WeightedCutBoundary WeightedCutIteration
open WeightedCutGlobal WeightedAlmostErgodic
open scoped BigOperators Topology Matrix.Norms.Frobenius
variable {ι S : Type} [Fintype S] [Nonempty S]

def scalarSeq (dim : ι → ℕ) (a : ι → ℝ) (h : ∀ i, |a i| ≤ 1) : BSeq dim :=
  ⟨fun i => (a i : ℂ) • (1 : M dim i), 1, by positivity, fun i X => by
    simp only [smul_mul_assoc, mul_smul_comm, Matrix.mul_one,
      norm_smul, Complex.norm_real, Real.norm_eq_abs, one_mul]
    exact ⟨mul_le_of_le_one_left (norm_nonneg _) (h i),
      mul_le_of_le_one_left (norm_nonneg _) (h i)⟩⟩

theorem scalar_limit (dim : ι → ℕ) (Ω : Ultrafilter ι)
    (a : ι → ℝ) (ha : ∀ i, |a i| ≤ 1) :
    ∃ r : ℝ, ∃ hr : |r| ≤ 1,
      Tendsto (fun i => norm₂ dim i ((scalarSeq dim a ha).val i -
        (scalarSeq dim (fun _ => r) (fun _ => hr)).val i)) Ω (𝓝 0) := by
  have hS : Set.Icc (-1 : ℝ) 1 ∈ Ω.map a := by
    change ∀ᶠ i in (Ω : Filter ι), a i ∈ Set.Icc (-1 : ℝ) 1
    exact Eventually.of_forall fun i => abs_le.mp (ha i)
  obtain ⟨r, hr0, hr⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hS
  change Tendsto a (Ω : Filter ι) (𝓝 r) at hr
  have hr' : |r| ≤ 1 := abs_le.mpr hr0
  refine ⟨r, hr', ?_⟩
  have ht : Tendsto (fun i => |a i - r|) Ω (𝓝 0) := by
    simpa only [sub_self, abs_zero] using (hr.sub (tendsto_const_nhds (x := r))).abs
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun i => norm₂_nonneg _ _ _)
  intro i
  change norm₂ dim i ((a i : ℂ) • (1 : M dim i) - (r : ℂ) • (1 : M dim i)) ≤ _
  rw [← sub_smul, ← Complex.ofReal_sub]
  unfold norm₂
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_div_assoc]
  exact mul_le_of_le_one_right (abs_nonneg _) (norm₂_one_le dim i)

variable {J n : ι → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [∀ i, Nonempty (n i)]

theorem fixed_center_scalar (Ω : Ultrafilter ι)
    (A : ∀ i, Atoms (J i) (n i))
    (U : ∀ i, S → unitary (Matrix (n i) (n i) ℂ))
    (B : ∀ i, Finset (J i)) (f : ∀ i, J i → ℝ)
    (C : ∀ i, CornerCoordinates (cutProj (A i) (cutBits (B i))))
    (V : ∀ i, S → CornerUnitary (cutProj (A i) (cutBits (B i))))
    (Z : BSeq (fun i => rank (C i)))
    (hZ : ∀ i, Z.val i = coords (C i) (form (A i) (f i)))
    (hB : ∀ i, 0 < (cutProj (A i) (cutBits (B i))).trace.re)
    (hf : ∀ i t, |f i t| ≤ 1) (hs : ∀ i t, t ∉ B i → f i t = 0)
    {c : ℝ} (hc : 0 < c)
    (hex : ∀ᶠ i in (Ω : Filter ι),
      Expands (μ (A i)) (fun T => boundary (w (A i) (U i)) (cutBits T)) c (B i))
    (hExit : Tendsto (fun i => boundary (w (A i) (U i)) (cutBits (B i)) /
      cutMass (μ (A i)) (cutBits (B i))) Ω (𝓝 0))
    (p : ι → ℝ) (hp : Tendsto p Ω (𝓝 0))
    (hpU : ∀ i u, ‖(U i u : Matrix (n i) (n i) ℂ) * cutProj (A i) (cutBits (B i)) -
        (V i u).val‖ / Real.sqrt (cutProj (A i) (cutBits (B i))).trace.re ≤ p i)
    (hfixed : ∀ u,
      inner (embedUnits (fun i => rank (C i)) Ω
        (TracialUnitaryQuotient.q (Ω : Filter ι) (fun i => rank (C i))
          (fun i => cornerUnitary (C i) (V i u))))
        (TracialMatrixQuotient.q (fun i => rank (C i)) Ω Z) =
      TracialMatrixQuotient.q (fun i => rank (C i)) Ω Z) :
    ∃ r : ℝ, ∃ hr : |r| ≤ 1,
      TracialMatrixQuotient.q (fun i => rank (C i)) Ω Z =
      TracialMatrixQuotient.q (fun i => rank (C i)) Ω (scalarSeq _ (fun _ => r) (fun _ => hr)) := by
  let dim (i : ι) := rank (C i)
  let F (i : ι) := form (A i) (f i)
  let Q (i : ι) := cutProj (A i) (cutBits (B i))
  let δ (i : ι) (u : S) := ‖CornerLocalConjugation.comm (V i u).val (F i)‖ /
    Real.sqrt (Q i).trace.re
  have hf0 (i : ι) (j : J i) : cutBits (B i) j = false → f i j = 0 := by
    intro h
    apply hs
    simpa only [cutBits, decide_eq_false_iff_not] using h
  have hsupp (i : ι) : Q i * F i = F i ∧ F i * Q i = F i :=
    CenterPolarFixed.form_supported (A i) (cutBits (B i)) (f i) (hf0 i)
  have hδ (u : S) : Tendsto (fun i => δ i u) Ω (𝓝 0) := by
    have ht := (exactAction_mk_fixed dim Ω (fun i => cornerUnitary (C i) (V i u)) Z).1 (hfixed u)
    apply ht.congr'
    exact Eventually.of_forall fun i => by
      change norm₂ dim i (_ * Z.val i - Z.val i * _) = δ i u
      rw [hZ i]
      change ‖CornerLocalConjugation.comm (cornerUnitary (C i) (V i u)).val
        (coords (C i) (F i))‖ / Real.sqrt (dim i) = δ i u
      exact coords_comm_norm (C i) (F i) (hsupp i).1 (hsupp i).2 (V i u)
  let t (i : ι) : ℝ := ∑ u, δ i u
  have hδ₀ (i : ι) (u : S) : 0 ≤ δ i u := by dsimp [δ]; positivity
  have ht : Tendsto t Ω (𝓝 0) := by
    simpa only [t, Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun u _ => hδ u)
  have htu (i : ι) (u : S) : δ i u ≤ t i :=
    single_le_sum (fun s _ => hδ₀ i s) (mem_univ u)
  have hv := CenterPolarErgodic.polar_fixed_asymptotic_scalar J n A U B f V hB hf hs hc hex hExit
    p t hp ht hpU htu
  let a (i : ι) := cornerMean (A i) (cutBits (B i)) (f i)
  have ha (i : ι) : |a i| ≤ 1 := by
    have hM : 0 < cutMass (weight (A i)) (cutBits (B i)) := by rw [← trace_cut]; exact hB i
    have hn (j : J i) : 0 ≤ restrMass (weight (A i)) (cutBits (B i)) j :=
      restrMass_nonneg _ _ (weight_nonneg _) hM j
    change |∑ j, restrMass (weight (A i)) (cutBits (B i)) j * f i j| ≤ 1
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simp_rw [abs_mul, abs_of_nonneg (hn _)]
    exact (sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hf i j) (hn j))).trans_eq
      (by simp only [mul_one, restrMass_sum _ _ hM])
  have he : Tendsto (fun i => norm₂ dim i (Z.val i - (scalarSeq dim a ha).val i)) Ω (𝓝 0) := by
    have hroot := hv.sqrt
    simp only [Real.sqrt_zero] at hroot
    apply hroot.congr'
    exact Eventually.of_forall fun i => by
      have hL : Q i * (F i - (a i : ℂ) • Q i) = F i - (a i : ℂ) • Q i := by
        rw [Matrix.mul_sub, (hsupp i).1, mul_smul_comm]
        change _ - _ • (cutProj (A i) (cutBits (B i)) * cutProj (A i) (cutBits (B i))) = _
        rw [cutProj_sq]
      have hR : (F i - (a i : ℂ) • Q i) * Q i = F i - (a i : ℂ) • Q i := by
        rw [Matrix.sub_mul, (hsupp i).2, smul_mul_assoc]
        change _ - _ • (cutProj (A i) (cutBits (B i)) * cutProj (A i) (cutBits (B i))) = _
        rw [cutProj_sq]
      change Real.sqrt (‖F i - (a i : ℂ) • Q i‖ ^ 2 / (Q i).trace.re) =
        norm₂ dim i (Z.val i - (scalarSeq dim a ha).val i)
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), hZ i]
      change _ = ‖coords (C i) (F i) - (a i : ℂ) • (1 : M dim i)‖ / Real.sqrt (dim i)
      rw [← coords_cut (C i), ← coords_scalar, ← coords_sub, coords_norm (C i) _ hL hR]
  obtain ⟨r, hr, hlim⟩ := scalar_limit dim Ω a ha
  refine ⟨r, hr, (q_eq_iff dim Ω _ _).2 ?_⟩
  have hsum := he.add hlim
  simp only [add_zero] at hsum
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun i => norm₂_nonneg _ _ _) (fun i => by
      rw [show Z.val i - (scalarSeq dim (fun _ => r) (fun _ => hr)).val i =
        (Z.val i - (scalarSeq dim a ha).val i) +
          ((scalarSeq dim a ha).val i - (scalarSeq dim (fun _ => r) (fun _ => hr)).val i) by abel]
      exact norm₂_add _ _ _ _)

end Papers.LowTotalDegree.BCSHalting.TracialPolarErgodic
