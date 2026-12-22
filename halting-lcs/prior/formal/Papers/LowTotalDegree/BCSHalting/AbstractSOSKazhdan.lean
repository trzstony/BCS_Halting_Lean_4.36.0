module

public import Papers.LowTotalDegree.BCSHalting.AbstractSOSComputable
public import Papers.LowTotalDegree.BCSHalting.HilbertFixedProjection
import Papers.LowTotalDegree.BCSHalting.CenterRankExpectationTransport
import Mathlib.Tactic

/-! The literal effective commutator lemma for finite generators of an
arbitrary Kazhdan group with a total computable word problem. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.AbstractSOSKazhdan

open AbstractSOSCompiler AbstractSOSComputable HilbertFixedProjection
open HaltingGroupWitness (Word value)
open PrimitiveGaussianCodes (RatCode ratValue denominator)
open MatrixSOSEffectiveCertificate SlofstraSixRows
open scoped BigOperators Matrix MatrixOrder ComplexOrder

variable {I G : Type} [Group G]

/-- The Kazhdan inequality on the orthogonal complement of invariant vectors
for this fixed generating family. Zero residuals need no nonempty generator. -/
def OrthogonalGap (gen : I → G) (κ : ℝ) : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    ∀ (π : G →* (H ≃ₗᵢ[ℂ] H)) (ξ : H),
      ξ ∈ (fixedSubspace (fun g => (π g).toLinearIsometry))ᗮ → ξ ≠ 0 →
        ∃ i, κ * ‖ξ‖ ≤ ‖π (gen i) ξ - ξ‖

def generatingWords (k : ℕ) : List (Word (Fin k)) :=
  List.ofFn fun i => [(i, false)]

theorem sum_generatingWords {R : Type} [AddCommMonoid R] (k : ℕ)
    (F : Word (Fin k) → R) :
    (∑ j : Fin (generatingWords k).length, F ((generatingWords k).get j)) =
      ∑ i : Fin k, F [(i, false)] := by
  rw [← List.sum_ofFn]
  simp only [List.get_eq_getElem]
  rw [List.ofFn_getElem_eq_map, generatingWords, List.map_ofFn, List.sum_ofFn]
  rfl

theorem displacement_of_gap {k : ℕ} (gen : Fin k → G) (κ : ℝ)
    (hκ : 0 < κ) (hGap : OrthogonalGap gen κ) (w : Word (Fin k)) (C : RatCode)
    (hC : 4 / κ ^ 2 ≤ (ratValue C : ℝ)) :
    DisplacementBound gen (generatingWords k) w C := by
  intro H _ _ _ π ξ
  let U := fun g => (π g).toLinearIsometry
  let v := expectation U ξ
  have hfix : ∀ g, π g v = v := expectation_fixed U ξ
  rw [sum_generatingWords k (fun w => ‖π (value gen w) ξ - ξ‖ ^ 2)]
  simp only [show ∀ i, value gen [(i, false)] = gen i by intro i; simp]
  let E := ∑ i : Fin k, ‖π (gen i) ξ - ξ‖ ^ 2
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hres : ξ - v = 0
  · have hv : ξ = v := sub_eq_zero.mp hres
    have hz : π (value gen w) ξ = ξ := by rw [hv]; exact hfix _
    have hn : 0 ≤ (ratValue C : ℝ) := (by positivity : 0 ≤ 4 / κ ^ 2).trans hC
    rw [hz, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg hn hE
  have hlower := hGap H π (ξ - v) (expectation_residual_orthogonal U ξ) hres
  have hUpper (i : Fin k) : ‖π (gen i) ξ - ξ‖ ≤ Real.sqrt E :=
    (Real.le_sqrt (norm_nonneg _) hE).mpr
      (Finset.single_le_sum (fun j _ => sq_nonneg ‖π (gen j) ξ - ξ‖) (Finset.mem_univ i))
  have hd := KazhdanDisplacement.displacement_bound (fun g => π g) gen ξ v hfix
    κ (Real.sqrt E) hκ hlower hUpper (value gen w)
  calc
    ‖π (value gen w) ξ - ξ‖ ^ 2 ≤ (2 * Real.sqrt E / κ) ^ 2 := by gcongr
    _ = (4 / κ ^ 2) * E := by rw [div_pow, mul_pow, Real.sq_sqrt hE]; ring
    _ ≤ (ratValue C : ℝ) * E := mul_le_mul_of_nonneg_right hC hE

/-- Positive rationals in the exact runtime numerator/denominator representation. -/
abbrev PositiveCode := {r : RatCode // r.2.1 < r.1}

instance : Primcodable PositiveCode :=
  Primcodable.subtype (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd) Primrec.fst)

theorem positive_value (b : PositiveCode) : 0 < ratValue b.val := by
  have hnum : (0 : ℚ) < (b.val.1 : ℚ) - (b.val.2.1 : ℚ) :=
    sub_pos.mpr (by exact_mod_cast b.property)
  exact div_pos hnum (by unfold denominator; positivity)

theorem positive_code_of_rat (b : ℚ) (hb : 0 < b) :
    ∃ r : PositiveCode, ratValue r.val = b := by
  let r := PrimitiveGaussianCodes.ofRat b
  have hv : ratValue r = b := PrimitiveGaussianCodes.ratValue_ofRat b
  have hD : (0 : ℚ) < denominator r := by unfold denominator; positivity
  have hr : (0 : ℚ) < (r.1 : ℚ) - (r.2.1 : ℚ) := by
    apply (div_pos_iff_of_pos_right hD).mp
    change 0 < ratValue r
    rwa [hv]
  exact ⟨⟨r, by exact_mod_cast (sub_pos.mp hr)⟩, hv⟩

open scoped Matrix.Norms.L2Operator in
/-- On square matrices the manuscript's usual operator contraction condition
also gives the adjoint-side positive inequality used by the proof. -/
theorem contraction_adjoint {m : Type} [Fintype m] [DecidableEq m]
    (X : Matrix m m ℂ) (hX : (1 - Xᴴ * X).PosSemidef) :
    (1 - X * Xᴴ).PosSemidef := by
  have hx₀ : (0 : Matrix m m ℂ) ≤ Xᴴ * X :=
    (Matrix.posSemidef_conjTranspose_mul_self _).nonneg
  have hx₁ : ‖Xᴴ * X‖ ≤ 1 :=
    (CStarAlgebra.norm_le_one_iff_of_nonneg _ hx₀).2 (Matrix.le_iff.mpr hX)
  rw [Matrix.l2_opNorm_conjTranspose_mul_self, ← pow_two, pow_le_one_iff_of_nonneg
    (norm_nonneg _) (by decide : 2 ≠ 0)] at hx₁
  have hy : ‖Xᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  have hy₀ : (0 : Matrix m m ℂ) ≤ (Xᴴ)ᴴ * Xᴴ :=
    (Matrix.posSemidef_conjTranspose_mul_self _).nonneg
  have hy₁ : ‖(Xᴴ)ᴴ * Xᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose_mul_self, ← pow_two]
    exact pow_le_one₀ (norm_nonneg _) hy
  have hY := Matrix.le_iff.mp ((CStarAlgebra.norm_le_one_iff_of_nonneg _ hy₀).1 hy₁)
  simpa only [Matrix.conjTranspose_conjTranspose] using hY

open scoped Matrix.Norms.Frobenius in
/-- The effective commutator lemma. Only the fixed generating family,
its Kazhdan gap, and an ordinary computable word problem are assumed.
Every beta has an exact positive rational code. -/
theorem effectiveCommutator {k : ℕ} (gen : Fin k → G)
    (hgen : Subgroup.closure (Set.range gen) = ⊤)
    (κ : ℝ) (hκ : 0 < κ) (hGap : OrthogonalGap gen κ)
    (decideIdentity : Word (Fin k) → Bool) (hdecComp : Computable decideIdentity)
    (hdec : ∀ w, decideIdentity w = true ↔ value gen w = 1) :
    ∃ C : ℕ, ∃ out : Word (Fin k) × PositiveCode → List (Word (Fin k)) × RatCode,
      Computable out ∧ ∀ a,
        (∀ r ∈ (out a).1, value gen r = 1) ∧ 0 < ratValue (out a).2 ∧
        ∀ (m : Type) [Fintype m] [DecidableEq m]
          (U : Fin k → unitary (Matrix m m ℂ)) (X : Matrix m m ℂ),
          (1 - Xᴴ * X).PosSemidef →
          (∀ r ∈ (out a).1, hsDistance (value U r) 1 ≤ (ratValue (out a).2 : ℝ)) →
          commutatorNorm (value U a.1) X ^ 2 ≤
            (C : ℝ) * (∑ i, commutatorNorm (U i) X ^ 2) + (ratValue a.2.val : ℝ) := by
  obtain ⟨C, hC⟩ := exists_nat_gt (4 / κ ^ 2)
  let c : RatCode := (C,0,0)
  have hCode : (ratValue c : ℝ) = C := by simp [c, ratValue, denominator]
  let S := generatingWords k
  let eq := eqOfWordProblem decideIdentity
  have he := eqOfWordProblem_spec gen decideIdentity hdec
  have hsurj := value_surjective gen hgen
  have hB (w : Word (Fin k)) : DisplacementBound gen S w c :=
    displacement_of_gap gen κ hκ hGap w c (by rw [hCode]; exact hC.le)
  let out := fun a : Word (Fin k) × PositiveCode =>
    compile gen hsurj eq he S a.1 c a.2.val (positive_value a.2) (hB a.1)
  refine ⟨C, out, ?_, ?_⟩
  · exact AbstractSOSComputable.compile_computable gen hsurj eq he
      (eqOfWordProblem_comp _ hdecComp) (fun _ => S) Prod.fst (fun _ => c)
      (fun a : Word (Fin k) × PositiveCode => a.2.val)
      (Primrec.const _) Primrec.fst (Primrec.const _) (Primrec.subtype_val.comp Primrec.snd)
      (fun a => positive_value a.2) (fun a => hB a.1)
  · intro a
    refine ⟨compile_true gen hsurj eq he S a.1 c _ _ _,
      compile_positive gen hsurj eq he S a.1 c _ _ _, ?_⟩
    intro m _ _ U X hl ht
    have hb := compile_bound gen hsurj eq he S a.1 c _ (positive_value a.2) (hB a.1)
      U X hl (contraction_adjoint X hl) ht
    rw [hCode] at hb
    change _ ≤ _ * (∑ j : Fin (generatingWords k).length,
      commutatorNorm (value U ((generatingWords k).get j)) X ^ 2) + _ at hb
    rw [sum_generatingWords k (fun w => commutatorNorm (value U w) X ^ 2)] at hb
    simpa using hb

end Papers.LowTotalDegree.BCSHalting.AbstractSOSKazhdan
