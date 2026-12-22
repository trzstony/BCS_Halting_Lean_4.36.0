import NativeGroupPromiseGap
import NativeMarkedPresentationSyntax
import Papers.LowTotalDegree.BCSHalting.PolarCornerError
import Papers.LowTotalDegree.BCSHalting.HaltingMarkerRepresentation

/-! Regular representation proof adapted from the project's
FiniteRegularWordGap and MarkedPresentationEndpoint. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace HaltingLCS.NativeGroupPromiseDisjointGeneric
open Matrix Papers.LowTotalDegree.BCSHalting
open SlofstraSixRows (hsDistance)
open HaltingGroupWitness (value)
open PolarCornerError HaltingMarkerRepresentation
open MarkedPresentationEndpoint (relatorSet marked)
open HaltingLCSCodeNamedPresentation (freeWord freeWord_eval)
open NativeBasisParametricJoint (value_eq_cvy_eval)
open NativeActualRootPackets (RawInput)
open HaltingLCS.NativeHaltingLCSSpecification
open NativeFinitePresentationAlphabet (Alphabet liftRows liftMarker)
open scoped Matrix.Norms.Frobenius
noncomputable section
section Regular
variable {Q : Type} [Group Q] [Fintype Q] [DecidableEq Q]

theorem regular_trace_zero {g : Q} (hg : g ≠ 1) :
    Matrix.trace ((leftRegular g).permMatrix ℂ) = 0 := by
  rw [Matrix.trace_permutation]
  have he : Function.fixedPoints (leftRegular g) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x h
    change g * x = x at h
    exact hg (mul_right_cancel (h.trans (one_mul x).symm))
  rw [he, Set.ncard_empty, Nat.cast_zero]

theorem regular_word_distance {g : Q} (hg : g ≠ 1) :
    ‖(leftRegular g).permMatrix ℂ - (1 : Matrix Q Q ℂ)‖ /
      Real.sqrt (Fintype.card Q : ℝ) = Real.sqrt 2 := by
  let p := leftRegular g
  let A := p.permMatrix ℂ
  have hA : Aᴴ * A = 1 := by
    rw [show A = p.permMatrix ℂ from rfl, Matrix.conjTranspose_permMatrix,
      ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]
  have hB : ‖(1 : Matrix Q Q ℂ)‖ ^ 2 = Fintype.card Q := by
    rw [norm_sq_gram, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.trace_one,
      Complex.natCast_re]
  have hA' : ‖A‖ ^ 2 = Fintype.card Q := by
    rw [norm_sq_gram, hA, Matrix.trace_one, Complex.natCast_re]
  have ht : Matrix.trace A = 0 := regular_trace_zero hg
  have hD : ‖A - 1‖ ^ 2 = 2 * (Fintype.card Q : ℝ) := by
    rw [square_difference, hB, hA', Matrix.conjTranspose_one, Matrix.one_mul, ht, Complex.zero_re]
    ring
  have hn : (0 : ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos
  change ‖A - 1‖ / _ = _
  have hpos : 0 ≤ ‖A - 1‖ / Real.sqrt (Fintype.card Q : ℝ) := by positivity
  rw [← Real.sqrt_sq hpos, div_pow, hD, Real.sq_sqrt hn.le, mul_div_cancel_right₀ _ hn.ne']

end Regular

def regularUnitary (Q : Type) [Group Q] [Fintype Q] [DecidableEq Q] : Q →* unitary (Matrix Q Q ℂ) where
  toFun g := ⟨((HaltingMarkerRepresentation.leftRegular g)⁻¹).permMatrix ℂ, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul]
    simp⟩
  map_one' := by
    apply Subtype.ext
    change ((HaltingMarkerRepresentation.leftRegular (1 : Q))⁻¹).permMatrix ℂ = 1
    rw [map_one, inv_one, Matrix.permMatrix_one]
  map_mul' g h := by
    apply Subtype.ext
    change ((HaltingMarkerRepresentation.leftRegular (g * h))⁻¹).permMatrix ℂ =
      ((HaltingMarkerRepresentation.leftRegular g)⁻¹).permMatrix ℂ *
        ((HaltingMarkerRepresentation.leftRegular h)⁻¹).permMatrix ℂ
    rw [map_mul, _root_.mul_inv_rev, Matrix.permMatrix_mul]


theorem group_promise_disjoint {nq ns : ℕ}
    {eq : BinaryPairedPrefix.States ≃ Fin nq} {es : BinaryUniversalPrefix.Tape ≃ Fin ns}
    (p : RawInput) {α : ℚ} (hα : 0 ≤ α)
    (hYes : ∃ (G : Type) (_ : Group G) (_ : Finite G)
      (f : PresentedGroup (finiteRelators (eq := eq) (es := es) p) →* G),
      f (finiteMarker (eq := eq) (es := es) p) ≠ 1) :
    ¬ (∀ {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
      (u : Alphabet (outputData eq es p) → unitary (Matrix D D ℂ)),
      (∀ w ∈ (liftRows (outputData eq es p)).map Prod.fst, hsDistance (value u w) 1 ≤ (α : ℝ)) →
      hsDistance (value u (liftMarker (outputData eq es p))) 1 < 1/2) := by
  classical
  obtain ⟨G,gG,gF,f,hf⟩ := hYes
  let : Group G := gG
  let : Finite G := gF
  let : Fintype G := Fintype.ofFinite G
  let u : Alphabet (outputData eq es p) → unitary (Matrix G G ℂ) :=
    fun a => regularUnitary G (f (PresentedGroup.of a))
  have he (w : NativeCodeWeightedJoin.Word (Alphabet (outputData eq es p))) :
      value u w = regularUnitary G (f (PresentedGroup.mk (finiteRelators p) (freeWord w))) := by
    rw [value_eq_cvy_eval, ← freeWord_eval]
    exact (FreeGroup.lift_unique ((regularUnitary G).comp (f.comp (PresentedGroup.mk _)))
      (fun _ => rfl)).symm
  have hr : ∀ w ∈ (liftRows (outputData eq es p)).map Prod.fst,
      hsDistance (value u w) 1 ≤ (α : ℝ) := by
    intro w hw
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hw
    rw [he, PresentedGroup.one_of_mem (show freeWord r.1 ∈ finiteRelators p from ⟨r,hr,rfl⟩),
      map_one, map_one, hsDistance, sub_self, norm_zero, zero_div]
    exact_mod_cast hα
  intro hNo
  have hh := hNo u hr
  rw [he] at hh
  change ‖((leftRegular (f (finiteMarker p)))⁻¹).permMatrix ℂ -
      (1 : Matrix G G ℂ)‖ / Real.sqrt (Fintype.card G : ℝ) < 1 / 2 at hh
  rw [← map_inv, regular_word_distance (inv_ne_one.mpr hf)] at hh
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg (2 : ℝ)]
theorem group_list_promise_disjoint {I : Type} (L : List (NativeCodeWeightedJoin.Word I))
    (w : NativeCodeWeightedJoin.Word I) {α : ℚ} (hα : 0 ≤ α)
    (hYes : Papers.LowTotalDegree.BCSHalting.MarkedPresentationEndpoint.FiniteQuotient L w) :
    ¬ Papers.LowTotalDegree.BCSHalting.MarkedPresentationEndpoint.TracialObstruction L w α := by
  classical
  obtain ⟨G,gG,gF,f,_,hf⟩ := hYes
  let : Group G := gG
  let : Finite G := gF
  let : Fintype G := Fintype.ofFinite G
  let u : I → unitary (Matrix G G ℂ) :=
    fun a => regularUnitary G (f (PresentedGroup.of a))
  have he (w : NativeCodeWeightedJoin.Word (I)) :
      value u w = regularUnitary G (f (PresentedGroup.mk (relatorSet L) (freeWord w))) := by
    rw [value_eq_cvy_eval, ← freeWord_eval]
    exact (FreeGroup.lift_unique ((regularUnitary G).comp (f.comp (PresentedGroup.mk _)))
      (fun _ => rfl)).symm
  have hr : ∀ w ∈ L,
      hsDistance (value u w) 1 ≤ (α : ℝ) := by
    intro w hw
    rw [he, PresentedGroup.one_of_mem (show freeWord w ∈ relatorSet L from ⟨w,hw,rfl⟩),
      map_one, map_one, hsDistance, sub_self, norm_zero, zero_div]
    exact_mod_cast hα
  intro hNo
  have hh := hNo u hr
  change hsDistance (value u w) 1 < 1/2 at hh
  rw [he] at hh
  change ‖((leftRegular (f (marked L w)))⁻¹).permMatrix ℂ -
      (1 : Matrix G G ℂ)‖ / Real.sqrt (Fintype.card G : ℝ) < 1 / 2 at hh
  rw [← map_inv, regular_word_distance (inv_ne_one.mpr hf)] at hh
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg (2 : ℝ)]

/-- Every separating finite quotient gives a separating action on a finite ordinal. -/
theorem finite_quotient_permutation_witness {P : Type} [Group P] (w : P)
    (h : ∃ (G : Type) (_ : Group G) (_ : Finite G) (f : P →* G), f w ≠ 1) :
    ∃ n : ℕ, ∃ f : P →* Equiv.Perm (Fin n), f w ≠ 1 := by
  classical
  obtain ⟨G,gG,gF,f,hf⟩ := h
  let : Group G := gG
  let : Finite G := gF
  let : Fintype G := Fintype.ofFinite G
  let e := Fintype.equivFin G
  let g := (leftRegular (Q := G)).comp f
  let k : Equiv.Perm G ≃* Equiv.Perm (Fin (Fintype.card G)) :=
    { e.permCongr with
      map_mul' := by intro a b; ext x; simp [Equiv.permCongr, Equiv.equivCongr] }
  refine ⟨_,k.toMonoidHom.comp g,?_⟩
  intro he
  have hg : g w = 1 := k.injective (he.trans k.map_one.symm)
  have hv := congrArg (fun q : Equiv.Perm G => q (1 : G)) hg
  apply hf
  simpa [g,leftRegular] using hv

end
end HaltingLCS.NativeGroupPromiseDisjointGeneric
#print axioms HaltingLCS.NativeGroupPromiseDisjointGeneric.group_promise_disjoint

#print axioms HaltingLCS.NativeGroupPromiseDisjointGeneric.finite_quotient_permutation_witness
