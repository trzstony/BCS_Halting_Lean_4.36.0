import NativeRevisionGroupSearch
import Mathlib.Analysis.Matrix.Order

/-! RE recognition and disjointness for the exact numeric length-three
group promise. The regular finite-group representation argument is the
prior group-list certificate, using only its two elementary trace identities
instead of importing the entire previous halting compiler. -/
namespace HaltingLCS.NativeRevisionGroupSplit

open Papers.LowTotalDegree.BCSHalting Matrix
open SlofstraSixRows HaltingMarkerRepresentation BaseRestrictionGap
open scoped Matrix.Norms.Frobenius ComplexOrder MatrixOrder
open Turing.MultiTapeTM ComputableInPolyTime

section Trace

variable {n : Type} [Fintype n] [DecidableEq n]

private theorem norm_sq_gram (A : Matrix n n ℂ) : ‖A‖ ^ 2 = (Matrix.trace (Aᴴ * A)).re := by
  rw [frobenius_eq_sqrt_trace, Real.sq_sqrt]
  exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self A).trace_nonneg).1

private theorem square_difference (A B : Matrix n n ℂ) :
    ‖A - B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * (Matrix.trace (Bᴴ * A)).re := by
  simp only [norm_sq_gram, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.trace_sub, Complex.sub_re]
  have he : (Aᴴ * B)ᴴ = Bᴴ * A := by simp
  rw [← he, Matrix.trace_conjTranspose]
  simp only [Complex.star_def, Complex.conj_re]
  ring
end Trace

section Regular
variable {Q : Type} [Group Q] [Fintype Q] [DecidableEq Q]

private theorem regular_trace_zero {g : Q} (hg : g ≠ 1) :
    Matrix.trace ((leftRegular g).permMatrix ℂ) = 0 := by
  rw [Matrix.trace_permutation]
  have he : Function.fixedPoints (leftRegular g) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x h
    change g * x = x at h
    exact hg (mul_right_cancel (h.trans (one_mul x).symm))
  rw [he, Set.ncard_empty, Nat.cast_zero]

private theorem regular_word_distance {g : Q} (hg : g ≠ 1) :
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

private def regularUnitary (Q : Type) [Group Q] [Fintype Q] [DecidableEq Q] :
    Q →* unitary (Matrix Q Q ℂ) where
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

theorem group_obstruction_disjoint {p : Wire} {α : ℚ} (hα : 0 ≤ α)
    (hYes : finiteQuotient p.2.1 p.2.2) : ¬ RawObstruction p α := by
  classical
  obtain ⟨G,gG,gF,f,_,hf⟩ := hYes
  let : Group G := gG
  let : Finite G := gF
  let : Fintype G := Fintype.ofFinite G
  obtain ⟨hr,hm⟩ := quotient_assignment p.2.1 p.2.2 f hf
  let u : ℕ → G := fun a => f (PresentedGroup.of a)
  let v := regularUnitary G ∘ u
  have he (w : Word ℕ) : ev v w = regularUnitary G (ev u w) := (ev_hom _ _ _).symm
  have hrows : ∀ w ∈ p.2.1, hsDistance (ev v w) 1 ≤ (α : ℝ) := by
    intro w hw
    rw [he,show ev u w = 1 from hr w hw,map_one,hsDistance,sub_self,norm_zero,zero_div]
    exact_mod_cast hα
  intro hNo
  have hh := hNo v hrows
  rw [he] at hh
  change ‖((leftRegular (ev u p.2.2))⁻¹).permMatrix ℂ - (1 : Matrix G G ℂ)‖ /
      Real.sqrt (Fintype.card G : ℝ) < 1/2 at hh
  have hne : ev u p.2.2 ≠ 1 := hm
  rw [← map_inv, regular_word_distance (inv_ne_one.mpr hne)] at hh
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg (2 : ℝ)]

theorem accepts_positive {k : ℕ} {p : Wire} (h : RawYes k p) : Search.AcceptsRaw p :=
  (Search.accepts_iff_raw_quotient h.1).mpr h.2

theorem rejects_negative {k : ℕ} {p : Wire} {α : ℚ} (hα : 0 ≤ α)
    (h : RawNo k α p) : ¬ Search.AcceptsRaw p := by
  intro hc
  exact group_obstruction_disjoint hα ((Search.accepts_iff_raw_quotient h.1).mp hc) h.2

/-- Complete length-three group promise once the input compiler gives
a length-five RE-hard marked-group promise. This proves RE membership
by the prior finite-permutation certificate checker and provides the
polynomial length-three reduction for every RE language. -/
theorem re_complete_three_of_old (α : ℚ) (hα : 0 < α)
    (hard : ∀ P : List Bool → Prop, REPred P → ∃ f : List Bool → Wire,
      ComputableInPolyTime f encBits encWire ∧
      ∀ x, (P x → RawYes 5 (f x)) ∧ (¬ P x → RawNo 5 α (f x))) :
    0 < α/3 ∧ REPred Search.AcceptsRaw ∧
    (∀ a, RawYes 3 a → Search.AcceptsRaw a) ∧
    (∀ a, RawNo 3 (α/3) a → ¬ Search.AcceptsRaw a) ∧
    ∀ P : List Bool → Prop, REPred P → ∃ f : List Bool → Wire,
      ComputableInPolyTime f encBits encWire ∧
      ∀ x, (P x → RawYes 3 (f x)) ∧ (¬ P x → RawNo 3 (α/3) (f x)) := by
  refine ⟨by positivity,Search.acceptsRaw_re,fun _ => accepts_positive,
    fun _ => rejects_negative (by positivity),?_⟩
  intro P hP
  obtain ⟨f,hf,hs⟩ := hard P hP
  exact ⟨shortenWire ∘ f,group_reduction_three_of_raw encBits P α hα f hf hs⟩

#print axioms group_obstruction_disjoint
#print axioms accepts_positive
#print axioms rejects_negative
#print axioms re_complete_three_of_old

end HaltingLCS.NativeRevisionGroupSplit
