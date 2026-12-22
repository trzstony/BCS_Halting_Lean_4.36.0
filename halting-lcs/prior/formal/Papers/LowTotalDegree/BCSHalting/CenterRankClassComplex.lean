module

public import Papers.LowTotalDegree.BCSHalting.CenterRankClassSignLift
public import Papers.LowTotalDegree.BCSHalting.LocalCenterNormalizer
import Mathlib.Tactic

/-! The entire complex center of an internal finite rank-class algebra is
the bounded tracial quotient of its coordinate diagonal scalar algebras. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterRankClassComplex

open Matrix Filter Finset TracialMatrixQuotient TracialQuotientStar TracialHilbertCore
open CenterSignRounding CenterRankClassAlgebra CenterRankClassInternal LocalCenterNormalizer
open scoped BigOperators Matrix.Norms.Frobenius

variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (d : ℕ → ℕ) (n r : ∀ i, J i → ℕ)
variable (T : ∀ i : ℕ, Matrix (Σ j : J i, Fin (n i j) × Fin (r i j))
  (Σ j : J i, Fin (n i j) × Fin (r i j)) ℂ ≃⋆ₐ[ℂ] Matrix (Fin (d i)) (Fin (d i)) ℂ)
variable (Ω : Ultrafilter ℕ) (C : Subring (RingQuotient d Ω))

local notation "R" => RingQuotient d (Ω : Filter ℕ)
local notation "π" => q d (Ω : Filter ℕ)

variable (hC : HasInternalRankModel d n r T Ω C)
include hC

theorem mem_star {x : R} (hx : x ∈ C) : star x ∈ C := by
  obtain ⟨X, hX, rfl⟩ := (hC x).1 hx
  exact (hC _).2 ⟨star X, fun i => rankAlgebra_star (n i) (r i) (T i) _ (hX i), rfl⟩

theorem mem_smul {x : R} (hx : x ∈ C) (c : ℂ) : c • x ∈ C := by
  obtain ⟨X, hX, rfl⟩ := (hC x).1 hx
  exact (hC _).2 ⟨c • X, fun i => (rankAlgebra (n i) (r i) (T i)).smul_mem (hX i) c, rfl⟩

theorem center_star {x : R} (hx : x ∈ centerIn C) : star x ∈ centerIn C := by
  refine ⟨mem_star d n r T Ω C hC hx.1, fun y hy => ?_⟩
  have hh := congrArg star (hx.2 (star y) (mem_star d n r T Ω C hC hy)).eq
  simpa only [Commute, SemiconjBy, star_mul, star_star] using hh.symm

theorem center_smul {x : R} (hx : x ∈ centerIn C) (c : ℂ) :
    c • x ∈ centerIn C := by
  refine ⟨mem_smul d n r T Ω C hC hx.1 c, fun y hy => ?_⟩
  change (c • x) * y = y * (c • x)
  rw [smul_mul_assoc, mul_smul_comm, (hx.2 y hy).eq]

omit hC in
theorem center_add {x y : R} (hx : x ∈ centerIn C) (hy : y ∈ centerIn C) :
    x + y ∈ centerIn C :=
  ⟨C.add_mem hx.1 hy.1, fun z hz => (hx.2 z hz).add_left (hy.2 z hz)⟩

def rePart (x : R) : R := (1 / 2 : ℂ) • (x + star x)

def imPart (x : R) : R := (-(Complex.I) / 2 : ℂ) • (x + (-1 : ℂ) • star x)

omit hC in
theorem rePart_hermitian (x : R) : star (rePart d Ω x) = rePart d Ω x := by
  rw [rePart, star_smul_quotient, star_add, star_star, add_comm]
  congr 1
  simp

omit hC in
theorem imPart_hermitian (x : R) : star (imPart d Ω x) = imPart d Ω x := by
  have hs : star Complex.I = -Complex.I := Complex.conj_I
  have hc : star (-(Complex.I) / 2 : ℂ) = Complex.I / 2 := by
    rw [star_div₀, star_neg, hs, neg_neg, star_ofNat]
  have ho : star (-1 : ℂ) = -1 := by simp
  rw [imPart, star_smul_quotient, star_add, star_smul_quotient, star_star, hc, ho]
  simp only [smul_add, smul_smul]
  module

omit hC in
theorem re_add_im (x : R) : rePart d Ω x + Complex.I • imPart d Ω x = x := by
  have hI := Complex.I_mul_I
  rw [rePart, imPart, smul_smul]
  have h : Complex.I * (-(Complex.I) / 2) = (1 / 2 : ℂ) := by
    rw [← mul_div_assoc, mul_neg, hI, neg_neg]
  rw [h]
  simp only [smul_add, smul_smul]
  module

variable [∀ i j, NeZero (n i j)]

theorem real_imag_reps {x : R} (hx : x ∈ centerIn C) :
    ∃ (U V : BSeq d) (f g : ∀ i, J i → ℝ),
      π U = rePart d Ω x ∧ π V = imPart d Ω x ∧
      (∀ i, U.val i = form (A d n r T i) (f i)) ∧
      (∀ i, V.val i = form (A d n r T i) (g i)) := by
  have hstar := center_star d n r T Ω C hC hx
  have hu : rePart d Ω x ∈ centerIn C :=
    center_smul d n r T Ω C hC (center_add d Ω C hx hstar) _
  have hv : imPart d Ω x ∈ centerIn C :=
    center_smul d n r T Ω C hC (center_add d Ω C hx
      (center_smul d n r T Ω C hC hstar (-1))) _
  obtain ⟨U, f, hU, hf⟩ := CenterRankClassSignLift.real_form_of_center d n r T Ω C hC
    _ hu.1 (rePart_hermitian d Ω x) (fun y hy => (hu.2 y hy).symm)
  obtain ⟨V, g, hV, hg⟩ := CenterRankClassSignLift.real_form_of_center d n r T Ω C hC
    _ hv.1 (imPart_hermitian d Ω x) (fun y hy => (hv.2 y hy).symm)
  exact ⟨U, V, f, g, hU, hV, hf, hg⟩

omit hC [∀ i j, NeZero (n i j)] in
def complexForm (i : ℕ) (f : J i → ℂ) : M d i :=
  ∑ j, f j • (A d n r T i).p j

omit hC [∀ i j, NeZero (n i j)] in
theorem complexForm_re_im (i : ℕ) (f g : J i → ℝ) :
    complexForm d n r T i (fun j => (f j : ℂ) + Complex.I * (g j : ℂ)) =
      form (A d n r T i) f + Complex.I • form (A d n r T i) g := by
  simp only [complexForm, form, add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul]

theorem center_iff_complex_coordinate (x : R) :
    x ∈ centerIn C ↔ ∃ (Y : BSeq d) (f : ∀ i, J i → ℂ),
      π Y = x ∧ ∀ i, Y.val i = complexForm d n r T i (f i) := by
  constructor
  · intro hx
    obtain ⟨U, V, f, g, hU, hV, hf, hg⟩ := real_imag_reps d n r T Ω C hC hx
    refine ⟨U + Complex.I • V, fun i j => (f i j : ℂ) + Complex.I * (g i j : ℂ), ?_, ?_⟩
    · rw [(q d (Ω : Filter ℕ)).map_add]
      change π U + Complex.I • π V = x
      rw [hU, hV, re_add_im]
    · intro i
      change U.val i + Complex.I • V.val i = _
      rw [hf, hg, complexForm_re_im]
  · rintro ⟨Y, f, rfl, hf⟩
    refine ⟨(hC _).2 ⟨Y, fun i => ?_, rfl⟩, ?_⟩
    · rw [hf i]
      apply sum_mem
      intro j _
      exact (rankAlgebra (n i) (r i) (T i)).smul_mem (atoms_mem (n i) (r i) (T i) j) _
    · intro y hy
      obtain ⟨Z, hZ, rfl⟩ := (hC y).1 hy
      have hc : Commute Z Y := by
        apply Subtype.ext
        funext i
        change Commute (Z.val i) (Y.val i)
        rw [hf i]
        apply Commute.sum_right
        intro j _
        change Z.val i * (f i j • (A d n r T i).p j) =
          (f i j • (A d n r T i).p j) * Z.val i
        rw [mul_smul_comm, smul_mul_assoc]
        exact congrArg (fun X : M d i => f i j • X)
          (atoms_central (n i) (r i) (T i) j _ (hZ i)).eq
      exact (hc.map π).symm

end Papers.LowTotalDegree.BCSHalting.CenterRankClassComplex
