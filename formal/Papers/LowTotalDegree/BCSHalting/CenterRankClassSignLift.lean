module

public import Papers.LowTotalDegree.BCSHalting.CenterRankClassInternal
public import Papers.LowTotalDegree.BCSHalting.TracialCenterSignRounding
public import Papers.LowTotalDegree.BCSHalting.CenterMarkovBoundary
import Mathlib.Tactic

/-! A central involution of a genuinely internal rank-class model
lifts to a sequence of center signs. The finite lift commutes with
every center cut, not merely in the quotient. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterRankClassSignLift
open Matrix Finset Filter CenterSignRounding CenterRankClassInternal CenterScalarTwirl
open CenterMarkovBoundary CenterBoundedTwirl CenterFiniteTwirlLimit TracialMatrixQuotient
open scoped BigOperators

variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (dim : ℕ → ℕ) (n r : ∀ i, J i → ℕ) [∀ i j, NeZero (n i j)]
variable (T : ∀ i : ℕ, Matrix (Σ j : J i, Fin (n i j) × Fin (r i j))
  (Σ j : J i, Fin (n i j) × Fin (r i j)) ℂ ≃⋆ₐ[ℂ] Matrix (Fin (dim i)) (Fin (dim i)) ℂ)
variable (l : Filter ℕ) (C : Subring (RingQuotient dim l))

theorem real_form_of_center (hC : HasInternalRankModel dim n r T l C)
    (x : RingQuotient dim l) (hx : x ∈ C) (hxStar : star x = x)
    (hcent : ∀ y ∈ C, Commute y x) :
    ∃ (Z : BSeq dim) (f : ∀ i, J i → ℝ), q dim l Z = x ∧
      ∀ i, Z.val i = form (A dim n r T i) (f i) := by
  obtain ⟨Y, Z, f, hY, hZ, hAvg⟩ := twirl_from_internal dim n r T l C hC x hx hxStar
  have hc (s : ∀ i j, Choice (n i j)) :
      Commute (q dim l (unitaryMatrix dim (fun i => V dim n r T i (s i)))) (q dim l Y) := by
    rw [hY]
    exact hcent _ (unit_mem_internal dim n r T l C hC s)
  have ht := twirl_tendsto dim l (V dim n r T) Y Z hAvg hc
  exact ⟨Z, f, ht.symm.trans hY, hZ⟩

theorem sign_lift (hC : HasInternalRankModel dim n r T l C)
    (x : RingQuotient dim l) (hx : x ∈ C) (hxStar : star x = x) (hxSq : x * x = 1)
    (hcent : ∀ y ∈ C, Commute y x) :
    ∃ Z : TracialUnitaryQuotient.Seqs dim,
      q dim l (unitaryMatrix dim Z) = x ∧
      (∀ i, (Z i).val.IsHermitian) ∧
      (∀ i (s : J i → Bool), Commute (Z i).val (cutProj (A dim n r T i) s)) ∧
      ∃ f : ∀ i, J i → ℝ, Z = TracialCenterSignRounding.signUnits dim (A dim n r T) f := by
  obtain ⟨Y, f, hY, hf⟩ := real_form_of_center dim n r T l C hC x hx hxStar hcent
  let Z := TracialCenterSignRounding.signUnits dim (A dim n r T) f
  have hs : q dim l Y * q dim l Y = 1 := by rw [hY, hxSq]
  have he := TracialCenterSignRounding.lift_center_involution dim l (A dim n r T) Y f hf hs
  refine ⟨Z, he.symm.trans hY,
    TracialCenterSignRounding.signUnits_hermitian dim (A dim n r T) f, ?_, ⟨f, rfl⟩⟩
  intro i s
  change form (A dim n r T i) (fun j => sign (f i j)) * cutProj (A dim n r T i) s =
    cutProj (A dim n r T i) s * form (A dim n r T i) (fun j => sign (f i j))
  simp only [cutProj, form_mul]
  congr 1
  funext j
  exact mul_comm _ _

end Papers.LowTotalDegree.BCSHalting.CenterRankClassSignLift
