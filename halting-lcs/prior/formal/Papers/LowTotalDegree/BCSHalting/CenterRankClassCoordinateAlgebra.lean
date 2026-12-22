module

public import Papers.LowTotalDegree.BCSHalting.CenterRankClassComplex
import Mathlib.Tactic

/-! The exact complex span of the coordinate scalar atoms is a unital,
commutative star subalgebra; its internal image is the relative center. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterRankClassCoordinateAlgebra

open Matrix Filter Finset TracialMatrixQuotient TracialHilbertCore
open CenterSignRounding CenterRankClassInternal CenterRankClassComplex LocalCenterNormalizer
open TracialCenterInvariantL2 TracialCenterSignModule TracialQuotientAction
open scoped BigOperators

variable {J K : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

def formAlg (Z : Atoms J K) : (J → ℂ) →ₐ[ℂ] Matrix K K ℂ where
  toFun f := ∑ j, f j • Z.p j
  map_one' := by simpa only [Pi.one_apply, one_smul] using Z.sum
  map_mul' f g := by
    simp only [Pi.mul_apply, Matrix.sum_mul, Matrix.mul_sum, smul_mul_assoc, mul_smul_comm,
      smul_smul, Z.mul, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  map_zero' := by simp
  map_add' f g := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  commutes' c := by
    change (∑ j, c • Z.p j) = algebraMap ℂ (Matrix K K ℂ) c
    rw [← Finset.smul_sum, Z.sum, Algebra.algebraMap_eq_smul_one]

def coordinateAlgebra (Z : Atoms J K) : Subalgebra ℂ (Matrix K K ℂ) := (formAlg Z).range

theorem coordinate_commute (Z : Atoms J K) {x y : Matrix K K ℂ}
    (hx : x ∈ coordinateAlgebra Z) (hy : y ∈ coordinateAlgebra Z) : Commute x y := by
  obtain ⟨f, rfl⟩ := hx
  obtain ⟨g, rfl⟩ := hy
  exact (Commute.all f g).map (formAlg Z)

theorem coordinate_star (Z : Atoms J K) {x : Matrix K K ℂ}
    (hx : x ∈ coordinateAlgebra Z) : xᴴ ∈ coordinateAlgebra Z := by
  obtain ⟨f, rfl⟩ := hx
  refine ⟨fun j => star (f j), ?_⟩
  change (∑ j, star (f j) • Z.p j) = (∑ j, f j • Z.p j)ᴴ
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, (Z.hermitian _).eq]

variable {I : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
variable (d : ℕ → ℕ) (n r : ∀ i, I i → ℕ) [∀ i j, NeZero (n i j)]
variable (T : ∀ i : ℕ, Matrix (Σ j : I i, Fin (n i j) × Fin (r i j))
  (Σ j : I i, Fin (n i j) × Fin (r i j)) ℂ ≃⋆ₐ[ℂ] Matrix (Fin (d i)) (Fin (d i)) ℂ)
variable (Ω : Ultrafilter ℕ) (C : Subring (RingQuotient d Ω))

theorem center_iff_internal (hC : HasInternalRankModel d n r T Ω C)
    (x : RingQuotient d Ω) :
    x ∈ centerIn C ↔ ∃ Y : BSeq d,
      (∀ i, Y.val i ∈ coordinateAlgebra (A d n r T i)) ∧ q d Ω Y = x := by
  rw [center_iff_complex_coordinate d n r T Ω C hC x]
  constructor
  · rintro ⟨Y, f, hY, hf⟩
    exact ⟨Y, fun i => ⟨f i, (hf i).symm⟩, hY⟩
  · rintro ⟨Y, hY, hy⟩
    choose f hf using hY
    exact ⟨Y, f, hy, fun i => (hf i).symm⟩

omit [∀ i j, NeZero (n i j)] in
theorem signElement_coordinates
    (x : Signs d Ω (A d n r T)) :
    ∃ Y : BSeq d, (∀ i, Y.val i ∈ coordinateAlgebra (A d n r T i)) ∧
      q d Ω Y = signElement d Ω (A d n r T) x := by
  obtain ⟨z, hz⟩ := x.property
  let U := bitUnits d (A d n r T) z.toAdd
  refine ⟨unitaryMatrix d U, fun i => ⟨fun j => (phase (z.toAdd i j) : ℂ), rfl⟩, ?_⟩
  have he : TracialUnitaryQuotient.q (Ω : Filter ℕ) d U = x.val := hz
  change q d Ω (unitaryMatrix d U) = (embedUnits d (Ω : Filter ℕ) x.val).val
  rw [← he, embedUnits_mk]
  rfl

end Papers.LowTotalDegree.BCSHalting.CenterRankClassCoordinateAlgebra
