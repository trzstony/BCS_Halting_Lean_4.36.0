module

public import Papers.LowTotalDegree.BCSHalting.PrecisionAmbientCenter
import Mathlib.Tactic

/-! Exact identities of central-column signs under arbitrary elementary
top roots. The binary root identities, the column-zero invariance tests,
and the detecting identity are all instances with no approximation. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionAmbientSignCovariance

open MatrixMachineWitness MatrixGroupGeneration PrecisionAmbientCenter
open PrecisionCountersequenceAction FiniteMatrixSpecialization
open MatrixSOSKazhdanInputs MatrixRationalSOSSearch
open FourRelatorCompiler (witness)

def topRoot (n : ℕ) (i j : Fin (n + 3)) (hij : i ≠ j) (s : A) : PGroup n :=
  ⟨transvectionUnit (top n i) (top n j) ((top n).injective.ne hij) s, top_mem n hij s⟩

theorem topRoot_covariance {G : Type} [Group G] (n : ℕ) (φ : Generated n →* G)
    (i j k : Fin (n + 3)) (hij : i ≠ j) (s a : A) :
    let u := φ (pIncl n (topRoot n i j hij s))
    let z := φ (hIncl n (hCentral n k a))
    u * z * u⁻¹ =
      if j = k then z * φ (hIncl n (hCentral n i (s * a))) else z := by
  let u := pIncl n (topRoot n i j hij s)
  let z := hIncl n (hCentral n k a)
  let x := hIncl n (hCentral n i (s * a))
  have e : u * z * u⁻¹ = if j = k then z * x else z := by
    apply Subtype.ext
    have e₀ := cEntry_conj n i j k hij s a
    by_cases h : j = k
    · rw [ite_eq_left h]
      rw [ite_eq_left h] at e₀
      exact e₀
    · rw [ite_eq_right h]
      rw [ite_eq_right h] at e₀
      exact e₀
  dsimp only
  rw [← map_inv, ← map_mul, ← map_mul, e]
  split <;> first | rfl | exact map_mul _ _ _

theorem topRoot_column_invariant {G : Type} [Group G] (n : ℕ) (φ : Generated n →* G)
    (i j : Fin (n + 3)) (hij : i ≠ j) (hj : j ≠ 0) (s a : A) :
    Commute (φ (pIncl n (topRoot n i j hij s))) (φ (hIncl n (hCentral n 0 a))) := by
  have h := topRoot_covariance n φ i j 0 hij s a
  dsimp only at h
  rw [ite_eq_right hj, mul_inv_eq_iff_eq_mul] at h
  exact h

theorem detecting_covariance {G : Type} [Group G] (n : ℕ) (φ : Generated n →* G) :
    let t := φ (pIncl n (topRoot n (topThree n 0) (topThree n 1)
      ((topThree n).injective.ne (by decide)) witness.polynomial))
    let z := φ (hIncl n (hCentral n (topThree n 1) 1))
    t * z * t⁻¹ = z * φ (wordElement n (markedWord n)) := by
  have h := topRoot_covariance n φ (topThree n 0) (topThree n 1) (topThree n 1)
    ((topThree n).injective.ne (by decide)) witness.polynomial 1
  dsimp only at h ⊢
  rw [ite_eq_left rfl, mul_one, hCentral_marked] at h
  exact h

end Papers.LowTotalDegree.BCSHalting.PrecisionAmbientSignCovariance
