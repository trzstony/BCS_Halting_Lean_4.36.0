module

public import Papers.LowTotalDegree.BCSHalting.TracialCenterHamming
public import Papers.LowTotalDegree.BCSHalting.TracialCenterSoftEnergy
import Mathlib.Tactic

/-! The conditional atom-weighted finite Hamming distances converge
to the Hamming distance between the actual tracial-center signs. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialFiniteSignLimit

open Filter Topology Matrix CenterSignRounding CenterCoefficientBall TracialMatrixQuotient
open TracialQuotientAction TracialHilbertAction TracialSignIndicators
open TracialCenterInvariantL2 TracialCenterSignModule TracialCenterHamming TracialCenterSoftEnergy
open scoped BigOperators

variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (dim i)))

def point (a : ∀ i, J i → ZMod 2) : Signs dim Ω Z :=
  ⟨signHom dim (Ω : Filter ℕ) Z (Multiplicative.ofAdd a), ⟨_, rfl⟩⟩

theorem point_mul (a b : ∀ i, J i → ZMod 2) :
    point dim Ω Z (a + b) = point dim Ω Z a * point dim Ω Z b := by
  apply Subtype.ext
  exact (signHom dim (Ω : Filter ℕ) Z).map_mul (Multiplicative.ofAdd a)
    (Multiplicative.ofAdd b)

theorem point_el (a : ∀ i, J i → ZMod 2) :
    signElement dim Ω Z (point dim Ω Z a) =
      q dim Ω (unitaryMatrix dim (bitUnits dim Z a)) := by
  unfold signElement point
  change ((embedUnits dim (Ω : Filter ℕ)
    (TracialUnitaryQuotient.q (Ω : Filter ℕ) dim (bitUnits dim Z a))).val) = _
  rw [embedUnits_mk]
  rfl

def disagreement (a b : ZMod 2) : ℝ := if a = b then 0 else 1

theorem disagreement_phase (a b : ZMod 2) :
    disagreement a b = (1 - phase (a + b)) / 2 := by
  have h (x : ZMod 2) : x = 0 ∨ x = 1 := by
    fin_cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases h a with rfl | rfl <;> rcases h b with rfl | rfl
  · norm_num [disagreement, phase_zero]
  · norm_num [disagreement, phase_one]
  · norm_num [disagreement, phase_one]
  · rw [disagreement, ite_eq_left rfl, show (1 : ZMod 2) + 1 = 0 by decide, phase_zero]
    norm_num

def finiteDist (i : ℕ) (a b : J i → ZMod 2) : ℝ :=
  (∑ j, weight (Z i) j * disagreement (a j) (b j)) / dim i

theorem finiteDist_self (i : ℕ) (a : J i → ZMod 2) : finiteDist dim Z i a a = 0 := by
  simp [finiteDist, disagreement]

set_option maxHeartbeats 1200000 in
-- Express the finite disagreement projector as the exact negative event.
theorem finiteDist_limit (a b : ∀ i, J i → ZMod 2) :
    Tendsto (fun i => finiteDist dim Z i (a i) (b i)) Ω
      (𝓝 (hamming dim Ω Z (point dim Ω Z a) (point dim Ω Z b))) := by
  let B := unitaryMatrix dim (bitUnits dim Z (a + b))
  let N : BSeq dim := (1 / 2 : ℂ) • (1 - B)
  have hEq : hamming dim Ω Z (point dim Ω Z a) (point dim Ω Z b) =
      mass dim Ω (q dim Ω N) := by
    rw [hamming, ← point_mul, point_el]
    rfl
  rw [hEq]
  convert mass_limit dim Ω N using 1
  funext i
  change finiteDist dim Z i (a i) (b i) =
    (TracialCoordinateTrace.τ dim i
      ((1 / 2 : ℂ) • (1 - form (Z i) (fun j => phase (a i j + b i j))))).re
  rw [← form_one (Z i), form_sub]
  have hHalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hHalf, ← form_smul, normalized_trace_form]
  unfold finiteDist
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [disagreement_phase]
  congr 1
  ring


theorem finiteDist_nonneg (i : ℕ) (a b : J i → ZMod 2) : 0 ≤ finiteDist dim Z i a b := by
  unfold finiteDist
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Finset.sum_nonneg
  intro j _
  apply mul_nonneg (weight_nonneg _ _)
  unfold disagreement
  split <;> norm_num

end Papers.LowTotalDegree.BCSHalting.TracialFiniteSignLimit
