module

public import Papers.LowTotalDegree.BCSHalting.HaltingLCSWeightedBitLaw
import Mathlib.Data.NNRat.BigOperators
import Mathlib.Tactic

/-! Rationality of every exact test probability under rational input
weights. This is closure of the finite laws, not native enumeration. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVY.Weighted

open Finset
open scoped BigOperators

/-- The PMF has finite rational masses, including possible zeros. -/
def HasRationalMass {α : Type} (p : PMF α) : Prop :=
  ∀ a, ∃ r : ℚ≥0, p a = ENNReal.ofReal (r : ℝ)

theorem hasRationalMass_rationalLaw {α : Type} [Fintype α]
    (w : α → ℚ≥0) (hw : ∑ a, w a = 1) : HasRationalMass (rationalLaw w hw) :=
  fun a => ⟨w a, by rw [rationalLaw, PMF.ofFintype_apply]⟩

theorem hasRationalMass_bind {α β : Type} [Finite α] {p : PMF α} {q : α → PMF β}
    (hp : HasRationalMass p) (hq : ∀ a, HasRationalMass (q a)) :
    HasRationalMass (p.bind q) := by
  classical
  let _ := Fintype.ofFinite α
  intro b
  choose r hr using hp
  choose u hu using fun a => hq a b
  refine ⟨∑ a, r a * u a, ?_⟩
  rw [PMF.bind_apply, tsum_fintype, NNRat.cast_sum,
    ENNReal.ofReal_sum_of_nonneg (fun a _ => by positivity)]
  exact sum_congr rfl fun a _ => by
    rw [hr a, hu a, NNRat.cast_mul, ENNReal.ofReal_mul (by positivity)]

theorem hasRationalMass_pure {α : Type} (a : α) : HasRationalMass (PMF.pure a) := by
  classical
  intro b
  by_cases h : b = a
  · exact ⟨1, by simp [PMF.pure_apply, h]⟩
  · exact ⟨0, by simp [PMF.pure_apply, h]⟩

theorem hasRationalMass_map {α β : Type} [Finite α] {p : PMF α} (g : α → β)
    (h : HasRationalMass p) : HasRationalMass (p.map g) :=
  hasRationalMass_bind h (fun a => hasRationalMass_pure (g a))

theorem hasRationalMass_uniform (α : Type) [Fintype α] [Nonempty α] :
    HasRationalMass (bitUniform α) := by
  intro a
  refine ⟨(Fintype.card α : ℚ≥0)⁻¹, ?_⟩
  rw [bitUniform_apply, NNRat.cast_inv, NNRat.cast_natCast,
    ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {k m s : ℕ}

theorem hasRationalMass_outerLaw {ξ : PMF (Fin k)} (hξ : HasRationalMass ξ) (hm : 0 < m) :
    HasRationalMass (outerLaw (F := F) ξ hm) := by
  let _ := LocalVerifierSampler.line_nonempty (F := F) hm
  unfold outerLaw
  apply hasRationalMass_bind (hasRationalMass_uniform _)
  intro branch
  split
  · exact hasRationalMass_map _ (hasRationalMass_uniform _)
  · exact hasRationalMass_bind hξ fun _ => hasRationalMass_map _ (hasRationalMass_uniform _)

theorem hasRationalMass_parameter (j : OuterQuestion F k m) :
    HasRationalMass (probeParameterLaw j) := by
  rcases j with l | p
  · exact hasRationalMass_uniform _
  · unfold probeParameterLaw
    apply hasRationalMass_bind (hasRationalMass_uniform _)
    intro branch
    split
    · exact hasRationalMass_pure _
    · exact hasRationalMass_map _ (hasRationalMass_uniform _)

theorem hasRationalMass_drawLaw {ξ : PMF (Fin k)} (hξ : HasRationalMass ξ)
    (hm : 0 < m) (hs : 0 < s) : HasRationalMass (drawLaw (F := F) ξ hm hs) := by
  let _ := LocalVerifierSampler.line_nonempty (F := F) hs
  unfold drawLaw
  apply hasRationalMass_bind (hasRationalMass_outerLaw hξ hm)
  intro j
  apply hasRationalMass_bind (hasRationalMass_uniform _)
  intro branch
  split
  · exact hasRationalMass_bind (hasRationalMass_uniform _) fun _ =>
      hasRationalMass_map _ (hasRationalMass_uniform _)
  · apply hasRationalMass_bind (hasRationalMass_parameter j)
    intro t
    apply hasRationalMass_bind (hasRationalMass_uniform _)
    intro z
    apply hasRationalMass_bind (hasRationalMass_uniform _)
    intro branch
    split
    · exact hasRationalMass_map _ (hasRationalMass_uniform _)
    · exact hasRationalMass_pure _

theorem hasRationalMass_testLaw {ξ : PMF (Fin k)} (hξ : HasRationalMass ξ)
    (locations : Fin k → Point F m) (hm : 0 < m) (hs : 0 < s) :
    HasRationalMass (testLaw ξ locations hm hs) :=
  hasRationalMass_map _ (hasRationalMass_drawLaw hξ hm hs)

end Papers.LowTotalDegree.BCSHalting.CVY.Weighted
