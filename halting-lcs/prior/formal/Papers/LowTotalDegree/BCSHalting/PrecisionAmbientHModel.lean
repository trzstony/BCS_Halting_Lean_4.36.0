module
public import Papers.LowTotalDegree.BCSHalting.PrecisionHGeneratorReindex
public import Papers.LowTotalDegree.BCSHalting.PrecisionAmbientCenter
public import Papers.LowTotalDegree.BCSHalting.CenterRankExpectationActual
import Mathlib.Tactic

/-! Identify the exact ambient H commutant and the actual indexed
compiler generator family without changing the Kazhdan estimate. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionAmbientHModel

open Turing Filter Matrix MatrixMachineWitness MatrixGroupGeneration MatrixRationalSOSSearch
open PrecisionCountersequence PrecisionCountersequenceAction PrecisionCountersequenceGaps
open PrecisionAmbientCenter
open PrecisionHSelected PrecisionHLocal PrecisionHGeneratorReindex
open MatrixSOSKazhdanInputs
open TracialMatrixQuotient TracialQuotientAction EJTracialGap EJPrecisionBounds
open ALTTracialTransition ALTTracialEnergy ALTActualGapSmoothing
open HilbertFixedProjection TracialHilbertAction
open scoped Topology

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
variable {n : ℕ} {h : PrecisionFiniteCompiler.Bounds n} {M₀ : TM0.Machine Γ Λ}
variable (a : ℕ → Counterexample n h M₀) (Ω : Ultrafilter ℕ)

def U (j : HGen n) : ALTTracialTransition.Units (dimensions a) :=
  fun i => measuredH (a i).unitary j

theorem U_reindex : U a = family a (hLabel (n + 1)) ∘ equiv n := by
  funext j i
  exact measured_eq (a i).unitary j

theorem gap_indexed (hk : Tendsto (fun i => (a i).k) Ω atTop) :
    ∀ x ∈ (fixedSubspace (isoFamily (dimensions a) Ω (U a)))ᗮ,
      gapCoeff (S := HLetter (n + 1)) (hFactor n) * ‖x‖ ^ 2 ≤
        completedEnergy (dimensions a) Ω (U a) x := by
  intro x hx
  rw [U_reindex, fixed_reindex] at hx
  rw [U_reindex, energy_reindex]
  exact h_gap a Ω hk x hx

set_option maxHeartbeats 900000 in
-- Expand only the singleton measured H generator in the exact quotient.
theorem singleton_image (hk : Tendsto (fun i => (a i).k) Ω atTop) (j : HGen n) :
    (matrixRepresentation Ω a hk (hIncl (n + 1)
      (denote (n + 1) (hLabel (n + 1)) [(equiv n j, false)]))).val =
      q (dimensions a) Ω (unitaryMatrix _ (U a j)) := by
  change (embedUnits _ (Ω : Filter ℕ)
    (alphabetRepresentation a Ω hk (hLabel (n + 1))
      (denote (n + 1) (hLabel (n + 1)) [(equiv n j, false)]))).val = _
  rw [alphabetRepresentation_gen, embedUnits_mk, U_reindex]
  rfl

set_option maxHeartbeats 1000000 in
-- The subgroup closure is taken in the actual matrix-generated H.
theorem mem_iff_fixed_generators (hk : Tendsto (fun i => (a i).k) Ω atTop)
    (x : RingQuotient (dimensions a) Ω) :
    x ∈ hCommutant (matrixRepresentation Ω a hk) ↔
      ∀ j : HGen n, Commute (q (dimensions a) Ω (unitaryMatrix _ (U a j))) x := by
  constructor
  · intro hx j
    rw [← singleton_image a Ω hk j]
    exact (Subring.mem_centralizer_iff.mp hx) _ ⟨_, rfl⟩
  · intro hx
    apply Subring.mem_centralizer_iff.mpr
    rintro _ ⟨g, rfl⟩
    let φ := (matrixRepresentation Ω a hk).comp (hIncl (n + 1))
    let K : Subgroup (HGroup (n + 1)) :=
      { carrier := {g | Commute (φ g).val x}
        one_mem' := by change Commute (φ 1).val x; rw [map_one]; exact Commute.one_left x
        mul_mem' := fun {u v} hu hv => by
          change Commute (φ (u * v)).val x
          rw [map_mul]
          exact Commute.mul_left hu hv
        inv_mem' := fun {u} hu => by
          change Commute (φ u⁻¹).val x
          rw [map_inv]
          exact Commute.units_inv_left hu }
    have hK : ∀ y : HGroup (n + 1), y ∈ K := by
      intro y
      obtain ⟨w, rfl⟩ := denote_surjective (n + 1) (hLabel (n + 1)) y
      induction w with
      | nil =>
        rw [show denote (n + 1) (hLabel (n + 1)) [] = 1 from rfl]
        exact K.one_mem
      | cons u w ih =>
        have hu (j : HLetter (n + 1)) :
            denote (n + 1) (hLabel (n + 1)) [(j, false)] ∈ K := by
          change Commute (φ _).val x
          let i := (equiv n).symm j
          have he : equiv n i = j := (equiv n).apply_symm_apply j
          rw [← he, show φ _ = matrixRepresentation Ω a hk (hIncl (n + 1) _) from rfl,
            singleton_image]
          exact hx i
        have hu' : denote (n + 1) (hLabel (n + 1)) [u] ∈ K := by
          rcases u with ⟨j,b⟩
          cases b
          · exact hu j
          · have hm : denote (n + 1) (hLabel (n + 1)) [(j, true)] =
                (denote (n + 1) (hLabel (n + 1)) [(j, false)])⁻¹ := by
              exact denote_inverse (n + 1) (hLabel (n + 1)) [(j, false)]
            rw [hm]
            exact K.inv_mem (hu j)
        rw [show u :: w = [u] ++ w from rfl, denote_append]
        exact K.mul_mem hu' ih
    exact hK g

end Papers.LowTotalDegree.BCSHalting.PrecisionAmbientHModel
