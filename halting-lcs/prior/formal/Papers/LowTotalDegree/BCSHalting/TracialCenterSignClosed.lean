module

public import Papers.LowTotalDegree.BCSHalting.TracialCenterMeanCoefficients
import Mathlib.Tactic

/-! The concrete internal sign group is already complete for the L²
metric. Diagonal selection preserves the individual binary coefficient
constraint, so a sign limit has representatives by genuine finite signs. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialCenterSignClosed

open Filter Topology CenterSignRounding TracialMatrixQuotient TracialQuotientAction
open TracialHilbertAction TracialDenseBounds TracialBoundedClosure
open TracialCenterInvariantL2 TracialCenterMeanCoefficients TracialCenterSignModule
open scoped Matrix.Norms.Frobenius

variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (dim i)))

def binaryBox (i : ℕ) (X : M dim i) : Prop :=
  ∃ f : J i → ZMod 2, X = form (Z i) (fun j => phase (f j))

theorem sign_range_eq :
    Set.range (signVector dim Ω Z) =
      TracialCoordinateClosed.carrier dim (binaryBox dim Z) (dense dim Ω) 1 := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨z, hz⟩ := a.property
    let U := bitUnits dim Z z.toAdd
    let X := unitaryMatrix dim U
    have hLoc (i : ℕ) : binaryBox dim Z i (X.val i) := ⟨z.toAdd i, bitUnits_apply dim Z _ i⟩
    have hBound : BoundBy dim 1 X := by
      intro i Y
      change ‖(U i).val * Y‖ ≤ _ ∧ ‖Y * (U i).val‖ ≤ _
      rw [SlofstraSixRows.frobenius_unitary_mul, SlofstraSixRows.frobenius_mul_unitary, one_mul]
      exact ⟨le_rfl, le_rfl⟩
    refine ⟨X, hBound, hLoc, ?_⟩
    have hz' : TracialUnitaryQuotient.q (Ω : Filter ℕ) dim U = a.val := hz
    change coeL2 dim Ω (q dim (Ω : Filter ℕ) X) =
      coeL2 dim Ω ((embedUnits dim (Ω : Filter ℕ) a.val).val)
    rw [← hz', embedUnits_mk]
    rfl
  · rintro ⟨X, _, hLoc, rfl⟩
    choose f hf using hLoc
    let z := Multiplicative.ofAdd f
    let s : Signs dim Ω Z :=
      ⟨signHom dim (Ω : Filter ℕ) Z z, ⟨z, rfl⟩⟩
    have hx : X = unitaryMatrix dim (bitUnits dim Z f) := by
      apply Subtype.ext
      funext i
      exact hf i
    refine ⟨s, ?_⟩
    rw [hx]
    rfl

theorem sign_range_closed (hΩ : (Ω : Filter ℕ) ≤ atTop) :
    IsClosed (Set.range (signVector dim Ω Z)) := by
  rw [sign_range_eq]
  exact TracialCoordinateClosed.carrier_closed_local dim (binaryBox dim Z)
    (Ω : Filter ℕ) (tendsto_id.mono_left hΩ) (dense dim Ω) (dense_dist_limit dim Ω) 1 (by norm_num)

theorem exists_sign_limit (hΩ : (Ω : Filter ℕ) ≤ atTop)
    (seq : ℕ → Signs dim Ω Z) (hC : CauchySeq (signVector dim Ω Z ∘ seq)) :
    ∃ s : Signs dim Ω Z, Tendsto (signVector dim Ω Z ∘ seq) atTop (𝓝 (signVector dim Ω Z s)) := by
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hC
  have hRange := (sign_range_closed dim Ω Z hΩ).mem_of_tendsto hx
    (Eventually.of_forall fun n => Set.mem_range_self (seq n))
  obtain ⟨s, rfl⟩ := hRange
  exact ⟨s, hx⟩

end Papers.LowTotalDegree.BCSHalting.TracialCenterSignClosed
