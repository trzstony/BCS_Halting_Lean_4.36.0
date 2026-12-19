module

public import Papers.LowTotalDegree.BCSHalting.CenterMaskedRankModel
public import Papers.LowTotalDegree.BCSHalting.CenterMaskedSignSubgroup
public import Papers.LowTotalDegree.BCSHalting.CenterRankClassNormalizer
import Mathlib.Tactic

/-! Transfer a description of the selected commutant via inverse
coordinates to its actual internal rank presentation, and identify its
represented signs with those used by the ambient-label corner model. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterMaskedInternalRankModel

open Matrix Filter CenterRankClassAlgebra CenterRankClassInternal CenterMaskedRankModel
open CenterCornerAtoms CornerBasisTransfer CornerExpectationCoordinates
open TracialMatrixQuotient TracialQuotientAction TracialCenterSignModule

variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (d : ℕ → ℕ) (n r : ∀ i, J i → ℕ) (s : ∀ i, J i → Bool)
variable (T : ∀ i, Model (n i) (r i) ≃⋆ₐ[ℂ] Matrix (Fin (d i)) (Fin (d i)) ℂ)
variable (B : ∀ i, CornerCoordinates (cutAmbient (n i) (r i) (s i) (T i)))
variable (l : Filter ℕ)

abbrev dim (i : ℕ) := rank (B i)

abbrev rankTransport (i : ℕ) :=
  cornerModel (n i) (r i) (s i) (T i) (B i)

abbrev oldAtoms (i : ℕ) := atoms (fullAtoms (n i) (r i) (T i)) (s i) (B i)

theorem internal_of_up (C : Subring (RingQuotient (dim d n r s T B) l))
    (hC : ∀ x, x ∈ C ↔ ∃ Y : BSeq (dim d n r s T B),
      (∀ i, up (B i) (Y.val i) ∈ rankAlgebra (n i) (r i) (T i)) ∧
        q (dim d n r s T B) l Y = x) :
    HasInternalRankModel (dim d n r s T B) (fun i => nLive (n i) (s i))
      (fun i => rLive (r i) (s i)) (rankTransport d n r s T B) l C := by
  intro x
  rw [hC]
  constructor
  · rintro ⟨Y, hY, rfl⟩
    exact ⟨Y, fun i => (up_rank_iff (n i) (r i) (s i) (T i) (B i) (Y.val i)).1 (hY i), rfl⟩
  · rintro ⟨Y, hY, rfl⟩
    exact ⟨Y, fun i => (up_rank_iff (n i) (r i) (s i) (T i) (B i) (Y.val i)).2 (hY i), rfl⟩

theorem same_sign_subgroup :
    signSubgroup (dim d n r s T B) l (A (dim d n r s T B)
      (fun i => nLive (n i) (s i)) (fun i => rLive (r i) (s i)) (rankTransport d n r s T B)) =
      signSubgroup (dim d n r s T B) l (oldAtoms d n r s T B) :=
  CenterMaskedSignSubgroup.subgroup_eq (dim d n r s T B) s
    (oldAtoms d n r s T B) (A (dim d n r s T B)
      (fun i => nLive (n i) (s i)) (fun i => rLive (r i) (s i)) (rankTransport d n r s T B))
    (fun i j => atom_matches (n i) (r i) (s i) (T i) (B i) j)
    (fun i j => unmarked_zero (n i) (r i) (s i) (T i) (B i) j) l

set_option synthInstance.maxHeartbeats 250000 in
-- Resolve the internal algebra structure through the dependent tracial quotient.
theorem preserves_old_signs [∀ i j, NeZero (n i j)] {G : Type} [Group G]
    (C : Subring (RingQuotient (dim d n r s T B) l))
    (φ : G →* TracialUnitaryQuotient.GroupQuotient l (dim d n r s T B))
    (hC : ∀ x, x ∈ C ↔ ∃ Y : BSeq (dim d n r s T B),
      (∀ i, up (B i) (Y.val i) ∈ rankAlgebra (n i) (r i) (T i)) ∧
        q (dim d n r s T B) l Y = x)
    (hN : ∀ g x, x ∈ C → exactAction (dim d n r s T B) l φ g x ∈ C) :
    ∀ g x, x ∈ signSubgroup (dim d n r s T B) l (oldAtoms d n r s T B) →
      φ g * x * (φ g)⁻¹ ∈ signSubgroup (dim d n r s T B) l (oldAtoms d n r s T B) := by
  let (i : ℕ) (j : Marked (s i)) : NeZero (nLive (n i) (s i) j) :=
    inferInstanceAs (NeZero (n i j.val))
  have h := CenterRankClassNormalizer.preserves_signs (dim d n r s T B)
    (fun i => nLive (n i) (s i)) (fun i => rLive (r i) (s i)) (rankTransport d n r s T B)
    l C φ (internal_of_up d n r s T B l C hC) hN
  rwa [same_sign_subgroup d n r s T B l] at h

end Papers.LowTotalDegree.BCSHalting.CenterMaskedInternalRankModel
