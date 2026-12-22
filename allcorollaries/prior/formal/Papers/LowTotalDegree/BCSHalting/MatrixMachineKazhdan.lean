module

public import Papers.LowTotalDegree.BCSHalting.MatrixMachineSubgroups
public import Papers.LowTotalDegree.BCSHalting.MatrixBlockKazhdanConstants
import Mathlib.Tactic

/-! Displacement over every group element of the exact Section 6 block
subgroups, assuming only the diagonal bound and displacement of the
displayed unit off-diagonal letters. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.MatrixMachineKazhdan

open MatrixMachineSubgroups MatrixMachineWitness MatrixGroupGeneration
open MatrixBlockTransport MatrixBlockSubgroups MatrixBlockFactorEntries
open MatrixBlockDecomposition MatrixBlockDisplacement MatrixBlockKazhdanConstants
open GroupDisplacement

noncomputable def hEquiv (n : ℕ) : hSplit n ≃* hGenerated n := by
  let f : hSplit n →* hGenerated n := ((inMachine n).comp (hSplit n).subtype).codRestrict _
    (fun g => by rw [hGenerated_eq]; exact ⟨g.val, g.prop, rfl⟩)
  apply MulEquiv.ofBijective f
  constructor
  · intro g h he
    apply Subtype.ext
    apply Units.ext
    apply (Matrix.reindexRingEquiv A (split n)).injective
    exact congrArg (fun w : hGenerated n => w.val.val) he
  · intro g
    have hg : (g.val : G n) ∈ (hSplit n).map (inMachine n) :=
      (congrArg (fun H : Subgroup (G n) => (g.val : G n) ∈ H) (hGenerated_eq n)).mp g.prop
    obtain ⟨w, hw, he⟩ := hg
    exact ⟨⟨w, hw⟩, Subtype.ext he⟩

section H

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem hSplit_bounded (n : ℕ) (U : hSplit n →* (E ≃ₗᵢ[ℂ] E)) (ξ : E) (κ δ : ℝ)
    (hDiag : ∀ (L : (Matrix (Fin 4) (Fin 4) A)ˣ), L ∈ elementary (Fin 4) A →
      Bound U ξ (rightDiag (Fin (n + 3)) (leftDiag Unit L)) ((2 / κ) * δ))
    (hB : ∀ (i : Fin (n + 3)) (j : Fin 4), Bound U ξ (bSingle Unit i j (1 : A)) δ)
    (hv : ∀ j : Fin 4, Bound U ξ (vSingle (Fin (n + 3)) j () (1 : A)) δ)
    (g : hSplit n) :
    displacement U ξ g ≤
      (2 / κ + 4 * (↑(n + 3) + 1) * elementaryConstant κ +
        2 * ↑(n + 3) * (elementaryConstant κ + 1)) * δ := by
  obtain ⟨g, hg⟩ := g
  obtain ⟨L, hL, v, B, c, rfl⟩ := (mem_hSubgroup (elementary (Fin 4) A) g).1 hg
  have hMid {j l : Fin 4} (hjl : j ≠ l) (a : A) :
      Bound U ξ (midSingle (Fin (n + 3)) Unit hjl a) ((2 / κ) * δ) := by
    rw [midSingle_eq_diagonal]
    exact hDiag _ (elementary_mem hjl a)
  obtain ⟨_, h⟩ := h_constant U ξ κ δ (by simp) L v B c hMid hB
    (fun j k => by cases k; exact hv j) (hDiag L hL)
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using h

/-- Same all-elements estimate in the actual generated H presentation. -/
theorem hGenerated_bounded (n : ℕ) (U : hGenerated n →* (E ≃ₗᵢ[ℂ] E)) (ξ : E) (κ δ : ℝ)
    (hDiag : ∀ (L : (Matrix (Fin 4) (Fin 4) A)ˣ), L ∈ elementary (Fin 4) A →
      Bound (U.comp (hEquiv n).toMonoidHom) ξ
        (rightDiag (Fin (n + 3)) (leftDiag Unit L)) ((2 / κ) * δ))
    (hB : ∀ (i : Fin (n + 3)) (j : Fin 4),
      Bound (U.comp (hEquiv n).toMonoidHom) ξ (bSingle Unit i j (1 : A)) δ)
    (hv : ∀ j : Fin 4,
      Bound (U.comp (hEquiv n).toMonoidHom) ξ (vSingle (Fin (n + 3)) j () (1 : A)) δ)
    (g : hGenerated n) :
    displacement U ξ g ≤
      (2 / κ + 4 * (↑(n + 3) + 1) * elementaryConstant κ +
        2 * ↑(n + 3) * (elementaryConstant κ + 1)) * δ := by
  have h := hSplit_bounded n (U.comp (hEquiv n).toMonoidHom) ξ κ δ hDiag hB hv ((hEquiv n).symm g)
  change displacement U ξ (hEquiv n ((hEquiv n).symm g)) ≤ _ at h
  rwa [MulEquiv.apply_symm_apply] at h

end H

section Parabolic

variable {I J R E : Type} [Ring R] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Encodable I] [Encodable J] [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem parabolicSubgroup_bounded
    (U : parabolicSubgroup I (elementary J R) →* (E ≃ₗᵢ[ℂ] E)) (ξ : E) (κ δ : ℝ)
    (hJ : 1 < Fintype.card J)
    (hDiag : ∀ (L : (Matrix J J R)ˣ), L ∈ elementary J R →
      Bound U ξ (rightDiag I L) ((2 / κ) * δ))
    (hUnit : ∀ (i : I) (j : J), Bound U ξ (upperRight (Matrix.single i j (1 : R))) δ)
    (g : parabolicSubgroup I (elementary J R)) :
    displacement U ξ g ≤
      (2 / κ + Fintype.card I * Fintype.card J * elementaryConstant κ) * δ := by
  obtain ⟨g, hg⟩ := g
  obtain ⟨L, hL, B, rfl⟩ := hg
  obtain ⟨_, h⟩ := parabolic_constant U ξ κ δ hJ L B (hDiag L hL)
    (fun hjl a => hDiag _ (elementary_mem hjl a)) hUnit
  exact h

end Parabolic

end Papers.LowTotalDegree.BCSHalting.MatrixMachineKazhdan
