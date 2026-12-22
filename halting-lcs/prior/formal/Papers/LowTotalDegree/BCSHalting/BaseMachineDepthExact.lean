module

public import Papers.LowTotalDegree.BCSHalting.BaseMachineCertificateDepth
import Mathlib.Tactic

/-! The computed maximum is exactly the depth of the existing collection
of first raw certificates, rather than merely a positive search bound. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.BaseMachineDepthExact

open Turing Encodable
open BaseMachineCertificateDepth BaseMachineTargetList BaseMachineNumericTargets
open BaseNormalClosureCertificate HaltingCompiledGapOrdered BaseSolutionPresentationOrdered
open MatrixMachineWitness (machineRelators markedWord)
open HaltingGroupWitness (a j)
open PrecisionMachineChecks (checks)

private theorem maxFold_le (L : List ℕ) (m d : ℕ) :
    L.foldl max m ≤ d ↔ m ≤ d ∧ ∀ z ∈ L, z ≤ d := by
  induction L generalizing m with
  | nil => simp
  | cons x L ih => simp [ih, max_le_iff, and_assoc]

section PresentationTargets

variable {I K : Type} [DecidableEq I] [DecidableEq K]
    (R : K → HaltingGroupWitness.Word I) (W : HaltingGroupWitness.Word I)

private def markFree : FreeGroup (Gen (CV R W)) :=
  onVar R W (.x (j _)) * (markerComm (oldHom R W (asFree W)) (onVar R W (.x (a _))))⁻¹

private def flipFree : FreeGroup (Gen (CV R W)) :=
  markerFlip (onVar R W .t) (onVar R W (.x (j _))) *
    (J (CV R W) * onVar R W (.x (j _)))⁻¹

private theorem markFree_mem : markFree R W ∈ Subgroup.normalClosure
    (Set.range (relator (compiled R W) (ordered R W))) := (compiledDeductions R W).marker

private theorem flipFree_mem : flipFree R W ∈ Subgroup.normalClosure
    (Set.range (relator (compiled R W) (ordered R W))) := (compiledDeductions R W).flip

variable [Encodable I] [Encodable K]

set_option maxSynthPendingDepth 35 in
private theorem markFree_length :
    (findCertificate _ (markFree R W) (markFree_mem R W)).length =
      (compiledCertificates R W).marker.length := rfl

set_option maxSynthPendingDepth 35 in
private theorem flipFree_length :
    (findCertificate _ (flipFree R W) (flipFree_mem R W)).length =
      (compiledCertificates R W).flip.length := rfl

end PresentationTargets

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Primcodable Γ] [Primcodable Λ] [Fintype Γ] [Fintype Λ]

private theorem foldl_targets_max {ι T : Type} [Fintype ι] (L : List T) (d : T)
    (f : ℕ → ℕ) (old : ι → T) (marker flip : T) (g : ι → ℕ) (m p : ℕ)
    (hCover : ∀ x, x ∈ L ↔ (∃ i, x = old i) ∨ x = marker ∨ x = flip)
    (hOld : ∀ i z, L.getD z d = old i → f z = g i)
    (hMark : ∀ z, L.getD z d = marker → f z = m)
    (hFlip : ∀ z, L.getD z d = flip → f z = p) :
    ((List.range L.length).map f).foldl max 1 =
      max 1 (max (Finset.univ.sup g) (max m p)) := by
  let F := (List.range L.length).map f
  let D := F.foldl max 1
  let C := max 1 (max (Finset.univ.sup g) (max m p))
  have leD := (maxFold_le F 1 D).1 (le_refl D)
  have target (w : T) (hw : w ∈ L) : ∃ z, L.getD z d = w ∧ f z ≤ D := by
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hw
    refine ⟨i.val, ?_, leD.2 _ ?_⟩
    · rw [List.getD_eq_getElem _ _ i.isLt]
      exact hi
    · exact List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩
  change D = C
  apply le_antisymm
  · apply (maxFold_le F 1 C).2
    refine ⟨le_max_left _ _, ?_⟩
    intro x hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    have hi := List.mem_range.mp hz
    have ht : L.getD z d ∈ L := by
      rw [List.getD_eq_getElem _ _ hi]
      exact List.getElem_mem hi
    rcases (hCover _).1 ht with ⟨i, he⟩ | he | he
    · rw [hOld i z he]
      exact (Finset.le_sup (s := Finset.univ) (f := g) (Finset.mem_univ i)).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · rw [hMark z he]
      exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    · rw [hFlip z he]
      exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  · refine max_le leD.1 (max_le (Finset.sup_le ?_) (max_le ?_ ?_))
    · intro i _
      obtain ⟨z, hz, h⟩ := target _ ((hCover _).2 (.inl ⟨i, rfl⟩))
      rwa [hOld i z hz] at h
    · obtain ⟨z, hz, h⟩ := target _ ((hCover _).2 (.inr (.inl rfl)))
      rwa [hMark z hz] at h
    · obtain ⟨z, hz, h⟩ := target _ ((hCover _).2 (.inr (.inr rfl)))
      rwa [hFlip z hz] at h

set_option maxSynthPendingDepth 48 in
set_option synthInstance.maxSize 550 in
set_option maxHeartbeats 700000 in
-- The compiled solution-group alphabets determine all typed targets.
theorem traceDepth_exact (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (u : List Γ) :
    let R := machineRelators (n + 1) (checks n k hk (EJPrecisionBounds.bounds n) M u) M u
    let W := markedWord (n + 1)
    traceDepth n k hk M u = (compiledCertificates R W).depth := by
  let R := machineRelators (n + 1) (checks n k hk (EJPrecisionBounds.bounds n) M u) M u
  let W := markedWord (n + 1)
  let C := compiledCertificates R W
  let H := compiledDeductions R W
  let oldTarget (i : _) := oldHom R W (asFree (R i))
  have hOld (i : _) (z : ℕ) (hz : atTarget n k hk M (u, z) = liftWord (R i)) :
      lengthAt n k hk M (u, z) = (C.old i).length := by
    have ht : FreeGroup.mk (atTarget n k hk M (u, z)) = FreeGroup.map encode (oldTarget i) :=
      (congrArg FreeGroup.mk hz).trans (liftWord_exact R W (R i))
    exact lengthAt_exact n k hk M (u, z) (oldTarget i) ht (H.old i)
  have hMark (z : ℕ) (hz : atTarget n k hk M (u, z) = markerTarget W) :
      lengthAt n k hk M (u, z) = C.marker.length := by
    have ht : FreeGroup.mk (atTarget n k hk M (u, z)) = FreeGroup.map encode (markFree R W) :=
      (congrArg FreeGroup.mk hz).trans (markerTarget_exact R W)
    have h := lengthAt_exact n k hk M (u, z) (markFree R W) ht (markFree_mem R W)
    exact h.trans (markFree_length R W)
  have hFlip (z : ℕ) (hz : atTarget n k hk M (u, z) = flipTarget) :
      lengthAt n k hk M (u, z) = C.flip.length := by
    have ht : FreeGroup.mk (atTarget n k hk M (u, z)) = FreeGroup.map encode (flipFree R W) :=
      (congrArg FreeGroup.mk hz).trans (flipTarget_exact R W)
    have h := lengthAt_exact n k hk M (u, z) (flipFree R W) ht (flipFree_mem R W)
    exact h.trans (flipFree_length R W)
  let L := allTargets n k hk M u
  let old := fun i => liftWord (R i)
  have hCover (x : RawWord) : x ∈ L ↔ (∃ i, x = old i) ∨ x = markerTarget W ∨ x = flipTarget := by
    change x ∈ allTargets n k hk M u ↔ _
    simp only [allTargets, List.mem_append, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false]
    constructor
    · rintro (⟨w, hw, rfl⟩ | h | h)
      · obtain ⟨i, rfl⟩ := (originalWords n k hk M u w).1 hw
        exact .inl ⟨i, rfl⟩
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    · rintro (⟨i, rfl⟩ | h | h)
      · exact .inl ⟨R i, (originalWords n k hk M u _).2 ⟨i, rfl⟩, rfl⟩
      · exact .inr (.inl h)
      · exact .inr (.inr h)
  exact foldl_targets_max L [] (fun i => lengthAt n k hk M (u, i)) old
    (markerTarget W) flipTarget (fun i => (C.old i).length) C.marker.length C.flip.length
    hCover hOld hMark hFlip

end Papers.LowTotalDegree.BCSHalting.BaseMachineDepthExact
