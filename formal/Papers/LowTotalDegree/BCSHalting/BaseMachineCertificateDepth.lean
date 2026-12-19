module

public import Papers.LowTotalDegree.BCSHalting.BaseMachineCheckedCandidate
public import Papers.LowTotalDegree.BCSHalting.BaseMachineTargetList
import Mathlib.Data.List.GetD
import Mathlib.Tactic

/-! Compute the lengths of the first valid certificates on all actual
targets. Out-of-range requests are mapped to the trivial target word. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.BaseMachineCertificateDepth

open Turing Encodable Primrec BaseCodeCanonical
open BaseMachineCheckedCandidate BaseMachineTargetList BaseMachineCheckComputability
open BaseMachineCertificateValidation
open BaseCertificateNumericRecognition BaseCertificateNumericMinSearch BaseNormalClosureCertificate
open BaseSolutionPresentationOrdered HaltingCompiledGapOrdered
open MatrixMachineWitness (machineRelators markedWord)
open PrecisionMachineChecks (checks)

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Primcodable Γ] [Primcodable Λ] [Fintype Γ] [Fintype Λ]

def atTarget (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (p : List Γ × ℕ) : Word :=
  (allTargets n k hk M p.1).getD p.2 []

theorem atTarget_computable (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) :
    Computable (atTarget n k hk M) :=
  (list_getD []).to_comp.comp
    ((allTargets_computable n k hk M).comp Computable.fst) Computable.snd

def validAt (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (p : List Γ × ℕ) (z : ℕ) : Bool :=
  accepted n k hk M (p.1, atTarget n k hk M p) z

theorem validAt_computable (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) :
    Computable₂ (validAt n k hk M) :=
  (accepted_computable n k hk M).comp
    ((Computable.fst.comp Computable.fst).pair ((atTarget_computable n k hk M).comp
      Computable.fst)) Computable.snd

set_option maxSynthPendingDepth 48 in
set_option synthInstance.maxSize 550 in
theorem atTarget_sound (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (p : List Γ × ℕ) :
    let R := machineRelators (n + 1) (checks n k hk (EJPrecisionBounds.bounds n) M p.1) M p.1
    let W := markedWord (n + 1)
    ∃ t : FreeGroup (Gen (CV R W)),
      FreeGroup.mk (atTarget n k hk M p) = FreeGroup.map encode t ∧
        t ∈ Subgroup.normalClosure (Set.range (relator (compiled R W) (ordered R W))) := by
  let L := allTargets n k hk M p.1
  by_cases hp : p.2 < L.length
  · apply targets_sound n k hk M p.1
    change L.getD p.2 [] ∈ L
    rw [List.getD_eq_getElem _ _ hp]
    exact List.getElem_mem hp
  · have hx : atTarget n k hk M p = [] := List.getD_eq_default _ _ (Nat.le_of_not_gt hp)
    exact ⟨1, by rw [hx, map_one]; rfl, Subgroup.one_mem _⟩

set_option maxSynthPendingDepth 48 in
set_option synthInstance.maxSize 550 in
theorem hasValid (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (p : List Γ × ℕ) :
    ∃ z, validAt n k hk M p z = true := by
  obtain ⟨t, ht, hm⟩ := atTarget_sound n k hk M p
  obtain ⟨z, hz⟩ := exists_certificateAt _ hm
  exact ⟨z, (accepted_exact n k hk M p.1 _ z t ht).trans hz⟩

def lengthAt (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (p : List Γ × ℕ) : ℕ :=
  lengthOfFirst (validAt n k hk M p) (hasValid n k hk M p)

theorem lengthAt_computable (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) :
    Computable (lengthAt n k hk M) :=
  lengthOfFirst_computable _ (validAt_computable n k hk M) (hasValid n k hk M)

def traceDepth (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (u : List Γ) : ℕ :=
  ((List.range (allTargets n k hk M u).length).map fun i => lengthAt n k hk M (u, i)).foldl max 1

theorem traceDepth_computable (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) :
    Computable (traceDepth n k hk M) := by
  have h := ComputableListMap.range_map (A := List Γ)
    (fun u => (allTargets n k hk M u).length)
    (fun u i => lengthAt n k hk M (u, i))
    (Computable.list_length.comp (allTargets_computable n k hk M))
    (lengthAt_computable n k hk M)
  have hFold : Primrec fun L : List ℕ => L.foldl max 1 :=
    list_foldl .id (const 1) (nat_max.comp (fst.comp snd) (snd.comp snd)).to₂
  exact hFold.to_comp.comp h

private theorem lengthOfFirst_congr {f g : ℕ → Bool} (h : f = g)
    (hf : ∃ i, f i = true) (hg : ∃ i, g i = true) :
    lengthOfFirst f hf = lengthOfFirst g hg := by
  subst g
  rfl

set_option maxSynthPendingDepth 48 in
set_option synthInstance.maxSize 550 in
set_option maxHeartbeats 900000 in
-- Both exact dynamic encodings are instantiated in the certificate search.
theorem lengthAt_exact (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (p : List Γ × ℕ)
    (t : FreeGroup (Gen (CV (machineRelators (n + 1)
      (checks n k hk (EJPrecisionBounds.bounds n) M p.1) M p.1) (markedWord (n + 1)))))
    (ht : FreeGroup.mk (atTarget n k hk M p) = FreeGroup.map encode t)
    (hm : t ∈ Subgroup.normalClosure (Set.range (relator (compiled (machineRelators (n + 1)
      (checks n k hk (EJPrecisionBounds.bounds n) M p.1) M p.1) (markedWord (n + 1)))
      (ordered (machineRelators (n + 1)
      (checks n k hk (EJPrecisionBounds.bounds n) M p.1) M p.1) (markedWord (n + 1)))))) :
    lengthAt n k hk M p = (findCertificate _ t hm).length := by
  let R := machineRelators (n + 1) (checks n k hk (EJPrecisionBounds.bounds n) M p.1) M p.1
  let W := markedWord (n + 1)
  let _ := compiledGenCanonical R W
  let _ := compiledCheckCanonical R W
  let S := fun i => FreeGroup.mk (machineCheck n k hk M (p.1, i))
  have hS (i : checkIdx (compiled R W)) :
      S (encode i) = FreeGroup.map encode (relator (compiled R W) (ordered R W) i) :=
    (machineCheck_exact n k hk M p.1 i).trans
      (FreeGroup.lift_unique (FreeGroup.map encode) (fun _ => rfl)).symm
  have hcode : validAt n k hk M p = checked (genValidator n k hk M p.1)
      (relValidator n k hk M p.1) S (FreeGroup.map encode t) := by
    funext z
    change checked _ _ S (FreeGroup.mk (atTarget n k hk M p)) z = _
    rw [ht]
  have he : ∃ z, checked (genValidator n k hk M p.1) (relValidator n k hk M p.1) S
      (FreeGroup.map encode t) z = true := hcode ▸ hasValid n k hk M p
  have h := lengthOfFirst_eq (genValidator_exact n k hk M p.1) (relValidator_exact n k hk M p.1)
    (relator (compiled R W) (ordered R W)) S hS t he hm
  unfold lengthAt
  exact (lengthOfFirst_congr hcode (hasValid n k hk M p) he).trans h

end Papers.LowTotalDegree.BCSHalting.BaseMachineCertificateDepth
