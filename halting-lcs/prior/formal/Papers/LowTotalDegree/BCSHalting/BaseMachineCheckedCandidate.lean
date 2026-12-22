module

public import Papers.LowTotalDegree.BCSHalting.BaseMachineCertificateValidation
public import Papers.LowTotalDegree.BCSHalting.BaseCertificateNumericMinSearch
import Mathlib.Tactic

/-! Exact computable certificate checker for the concrete compiler,
parameterized by a raw target in the numeric free group. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.BaseMachineCheckedCandidate

open Turing Encodable BaseCodeCanonical
open BaseMachineCertificateValidation BaseMachineCheckComputability
open BaseCertificateNumericRecognition BaseNormalClosureCertificate
open BaseSolutionPresentationOrdered HaltingCompiledGapOrdered
open MatrixMachineWitness (machineRelators markedWord)
open PrecisionMachineChecks (checks)

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Primcodable Γ] [Primcodable Λ] [Fintype Γ] [Fintype Λ]

def accepted (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (p : List Γ × Word) (z : ℕ) :
    Bool :=
  checked (genValidator n k hk M p.1) (relValidator n k hk M p.1)
    (fun i => FreeGroup.mk (machineCheck n k hk M (p.1, i))) (FreeGroup.mk p.2) z

theorem accepted_computable (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) :
    Computable₂ (accepted n k hk M) :=
  checked_computable _ _ _ Prod.snd
    ((genValidator_computable n k hk M).comp (Computable.fst.comp Computable.fst)
      Computable.snd).to₂
    ((relValidator_computable n k hk M).comp (Computable.fst.comp Computable.fst)
      Computable.snd).to₂
    ((machineCheck_computable n k hk M).comp
      ((Computable.fst.comp Computable.fst).pair Computable.snd)).to₂
    Computable.snd

private theorem codeHom_eq_map {V : Type} [Encodable V] (x : FreeGroup (Gen V)) :
    BaseNumericGroupRelators.codeHom x = FreeGroup.map encode x :=
  (FreeGroup.lift_unique (FreeGroup.map encode) (fun _ => rfl)).symm

set_option maxSynthPendingDepth 60 in
set_option synthInstance.maxSize 700 in
set_option maxHeartbeats 800000 in
-- The compiled check alphabet traverses both dependent layout layers.
theorem accepted_exact (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (u : List Γ)
    (w : Word) (z : ℕ)
    (t : FreeGroup (Gen (CV (machineRelators (n + 1)
      (checks n k hk (EJPrecisionBounds.bounds n) M u) M u) (markedWord (n + 1)))))
    (ht : FreeGroup.mk w = FreeGroup.map encode t) :
    let R := machineRelators (n + 1) (checks n k hk (EJPrecisionBounds.bounds n) M u) M u
    let W := markedWord (n + 1)
    accepted n k hk M (u, w) z = certificateAt (relator (compiled R W) (ordered R W)) t z := by
  let R := machineRelators (n + 1) (checks n k hk (EJPrecisionBounds.bounds n) M u) M u
  let W := markedWord (n + 1)
  let _ := compiledGenCanonical R W
  let _ := compiledCheckCanonical R W
  let S := fun i => FreeGroup.mk (machineCheck n k hk M (u, i))
  have hS (i : checkIdx (compiled R W)) :
      S (encode i) = FreeGroup.map encode (relator (compiled R W) (ordered R W) i) :=
    (machineCheck_exact n k hk M u i).trans (codeHom_eq_map _)
  have h := checked_exact (genValidator_exact n k hk M u) (relValidator_exact n k hk M u)
    (relator (compiled R W) (ordered R W)) S hS t z
  change checked _ _ S (FreeGroup.mk w) z = _
  rw [ht]
  exact h

end Papers.LowTotalDegree.BCSHalting.BaseMachineCheckedCandidate
