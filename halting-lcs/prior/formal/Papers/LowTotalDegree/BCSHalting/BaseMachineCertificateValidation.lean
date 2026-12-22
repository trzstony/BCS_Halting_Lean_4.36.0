module

public import Papers.LowTotalDegree.BCSHalting.BaseDynamicAlphabet
public import Papers.LowTotalDegree.BCSHalting.BaseDynamicChecks
import Mathlib.Tactic

/-! Total validators for the concrete machine's generator and relator
alphabets. Their types and byte codes are the ones used by the existing
dependent normal-closure certificate search. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.BaseMachineCertificateValidation

open Turing Encodable BaseCodeCanonical BaseCodeRecognition BaseDynamicAlphabet BaseDynamicChecks
open HaltingLinearCompiler BaseSlofstraCompiler MatrixMachineCodeOrder
open BaseMachineRowComputability BaseLayoutNumericTable
open BaseRowOrder BaseSolutionPresentationOrdered HaltingCompiledGapOrdered
open MatrixMachineWitness (machineRelators markedWord)
open PrecisionMachineChecks (checks)

instance varCanonical {I K : Type} [Encodable I] [Canonical I] [Encodable K] [Canonical K]
    (r : K → List I) : Canonical (Var I K r) :=
  BaseCodeCanonical.ofEquiv (varCode r)

instance niceCanonical {V C : Type} [Encodable V] [Canonical V] [Encodable C] [Canonical C] :
    Canonical (NiceVar V C) := BaseCodeCanonical.ofEquiv (niceCode V C)

instance sixCanonical {V C : Type} [Encodable V] [Canonical V] [Encodable C] [Canonical C] :
    Canonical (SixVar V C) := BaseCodeCanonical.ofEquiv (sixCode V C)

set_option maxSynthPendingDepth 45 in
theorem compiledGenCanonical {I K : Type} [Encodable I] [Canonical I] [Encodable K] [Canonical K]
    (R : K → HaltingGroupWitness.Word I) (W : HaltingGroupWitness.Word I) :
    Canonical (Gen (CV R W)) := by
  infer_instance

set_option maxSynthPendingDepth 45 in
theorem compiledCheckCanonical {I K : Type} [DecidableEq I] [DecidableEq K]
    [Encodable I] [Canonical I] [Encodable K] [Canonical K]
    (R : K → HaltingGroupWitness.Word I) (W : HaltingGroupWitness.Word I) :
    Canonical (checkIdx (compiled R W)) := by
  let D := compiled R W
  let _ : DecidableEq (CV R W) := HaltingLinearCompiler.compiledVarDecidableEq (involutory R W)
  exact checkCanonical D

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Primcodable Γ] [Primcodable Λ] [Fintype Γ] [Fintype Λ]

def input (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (u : List Γ) : Inputs :=
  (finiteCodes (A := PrecisionSignedCompiler.Alphabet n), machineTable n k hk M u)

theorem input_computable (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) :
    Computable (input n k hk M) :=
  (Computable.const _).pair (machineTable_computable n k hk M)

def varValidator (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (u : List Γ) : Validator :=
  finalVarValid (input n k hk M u)

def rowValidator (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (u : List Γ) : Validator :=
  finalRowValid (input n k hk M u)

def genValidator (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (u : List Γ) : Validator :=
  genValid (varValidator n k hk M u)

def relValidator (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (u : List Γ) : Validator :=
  checkValid (rowValidator n k hk M u) (varValidator n k hk M u)
    (fun i => (machineRow n k hk M (u, i)).1)

theorem genValidator_computable (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) :
    Computable₂ (genValidator n k hk M) := by
  have h : Primrec₂ fun A : Inputs => genValid (finalVarValid A) :=
    sum_rec finalVarValid_rec (unit_rec.comp Primrec.snd)
  exact h.to_comp.comp ((input_computable n k hk M).comp Computable.fst) Computable.snd

theorem relValidator_computable (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) :
    Computable₂ (relValidator n k hk M) := by
  have hI : Computable (fun p : List Γ × ℕ => input n k hk M p.1) :=
    (input_computable n k hk M).comp Computable.fst
  have hr : Computable₂ (rowValidator n k hk M) :=
    finalRowValid_rec.to_comp.comp hI Computable.snd
  have hv : Computable₂ (varValidator n k hk M) :=
    finalVarValid_rec.to_comp.comp hI Computable.snd
  have hs : Computable₂ (fun u i => (machineRow n k hk M (u, i)).1) :=
    Computable.fst.comp (machineRow_computable n k hk M)
  exact checkValid_computable _ _ _ hr hv hs

theorem machineTable_mem (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (u : List Γ) :
    let r := MatrixMachineBase.signedRelators
      (n + 1) (checks n k hk (EJPrecisionBounds.bounds n) M u) M u
    ∀ a, a ∈ machineTable n k hk M u ↔ ∃ i, a = (encode i, (r i).map encode) := by
  dsimp only
  intro a
  have h := (PrecisionSignedCompiler.signed_exact n k hk M u).1
  unfold machineTable
  rw [h]
  change a ∈ pack ((blocks _).map (List.map encode)) ↔ _
  rw [map_blocks, pack_blocks]

theorem keys_correct (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (u : List Γ) :
    Recognizes (keys (input n k hk M u))
      (Key (PrecisionMachineChecks.machineOutput n k hk
        (EJPrecisionBounds.bounds n) M u).1.length) :=
  fun z => by
    change ((machineTable n k hk M u).lookup z).isSome = true ↔ _
    rw [List.lookup_isSome_iff]
    constructor
    · rintro ⟨a, ha, hz⟩
      obtain ⟨i, rfl⟩ := (machineTable_mem n k hk M u a).1 ha
      exact ⟨i, by simpa using hz⟩
    · rintro ⟨i, rfl⟩
      refine ⟨_, (machineTable_mem n k hk M u _).2 ⟨i, rfl⟩, ?_⟩
      simp

set_option maxSynthPendingDepth 45 in
private theorem alphabets_exact (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (u : List Γ) :
    let r := MatrixMachineBase.signedRelators
      (n + 1) (checks n k hk (EJPrecisionBounds.bounds n) M u) M u
    Recognizes (varValidator n k hk M u) (FinalVar (Var _ _ r) (ConjIdx r)) ∧
      Recognizes (rowValidator n k hk M u) (MatrixMachineBase.Row (n + 1) r) := by
  let r := MatrixMachineBase.signedRelators
    (n + 1) (checks n k hk (EJPrecisionBounds.bounds n) M u) M u
  let A := input n k hk M u
  have hi : Recognizes (letters A) (PrecisionSignedCompiler.Alphabet n) :=
    finiteCodes_spec (PrecisionSignedCompiler.Alphabet n)
  have hT := machineTable_exact n k hk M u
  have hK := keys_correct n k hk M u
  have hv := varCodeValid_spec r A hi hK hT
  have hc := conjCodeValid_spec r A hi hK hT
  exact ⟨finalVarValid_spec r A hv hc, finalRowValid_spec r A hi hv hc⟩

set_option maxSynthPendingDepth 45 in
theorem genValidator_exact (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (u : List Γ) :
    let R := machineRelators (n + 1) (checks n k hk (EJPrecisionBounds.bounds n) M u) M u
    let W := markedWord (n + 1)
    Recognizes (genValidator n k hk M u) (Gen (CV R W)) :=
  sum_spec (alphabets_exact n k hk M u).1 unit_spec

set_option maxSynthPendingDepth 45 in
set_option synthInstance.maxSize 500 in
theorem relValidator_exact (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (u : List Γ) :
    let R := machineRelators (n + 1) (checks n k hk (EJPrecisionBounds.bounds n) M u) M u
    let W := markedWord (n + 1)
    Recognizes (relValidator n k hk M u) (checkIdx (compiled R W)) := by
  let R := machineRelators (n + 1) (checks n k hk (EJPrecisionBounds.bounds n) M u) M u
  let W := markedWord (n + 1)
  let _ : DecidableEq (CV R W) := HaltingLinearCompiler.compiledVarDecidableEq (involutory R W)
  have h := alphabets_exact n k hk M u
  apply checkValid_spec (compiled R W) h.2 h.1
  intro i v
  have hRow : (machineRow n k hk M (u, encode i)).1 =
      ((ordered R W).letters i).map encode :=
    congrArg Prod.fst (machineRow_exact n k hk M u i)
  change (encode v ∈ (machineRow n k hk M (u, encode i)).1) ↔ _
  calc
    _ ↔ encode v ∈ ((ordered R W).letters i).map encode :=
      Iff.of_eq (congrArg (fun l : List ℕ => encode v ∈ l) hRow)
    _ ↔ v ∈ (ordered R W).letters i := List.mem_map_of_injective encode_injective
    _ ↔ _ := by
      rw [← (ordered R W).toFinset_eq]
      simp only [List.mem_toFinset]

end Papers.LowTotalDegree.BCSHalting.BaseMachineCertificateValidation
