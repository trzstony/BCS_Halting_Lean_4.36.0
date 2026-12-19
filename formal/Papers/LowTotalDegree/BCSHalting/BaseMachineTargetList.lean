module

public import Papers.LowTotalDegree.BCSHalting.BaseMachineNumericTargets
public import Papers.LowTotalDegree.BCSHalting.EJPrecisionCompilerComputable
import Mathlib.Data.List.GetD
import Mathlib.Tactic

/-! The target list for the concrete base normal-closure search: all
original ordinary relators, followed by the two fixed marker deductions. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.BaseMachineTargetList

open Primrec Turing Encodable BaseNormalClosureCertificate
open BaseMachineNumericTargets HaltingCompiledGapOrdered BaseSolutionPresentationOrdered
open MatrixMachineWitness (machineRelators markedWord)
open PrecisionMachineChecks (checks machineOutput)
open HaltingGroupWitness (Word)

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Primcodable Γ] [Primcodable Λ] [Fintype Γ] [Fintype Λ]

def allTargets (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (u : List Γ) : List RawWord :=
  ((EJPrecisionCompilerComputable.compile n k hk M u).1.map liftWord) ++
    [markerTarget (markedWord (n + 1)), flipTarget]

theorem allTargets_computable (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) :
    Computable (allTargets n k hk M) := by
  have h : Primrec fun l : List (Word (MatrixMachineWitness.Letter (n + 1))) =>
      l.map liftWord ++ [markerTarget (markedWord (n + 1)), flipTarget] :=
    list_append.comp (list_map .id (liftWord_rec.comp snd).to₂) (const _)
  exact h.to_comp.comp (Computable.fst.comp
    (EJPrecisionCompilerComputable.compile_computable n k hk M))

set_option maxSynthPendingDepth 36 in
theorem originalWords (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (u : List Γ)
    (w : Word (MatrixMachineWitness.Letter (n + 1))) :
    let R := machineRelators (n + 1) (checks n k hk (EJPrecisionBounds.bounds n) M u) M u
    w ∈ (EJPrecisionCompilerComputable.compile n k hk M u).1 ↔ ∃ i, w = R i := by
  let c := checks n k hk (EJPrecisionBounds.bounds n) M u
  let L := (machineOutput n k hk (EJPrecisionBounds.bounds n) M u).1
  let R := machineRelators (n + 1) c M u
  have h := (EJPrecisionCompilerComputable.compile_exact n k hk M u).1
  have hL : L = (List.ofFn fun i : Fin L.length => R (.inl i)) := by
    change L = List.ofFn (fun i : Fin L.length => L.get i)
    simpa only [List.get_eq_getElem] using (List.ofFn_getElem (xs := L)).symm
  change w ∈ (EJPrecisionCompilerComputable.compile n k hk M u).1 ↔ ∃ i, w = R i
  rw [h.trans (congrArg (fun l => l ++ List.ofFn (fun i : Fin 4 => R (.inr i))) hL)]
  simp only [List.mem_append, List.mem_ofFn]
  constructor
  · rintro (⟨i, h⟩ | ⟨i, h⟩)
    · exact ⟨.inl i, h.symm⟩
    · exact ⟨.inr i, h.symm⟩
  · rintro ⟨i | i, rfl⟩
    · exact .inl ⟨i, rfl⟩
    · exact .inr ⟨i, rfl⟩

set_option maxSynthPendingDepth 45 in
private theorem targets_sound_generic {I K : Type} [DecidableEq I] [DecidableEq K]
    [Encodable I] [Encodable K] (R : K → Word I) (W : Word I)
    (L : List (Word I)) (hL : ∀ w ∈ L, ∃ i, w = R i) (w : RawWord)
    (hw : w ∈ L.map liftWord ++ [markerTarget W, flipTarget]) :
    ∃ t : FreeGroup (Gen (CV R W)), FreeGroup.mk w = FreeGroup.map encode t ∧
      t ∈ Subgroup.normalClosure (Set.range (relator (compiled R W) (ordered R W))) := by
  let H := compiledDeductions R W
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with ⟨p, hp, rfl⟩ | rfl | rfl
  · obtain ⟨i, rfl⟩ := hL p hp
    exact ⟨oldHom R W (asFree (R i)), liftWord_exact R W (R i), H.old i⟩
  · exact ⟨_, markerTarget_exact R W, H.marker⟩
  · exact ⟨_, flipTarget_exact R W, H.flip⟩

set_option maxSynthPendingDepth 45 in
theorem targets_sound (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (u : List Γ)
    (w : RawWord) (hw : w ∈ allTargets n k hk M u) :
    let R := machineRelators (n + 1) (checks n k hk (EJPrecisionBounds.bounds n) M u) M u
    let W := markedWord (n + 1)
    ∃ t : FreeGroup (Gen (CV R W)), FreeGroup.mk w = FreeGroup.map encode t ∧
      t ∈ Subgroup.normalClosure (Set.range (relator (compiled R W) (ordered R W))) := by
  let R := machineRelators (n + 1) (checks n k hk (EJPrecisionBounds.bounds n) M u) M u
  let W := markedWord (n + 1)
  let L := (EJPrecisionCompilerComputable.compile n k hk M u).1
  have hL : ∀ w ∈ L, ∃ i, w = R i := fun w => (originalWords n k hk M u w).1
  exact targets_sound_generic R W L hL w hw

end Papers.LowTotalDegree.BCSHalting.BaseMachineTargetList
