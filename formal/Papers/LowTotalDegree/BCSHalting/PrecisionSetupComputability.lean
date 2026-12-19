module

public import Papers.LowTotalDegree.BCSHalting.PrimitiveTransvectionWords
public import Papers.LowTotalDegree.BCSHalting.PrecisionWordTablesComputable
public import Papers.LowTotalDegree.BCSHalting.PrecisionOutputClosure
public import Papers.LowTotalDegree.BCSHalting.PrecisionProgramConstructors
import Mathlib.Tactic

/-! Raw circuits compute the exact growing lists and original kill words. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionSetupComputability

open Primrec
open PrecisionFiniteCompiler PrecisionGateLists PrecisionGateComputability
open PrecisionTransvectionLists PrecisionCanonicalWords PrecisionLambda
open PrecisionConjugationTests PrecisionPOneWords PrecisionWordTablesComputable
open PrecisionWordComputability PrimitiveTransvectionWords
open PrecisionCircuitPrograms PrecisionProgramConstructors
open PrecisionOutputComputability PrecisionOutputClosure
open MatrixMachineWitness MatrixGroupGeneration MatrixSOSKazhdanInputs PrimitiveMatrixWord
open MatrixRationalSOSSearch
open HaltingGroupWitness (Word wordInverse)
open FourRelatorCompiler (Generator)

def rawValue (p : Code) : P :=
  ((p.foldl (fun a t => step t a) []).head?.getD ([], [])).1

theorem rawValue_exact (p : RelatorExpr Generator) : rawValue (program p) = evaluate p := by
  rw [rawValue, run_program]
  rfl

theorem rawValue_rec : Primrec rawValue :=
  fst.comp <| option_getD.comp
    (list_head?.comp (list_foldl .id (const []) <|
      (step_rec.comp (snd.comp snd) (fst.comp snd)).to₂))
    (const ([], []))

private theorem fixedFlatMap_rec {A J W : Type} [Primcodable A] [Primcodable W]
    (L : List J) (f : A → J → List W) (hf : ∀ j, Primrec (fun a => f a j)) :
    Primrec fun a => L.flatMap (f a) := by
  induction L with
  | nil => exact const []
  | cons j L ih => exact list_append.comp (hf j) ih

private theorem elementaryWords_rec (n : ℕ) : Primrec (elementaryWords n) :=
  fixedFlatMap_rec _ _ fun ij =>
    list_map .id (((elementaryWord_rec n).comp (const ij) snd).to₂)

theorem products_rec (n : ℕ) : Primrec₂ (products n) :=
  list_map (boundedWords_rec.comp ((elementaryWords_rec n).comp snd) fst)
    (list_flatten.comp snd).to₂

theorem selected_computable (n k : ℕ) :
    Computable fun B => selected n k B (lambdaWords n) :=
  selected_computable_from_products n (products n k) ((products_rec n).comp (const k) .id).to_comp
    (lambdaWords n)

theorem pOneRequests_rec (n : ℕ) : Primrec (pOneRequests n) :=
  fixedFlatMap_rec _ _ fun ij : POIndices (n + 1) =>
    list_map .id (((pOneWord_rec n ij.val.property ij.property).comp snd).to₂)

def rawKillBridge (n : ℕ) (p : Code) : Word (Letter n) :=
  codedKill n p ++ wordInverse (relabel (pLabel n) (canonicalP n (elementaryWord n
    (killIndex n) (rawValue p))))

theorem rawKillBridge_exact (n : ℕ) (p : RelatorExpr Generator) :
    rawKillBridge n (program p) = killBridge n p := by
  rw [rawKillBridge, codedKill_exact, rawValue_exact]
  rfl

theorem rawKillBridge_computable (n : ℕ) : Computable (rawKillBridge n) :=
  Computable.list_append.comp (codedKill_rec n).to_comp
    ((wordInverse_rec.comp (relabel_rec (pLabel n))).to_comp.comp
      ((canonicalP_computable n).comp
        ((elementaryWord_rec n).comp (const (killIndex n)) rawValue_rec).to_comp))

def wireSetup (n k : ℕ) (C : List Code) : Setup n :=
  let D := gatePrograms (witnessCode :: C)
  let B := depthClosure D k
  let L := selected (n + 1) k B (lambdaWords (n + 1))
  let P₁ := pOneRequests n B
  let H := hRequests (n + 1) L
  let C₀ := ExecutableTrueIdentities.trueIdentities (n + 1) k
  let C₁ := multiplicationTests (n + 1) L
  let C₂ := conjugationTests (n + 1) L
  let C₃ := P₁.map (bridgePOne (n + 1))
  let C₄ := C.map (rawKillBridge (n + 1))
  ⟨D, B, L, P₁, H, C₀ ++ C₁ ++ C₂ ++ C₃ ++ C₄⟩

theorem wireSetup_exact (n k : ℕ) (f : Fin 4 → RelatorExpr Generator) :
    wireSetup n k ((List.ofFn f).map program) = setup n k f FourRelatorCompiler.witness := by
  have hGate := gatePrograms_exact f FourRelatorCompiler.witness
  rw [List.map_cons, program_witness] at hGate
  simp only [wireSetup, setup, hGate, List.map_map, Function.comp_def, rawKillBridge_exact]

theorem wireSetup_gates_rec (n k : ℕ) : Primrec fun C => (wireSetup n k C).gates :=
  gatePrograms_rec.comp (list_cons.comp (const witnessCode) .id)

theorem wireSetup_depth_rec (n k : ℕ) : Primrec fun C => (wireSetup n k C).depth :=
  depthClosure_rec.comp (wireSetup_gates_rec n k) (const k)

theorem wireSetup_top_computable (n k : ℕ) : Computable fun C => (wireSetup n k C).top :=
  (selected_computable (n + 1) k).comp (wireSetup_depth_rec n k).to_comp

theorem wireSetup_pOne_rec (n k : ℕ) : Primrec fun C => (wireSetup n k C).pOne :=
  (pOneRequests_rec n).comp (wireSetup_depth_rec n k)

theorem wireSetup_h_computable (n k : ℕ) : Computable fun C => (wireSetup n k C).h :=
  (hRequests_computable (n + 1)).comp (wireSetup_top_computable n k)

theorem wireSetup_directChecks_computable (n k : ℕ) :
    Computable fun C => (wireSetup n k C).directChecks := by
  have hL := wireSetup_top_computable n k
  have hC₀ : Computable fun _ : List Code => ExecutableTrueIdentities.trueIdentities (n + 1) k :=
    Computable.const _
  have hC₁ := (multiplicationTests_rec (n + 1)).to_comp.comp hL
  have hC₂ := (conjugationTests_computable (n + 1)).comp hL
  have hC₃ := ComputableListMap.list_map
    (fun a => (wireSetup n k a).pOne) (fun _ => bridgePOne (n + 1)) []
    (wireSetup_pOne_rec n k).to_comp ((bridgePOne_computable (n + 1)).comp Computable.snd).to₂
  have hC₄ := ComputableListMap.list_map (fun a : List Code => a)
    (fun _ => rawKillBridge (n + 1)) [] Computable.id
    ((rawKillBridge_computable (n + 1)).comp Computable.snd).to₂
  exact Computable.list_append.comp
    (Computable.list_append.comp (Computable.list_append.comp
      (Computable.list_append.comp hC₀ hC₁) hC₂) hC₃) hC₄

theorem wireOutput_computable (n k : ℕ) (hk : 0 < k) (h : Bounds n) :
    Computable fun C => rawOutput hk (wireSetup n k C) h := by
  have ht := wireSetup_top_computable n k
  have hp := (wireSetup_pOne_rec n k).to_comp
  have hh := wireSetup_h_computable n k
  have hd := wireSetup_directChecks_computable n k
  have hN := count_computable (wireSetup n k) (wireSetup_gates_rec n k).to_comp
    (wireSetup_depth_rec n k).to_comp ht hp hh hd
  exact rawOutput_computable_of_computable (fun _ => k) (wireSetup n k) (fun _ => hk) h
    (Computable.const k) hN ht hp hh hd

end Papers.LowTotalDegree.BCSHalting.PrecisionSetupComputability
