module

public import Papers.LowTotalDegree.ProjectionPCPShortDecodedBudget
public import Papers.LowTotalDegree.ProjectionPCPShortPOVMReindex
import Mathlib.Tactic

/-! Choose the dependent family after separately decoding each finite
answer alphabet. Rebuilding a measurement changes only its sum proof. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPShortDecodedBudget

open Matrix Finset Cslib.Quantum
open BCSHalting BCSHalting.RecoveryPuncturedDesign
open ProjectionPCPShortTables ProjectionPCPShortStrategy ProjectionPCPShortUniformDecode
open ProjectionPCPShortRepairAverage ProjectionPCPShortRepairChain
open ProjectionPCPShortPOVMTransport ProjectionPCPShortPOVMReindex
open scoped BigOperators ComplexOrder

section Local

variable {J ι κ : Type} [Fintype J] [dJ : DecidableEq J]
variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private abbrev canonicalWordFintype (J : Type) [Fintype J] [DecidableEq J] :
    Fintype (Point J Bit → Bit) := inferInstance

private structure Local (ρ : Matrix (ι × κ) (ι × κ) ℂ)
    (A : OrderedPair J Bit → POVM (Fin 4) ι) (B : Point J Bit → POVM Bit κ) where
  P : POVM (Point J Bit → Bit) ι
  Q : POVM (Point J Bit → Bit) κ
  Pproj : EndToEnd.IsProjPOVM P
  Qproj : EndToEnd.IsProjPOVM Q
  Psupp : ∀ w ∉ traceCode, P.effect w = 0
  Qsupp : ∀ w ∉ traceCode, Q.effect w = 0
  point : meanPoint ρ B P ≤ sharpBlockConstant 3 * uniformLoss ρ A B
  pair : pair ρ P Q ≤ sharpBlockConstant 3 * uniformLoss ρ A B

private theorem expect_transport {X : Type} {f g u v : Fintype X}
    {a b : X → ℝ} {c : ℝ}
    (he : (𝔼 x ∈ @univ X f, a x) = 𝔼 x ∈ @univ X g, b x)
    (hl : (𝔼 x ∈ @univ X u, b x) ≤ c) :
    (𝔼 x ∈ @univ X v, a x) ≤ c :=
  (le_of_eq ((expect_inst v f a).trans (he.trans (expect_inst g u b)))).trans hl

set_option maxHeartbeats 400000 in
-- Instantiate the punctured block theorem with its ordered finite sampler.
private theorem local_exists (hn : 2 < Fintype.card (J → Bit))
    {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (A : OrderedPair J Bit → POVM (Fin 4) ι) (B : Point J Bit → POVM Bit κ) :
    Nonempty (Local ρ A B) := by
  have hDec : dJ = Classical.decEq J := Subsingleton.elim _ _
  subst dJ
  classical
  obtain ⟨P, Q, hPj, hQj, hP, hQ, ht, hu⟩ := decode_uniform (J := J) (F := Bit) hn hρ hρ1 A B
  let P' : @POVM (Point J Bit → Bit) ι (canonicalWordFintype J) _ _ :=
    rebuild (g := canonicalWordFintype J) P
  let Q' : @POVM (Point J Bit → Bit) κ (canonicalWordFintype J) _ _ :=
    rebuild (g := canonicalWordFintype J) Q
  refine ⟨⟨P', Q', ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact rebuild_proj _ hPj
  · exact rebuild_proj _ hQj
  · intro w hw
    exact (rebuild_effect P w).trans (hP w hw)
  · intro w hw
    exact (rebuild_effect Q w).trans (hQ w hw)
  · have hPoint (x : Point J Bit) :=
      prob_rebuild_left (g := canonicalWordFintype J) ρ P (B x) (fun w y => w x ≠ y)
    have hLift := Finset.expect_congr (s := (univ : Finset (Point J Bit))) rfl
      (fun x _ => hPoint x)
    unfold meanPoint decoded P'
    exact expect_transport hLift ht
  · unfold pair P' Q'
    rw [prob_rebuild]
    exact hu

end Local

variable {Name ι κ : Type} {I : Name → Type}
variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

theorem exists_decoded (S : Strategy I ι κ) (hn : ∀ i, 2 < Fintype.card (I i → Bit)) :
    Nonempty (Decoded S) := by
  let d (i : Name) : Local S.state (fun p => S.alice (.uniform i p)) (rawBob S i) :=
    Classical.choice (local_exists (hn i) S.positive S.normalized
      (fun p => S.alice (.uniform i p)) (rawBob S i))
  exact ⟨⟨fun i => (d i).P, fun i => (d i).Q, fun i => (d i).Pproj, fun i => (d i).Qproj,
    fun i => (d i).Psupp, fun i => (d i).Qsupp, fun i => (d i).point, fun i => (d i).pair⟩⟩

end Papers.LowTotalDegree.ProjectionPCPShortDecodedBudget
