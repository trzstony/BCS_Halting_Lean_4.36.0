module

public import Papers.LowTotalDegree.BCSHalting.MatrixMachineSerialization

/-! The adjustable wire rows implement the audited three-branch law exactly.
This covers both repeated visible questions and attained perfection under
the private-slope relabeling, rather than merely bounding the encoded value. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.AdjustableVerifierWireLaw

open QuantumParallelRepetition ThreeVariableVerifierCore VerifierWireFormat
open AdjustableVerifierSerialization RationalComparisonRows RationalVerifierCode
open VerifierSlopeRenaming

variable {F X Y : Type} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod 2) F] [CharP F 2] [Fintype X] [Fintype Y]
  {q b k : ℕ}

theorem exists_perfect_iff (enc : F ≃ Fin q) (T : TraceTable F)
    (D : AffineGameReuse.Data X Y k) (hb : ∀ x, D.width x ≤ b) (hk : 0 < k)
    (α : ℚ) (hα : 0 < α) (hα₁ : α < 1) :
    (∃ S : Strategy (game (rationalAt enc T D hb hk α hα hα₁)), S.winProbability = 1) ↔
      ∃ S : Strategy (AdjustableVerifierSoundness.verifier (F := F) D hb hk α hα hα₁),
        S.winProbability = 1 := by
  rw [← renamed_game_eq enc T D hb hk α hα hα₁]
  constructor
  · rintro ⟨S, hS⟩
    exact ⟨VerifierCodeRenaming.forward (varPerm enc D) S,
      (VerifierCodeRenaming.forward_win _ _).trans hS⟩
  · rintro ⟨S, hS⟩
    exact ⟨VerifierCodeRenaming.back (varPerm enc D) S,
      (VerifierCodeRenaming.back_win _ _).trans hS⟩

theorem renamed_weight {I V V' : Type} [Fintype I] [Fintype V] [Fintype V']
    (σ : V ≃ V') (S : Sampler I V) (r : Equation V) (v : V) :
    (game (VerifierCodeRenaming.sampler σ S)).questionWeight
      (VerifierCodeRenaming.renameEquation σ r) (σ v) = (game S).questionWeight r v := by
  classical
  unfold game SampledComparisonGame.pushedWeight
  apply Finset.sum_congr rfl
  intro i _
  have hTest :
      ((VerifierCodeRenaming.sampler σ S).row i = VerifierCodeRenaming.renameEquation σ r ∧
        ((VerifierCodeRenaming.sampler σ S).row i).1 ((VerifierCodeRenaming.sampler σ S).slot i) =
          σ v) ↔ S.row i = r ∧ (S.row i).1 (S.slot i) = v := by
    change (VerifierCodeRenaming.renameEquation σ (S.row i) =
      VerifierCodeRenaming.renameEquation σ r ∧ σ ((S.row i).1 (S.slot i)) = σ v) ↔ _
    simp only [(VerifierCodeRenaming.renameEquation σ).injective.eq_iff, σ.injective.eq_iff]
  by_cases h : S.row i = r ∧ (S.row i).1 (S.slot i) = v
  · rw [ite_eq_left (hTest.mpr h), ite_eq_left h]
    rfl
  · rw [ite_eq_right (fun h' => h (hTest.mp h')), ite_eq_right h]

variable [Encodable X] [Encodable Y]

set_option synthInstance.maxSize 512 in
theorem wireWeight_eq (enc : F ≃ Fin q) (T : TraceTable F) (D : AffineGameReuse.Data X Y k)
    (hb : ∀ x, D.width x ≤ b) (hk : 0 < k) (α : ℚ) (hα : 0 < α) (hα₁ : α < 1)
    (r : Equation (Variable (F := F) D)) (v : Variable (F := F) D) :
    let _ : Encodable F := Encodable.ofEquiv (Fin q) enc
    (wireWeight (AdjustableVerifierSerialization.serialize enc T D hb hk α hα hα₁)
        (encodeEquation r) (Encodable.encode v) : ℝ) =
      (AdjustableVerifierSoundness.verifier (F := F) D hb hk α hα hα₁).questionWeight
        (VerifierCodeRenaming.renameEquation (varPerm enc D) r) (varPerm enc D v) := by
  let _ : Encodable F := Encodable.ofEquiv (Fin q) enc
  let _ : DecidableEq (Variable (F := F) D) := Encodable.decidableEqOfEncodable _
  let C := codeAt enc T D hb hk α hα hα₁
  have h := (congrArg (fun z : ℚ => (z : ℝ)) (VerifierWireFormat.wireWeight_eq C r v)).trans
    (RationalVerifierCode.pairWeight_eq C r v).symm
  exact h.trans ((renamed_weight (varPerm enc D)
    (rationalAt enc T D hb hk α hα hα₁) r v).symm.trans
    (congrArg (fun P => P.questionWeight (VerifierCodeRenaming.renameEquation (varPerm enc D) r)
      (varPerm enc D v)) (renamed_game_eq enc T D hb hk α hα hα₁)))

set_option synthInstance.maxSize 512 in
theorem rows_normalized (enc : F ≃ Fin q) (T : TraceTable F) (D : AffineGameReuse.Data X Y k)
    (hb : ∀ x, D.width x ≤ b) (hk : 0 < k) (α : ℚ) (hα : 0 < α) (hα₁ : α < 1) :
    ((AdjustableVerifierSerialization.serialize enc T D hb hk α hα hα₁).map WireRow.mass).sum =
      1 := by
  let _ : Encodable F := Encodable.ofEquiv (Fin q) enc
  let C := codeAt enc T D hb hk α hα hα₁
  change ((VerifierWireFormat.serialize C).map WireRow.mass).sum = 1
  rw [VerifierWireFormat.serialize, List.map_map, sum_sortedUniv]
  exact C.normalized

set_option synthInstance.maxSize 512 in
theorem row_properties (enc : F ≃ Fin q) (T : TraceTable F) (D : AffineGameReuse.Data X Y k)
    (hb : ∀ x, D.width x ≤ b) (hk : 0 < k) (α : ℚ) (hα : 0 < α) (hα₁ : α < 1)
    (r : WireRow) (hr : r ∈ AdjustableVerifierSerialization.serialize enc T D hb hk α hα hα₁) :
    Function.Injective r.atSlot ∧ 0 ≤ r.mass := by
  let _ : Encodable F := Encodable.ofEquiv (Fin q) enc
  let C := codeAt enc T D hb hk α hα hα₁
  change r ∈ VerifierWireFormat.serialize C at hr
  obtain ⟨j, rfl⟩ := (mem_serialize C r).mp hr
  exact ⟨encodeRow_distinct C j, C.nonneg j⟩

open Turing MatrixMachineBase MatrixMachineVerifier HaltingGroupWitness

variable {Γ Λ K : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
  [Fintype K] [DecidableEq K] [Encodable K]

set_option maxSynthPendingDepth 32 in
set_option synthInstance.maxSize 512 in
theorem machine_rows_normalized (enc : F ≃ Fin q) (T : TraceTable F)
    (n : ℕ) (checks : K → Word (MatrixMachineWitness.Letter n))
    (M : TM0.Machine Γ Λ) (input : List Γ) (C cap g α : ℚ)
    (hC : 0 < C) (hcap : 0 < cap) (hg : 0 < g) (hα : 0 < α) (hα₁ : α < 1) :
    ((MatrixMachineSerialization.adjustableRows enc T n checks M input C cap g α hC hcap hg
      hα hα₁).map WireRow.mass).sum = 1 := by
  let _ := variableOrder n checks M input
  let D := layout n checks M input
  let k := AdjustableVerifierRepetition.copyCountAt
    (MatrixMachineBase.Variable n (signedRelators n checks M input)) C cap g
  exact rows_normalized enc T (RepeatedAffineData.data (BaseAffineData.data D) k)
    (BaseToRevisedVerifier.repeatedWidth D)
    (AdjustableVerifierRepetition.copyCountAt_pos C cap g hC hcap hg) α hα hα₁

end Papers.LowTotalDegree.BCSHalting.AdjustableVerifierWireLaw
