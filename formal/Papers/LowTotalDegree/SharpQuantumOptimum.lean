module

public import Papers.LowTotalDegree.SharpClassicalDependence
public import Papers.LowTotalDegree.BCSHalting.ContinuousSharpBlock
import Mathlib.Tactic

/-! The optimal constant is attained. Only fixed finite-dimensional
compactness is used; no measurable selection of projectors is needed. -/

@[expose] public section

namespace Papers.LowTotalDegree.SharpClassicalDependence

open Matrix Set Cslib.Quantum BCSHalting
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator

variable {X S I J : Type} [Fintype X] [DecidableEq X] [Fintype S]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

local notation "D" => Matrix (I × J) (I × J) ℂ
local notation "Action" => DecoderPair I J (X → S)

noncomputable def maxDecoderError (ρ : D) (μ : Finset X → ℝ)
    (A : Finset X → POVM (X → S) I) (B : X → POVM S J) (P : Action) : ℝ :=
  max (rawDecodeLeft ρ P.1 (fun x => (B x).effect))
    (max (rawDecodeAgree ρ P.1 P.2) (rawDecodeWhole ρ μ (fun b => (A b).effect) P.2))

theorem maxDecoderError_continuous (ρ : D) (μ : Finset X → ℝ)
    (A : Finset X → POVM (X → S) I) (B : X → POVM S J) :
    Continuous (maxDecoderError ρ μ A B) :=
  (continuous_rawDecodeLeft continuous_const continuous_fst continuous_const).max
    ((continuous_rawDecodeAgree continuous_const continuous_fst continuous_snd).max
      (continuous_rawDecodeWhole μ continuous_const continuous_const continuous_snd))

theorem optimal_error_threshold (C : Finset (X → S)) (hC : C.Nonempty) (ρ : D)
    (μ : Finset X → ℝ) (A : Finset X → POVM (X → S) I) (B : X → POVM S J) :
    ∃ r : ℝ, ∀ K : ℝ, MixedBlock.ThreeBounds ρ C μ A B K (MixedBlock.loss ρ μ A B) ↔
      r ≤ K * MixedBlock.loss ρ μ A B := by
  let K : Set Action := supportedProjectors I C ×ˢ supportedProjectors J C
  have hK : IsCompact K := (supportedProjectors_compact C).prod (supportedProjectors_compact C)
  have hne : K.Nonempty :=
    (supportedProjectors_nonempty hC).prod (supportedProjectors_nonempty hC)
  obtain ⟨m, hm, hMin⟩ :=
    hK.exists_isMinOn hne (maxDecoderError_continuous ρ μ A B).continuousOn
  refine ⟨maxDecoderError ρ μ A B m, fun t => ?_⟩
  constructor
  · rintro ⟨P, Q, hP, hQ, hp, hq, hL, hE, hW⟩
    have hP' : Filter.IsProjMeas P.effect :=
      ⟨fun w => ⟨(P.posSemidef w).isHermitian.eq, hP w⟩, P.sum_effect⟩
    have hQ' : Filter.IsProjMeas Q.effect :=
      ⟨fun w => ⟨(Q.posSemidef w).isHermitian.eq, hQ w⟩, Q.sum_effect⟩
    have hMem : (P.effect, Q.effect) ∈ K := ⟨⟨hP',hp⟩, ⟨hQ',hq⟩⟩
    exact (hMin hMem).trans (max_le_iff.mpr ⟨hL, max_le_iff.mpr ⟨hE,hW⟩⟩)
  · intro hb
    have hP : Filter.IsProjMeas m.1 := hm.1.1
    have hQ : Filter.IsProjMeas m.2 := hm.2.1
    let P : POVM (X → S) I := ⟨m.1, (ResidualBoost.projMeas_isPOVM hP).1, hP.2⟩
    let Q : POVM (X → S) J := ⟨m.2, (ResidualBoost.projMeas_isPOVM hQ).1, hQ.2⟩
    have hh := (max_le_iff.mp hb)
    have hh' := max_le_iff.mp hh.2
    exact ⟨P, Q, fun w => (hP.1 w).2, fun w => (hQ.1 w).2, hm.1.2, hm.2.2,
      hh.1, hh'.1, hh'.2⟩

open scoped Classical in
theorem quantumConstants_closed (C : Finset (X → S)) (hC : C.Nonempty)
    (L : Finset X → (X → S) → Prop) (μ : Finset X → ℝ) :
    IsClosed (quantumConstants C L μ) := by
  have he : quantumConstants C L μ = {k | 0 ≤ k} ∩
      ⋂ n : ℕ, ⋂ m : ℕ, ⋂ ρ : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ,
      ⋂ (_ : ρ.PosSemidef), ⋂ (_ : ρ.trace = 1),
      ⋂ A : (Finset X → POVM (X → S) (Fin n)), ⋂ B : (X → POVM S (Fin m)),
      ⋂ (_ : ∀ b, μ b ≠ 0 → ∀ g, ¬ L b g → (A b).effect g = 0),
      {k | MixedBlock.ThreeBounds ρ C μ A B k (MixedBlock.loss ρ μ A B)} := by
    ext k
    simp only [quantumConstants, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [he]
  apply (isClosed_le continuous_const continuous_id).inter
  refine isClosed_iInter fun n => isClosed_iInter fun m => isClosed_iInter fun ρ =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun A =>
      isClosed_iInter fun B => isClosed_iInter fun _ => ?_
  obtain ⟨r, hr⟩ := optimal_error_threshold C hC ρ μ A B
  have hEq : {k | MixedBlock.ThreeBounds ρ C μ A B k (MixedBlock.loss ρ μ A B)} =
      {k | r ≤ k * MixedBlock.loss ρ μ A B} := Set.ext fun k => hr k
  rw [hEq]
  exact isClosed_le continuous_const (continuous_id.mul_const _)

theorem Kopt_mem (C : Finset (X → S)) (hC : C.Nonempty)
    (L : Finset X → (X → S) → Prop) (μ : Finset X → ℝ)
    (hNonempty : (quantumConstants C L μ).Nonempty) : Kopt C L μ ∈ quantumConstants C L μ :=
  (quantumConstants_closed C hC L μ).csInf_mem hNonempty ⟨0, fun _ h => h.1⟩

end Papers.LowTotalDegree.SharpClassicalDependence
