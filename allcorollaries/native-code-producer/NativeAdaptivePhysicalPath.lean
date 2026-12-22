import NativeAdaptivePhysicalReindex
import NativeAdaptiveDataGeometry

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace HaltingLCS.NativeAdaptiveTranscript
open Matrix NativeSequentialUnitaryDensity
open scoped BigOperators

abbrev Basis (V : Verifier) (w : Input) (d : ℕ) := Fin (V.provers w) → Fin d
abbrev Dim (V : Verifier) (w : Input) (d : ℕ) := d ^ V.provers w

/-- The physical local unitary chosen for each local history tag. -/
abbrev Gates (d : ℕ) := ℕ → Matrix (Fin d) (Fin d) ℂ

noncomputable def physicalPath (V : Verifier) (w : Input) (d : ℕ) (U : Gates d)
    (l : List Event) : Matrix (Basis V w d) (Basis V w d) ℂ :=
  pathOp (fun e => e.1) (eventLift V w d) U l

noncomputable def numericPath (V : Verifier) (w : Input) (d : ℕ) (U : Gates d)
    (l : RawPath) : Matrix (Fin (Dim V w d)) (Fin (Dim V w d)) ℂ :=
  pathOp (fun s => s.1) (fun s => sparseLift (typedSelect _ d s)) U l

theorem physicalPath_reindex (V : Verifier) (w : Input) (d : ℕ) (U : Gates d)
    (l : List Event) (h : ∀ e ∈ l, e.2.1 < V.provers w) :
    numericPath V w d U (V.pathCode (w,d) l) =
      (physicalPath V w d U l).submatrix finFunctionFinEquiv.symm finFunctionFinEquiv.symm := by
  induction l with
  | nil =>
    ext i j
    simp only [numericPath,physicalPath,Verifier.pathCode,List.map_nil,pathOp,Matrix.one_apply]
    simp [Matrix.one_apply,Matrix.submatrix_apply]
  | cons e l ih =>
    simp only [numericPath,physicalPath,Verifier.pathCode,List.map_cons,pathOp]
    rw [reindex_mul finFunctionFinEquiv]
    congr 1
    · ext i j
      exact eventLift_reindex V w d e (h e (List.mem_cons_self ..)) (U e.1) i j
    · exact ih (fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem physicalBranch_energy (V : Verifier) (w : Input) (d : ℕ) (U : Gates d)
    (v : Basis V w d → ℂ) (l : List Event)
    (h : ∀ e ∈ l, e.2.1 < V.provers w) :
    energy (numericPath V w d U (V.pathCode (w,d) l) *ᵥ
        (fun i => v (finFunctionFinEquiv.symm i))) =
      energy (physicalPath V w d U l *ᵥ v) := by
  rw [physicalPath_reindex V w d U l h]
  change energy ((physicalPath V w d U l).submatrix finFunctionFinEquiv.symm
    finFunctionFinEquiv.symm *ᵥ (v ∘ finFunctionFinEquiv.symm)) = _
  rw [Matrix.submatrix_mulVec_equiv]
  have he : (v ∘ finFunctionFinEquiv.symm) ∘ finFunctionFinEquiv = v := by
    funext i; simp [Function.comp_apply]
  rw [Equiv.symm_symm,he]
  exact reindex_energy _ _

/-- Uniform private seed and complete accepted transcript list, on the actual tensor
basis. Each term is the squared norm of the branch vector after all public
message projections. -/
noncomputable def physicalScore (V : Verifier) (w : Input) (d : ℕ)
    (U : Gates d) (v : Basis V w d → ℂ) : ℝ :=
  pathScore (fun e => e.1) (eventLift V w d)
    ((V.acceptedPaths w).map fun l => (((V.seedCount w : ℚ)⁻¹),l)) (U,v)

noncomputable def numericScore (V : Verifier) (w : Input) (d : ℕ)
    (U : Gates d) (v : Fin (Dim V w d) → ℂ) : ℝ :=
  pathScore (fun s => s.1) (fun s => sparseLift (typedSelect _ d s))
    ((V.rawPaths (w,d)).map fun l => (((V.seedCount w : ℚ)⁻¹),l)) (U,v)

theorem physicalScore_reindex (V : Verifier) (hw : V.WellFormed) (w : Input)
    (d : ℕ) (U : Gates d) (v : Basis V w d → ℂ) :
    numericScore V w d U (fun i => v (finFunctionFinEquiv.symm i)) =
      physicalScore V w d U v := by
  unfold numericScore physicalScore pathScore
  rw [reindex_energy]
  congr 1
  unfold Verifier.rawPaths
  simp only [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro l hl
  change (↑((V.seedCount w : ℚ)⁻¹) : ℝ) *
      energy (numericPath V w d U (V.pathCode (w,d) l) *ᵥ
        (fun i => v (finFunctionFinEquiv.symm i))) =
      (↑((V.seedCount w : ℚ)⁻¹) : ℝ) * energy (physicalPath V w d U l *ᵥ v)
  rw [physicalBranch_energy V w d U v l (fun e he => V.accepted_event_party hw w hl he)]

end HaltingLCS.NativeAdaptiveTranscript
#print axioms HaltingLCS.NativeAdaptiveTranscript.physicalScore_reindex
