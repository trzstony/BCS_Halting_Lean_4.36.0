import NativeFreshRegisterPublicProbability
import NativeSequentialReadoutFrame
import NativeAdaptiveReadoutPacking

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace HaltingLCS.NativeFreshRegister

open Matrix NativeSequentialUnitaryDensity
open Papers.LowTotalDegree.BCSHalting.VidickDilation
open scoped BigOperators
noncomputable section

variable {d T E P H : Type*} [Fintype d] [DecidableEq d]
  [Fintype T] [DecidableEq T] [Fintype E] [DecidableEq E]
  [Fintype P] [DecidableEq P] [DecidableEq H] {a : ℕ}

def physicalGates (fixed : T) (U : H → Matrix (d × (Fin a × E)) (d × (Fin a × E)) ℂ)
    (l : List (PublicEvent P T H (Fin a))) : List (FramedGate P (ReadoutMemory d T E a)) :=
  l.map fun ((p,t),h,b) =>
    (p,readoutSwap fixed t,fun i => decide ((i.2 t).1 = b),lift t (U h))

theorem physicalGates_path (fixed : T) (U : H → Matrix (d × (Fin a × E)) (d × (Fin a × E)) ℂ)
    (l : List (PublicEvent P T H (Fin a))) :
    originalFramePath (physicalGates fixed U l) = publicPath Prod.fst U l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rcases e with ⟨⟨p,t⟩,h,b⟩
    simp only [physicalGates, List.map_cons, originalFramePath, publicPath, publicBranch]
    exact congrArg (fun x => sparseLift (localSelect p (fun i => decide ((i.2 t).1 = b))) (lift t (U h)) * x) ih

theorem fixed_output (fixed t : T) (b : Fin a) (i : ReadoutMemory d T E a) :
    decide (((readoutSwap fixed t i).2 t).1 = b) = decide ((i.2 fixed).1 = b) := by
  simp [readoutSwap]

/-- In each prover's own history frame the visible answer is read at the
same register, independent of this prover's current step number. -/
def fixedReadoutPath (fixed : T) (U : H → Matrix (d × (Fin a × E)) (d × (Fin a × E)) ℂ) :
    List (PublicEvent P T H (Fin a)) →
      Matrix (GlobalMem P d T (Fin a × E)) (GlobalMem P d T (Fin a × E)) ℂ
  | [] => 1
  | ((p,t),h,b)::l =>
    sparseLift (localSelect p (fun i => decide ((i.2 fixed).1 = b)))
      ((lift t (U h)).submatrix (readoutSwap fixed t)
        (pathFrame (fun _ => Equiv.refl _) (physicalGates fixed U l) p)) *
      fixedReadoutPath fixed U l

theorem fixedReadoutPath_eq (fixed : T)
    (U : H → Matrix (d × (Fin a × E)) (d × (Fin a × E)) ℂ)
    (l : List (PublicEvent P T H (Fin a))) :
    fixedReadoutPath fixed U l =
      movedFramePath (fun _ => Equiv.refl _) (physicalGates fixed U l) := by
  induction l with
  | nil => rfl
  | cons ev l ih =>
    rcases ev with ⟨⟨p,t⟩,h,b⟩
    simp only [fixedReadoutPath,ih,physicalGates,List.map_cons,movedFramePath]
    have hh : ((fun i : ReadoutMemory d T E a => decide ((i.2 t).1 = b)) ∘
        readoutSwap fixed t) = (fun i => decide ((i.2 fixed).1 = b)) := by
      funext i
      exact fixed_output fixed t b i
    rw [hh]

theorem fixedReadout_probability (fixed : T) (a₀ : Fin a × E)
    (K : H → Fin a × E → Matrix d d ℂ)
    (hK : ∀ h, ∑ x, (K h x)ᴴ * K h x = 1) :
    ∃ U : H → Matrix (d × (Fin a × E)) (d × (Fin a × E)) ℂ,
      (∀ (t : T) (h : H) (g : ReadoutMemory d T E a ≃ ReadoutMemory d T E a),
        (lift t (U h)).submatrix (readoutSwap fixed t) g ∈
          Matrix.unitaryGroup (ReadoutMemory d T E a) ℂ) ∧
      ∀ (l : List (PublicEvent P T H (Fin a))) (_ : (l.map Prod.fst).Nodup)
        (v : GlobalData P d → ℂ),
        energy (fixedReadoutPath fixed U l *ᵥ
          (globalEmbed (fun _ : P => fun _ : T => a₀) *ᵥ v)) =
          ∑ m ∈ refinements Prod.fst l, energy (localOldPath K m *ᵥ v) := by
  obtain ⟨U,hU,hP⟩ := publicPath_dilation (P := P) (T := T) Prod.fst a₀ K hK
  refine ⟨U,fun t h g => unitary_submatrix_two _ (hU t h) _ _, fun l hf v => ?_⟩
  rw [fixedReadoutPath_eq]
  let z := globalEmbed (fun _ : P => fun _ : T => a₀) *ᵥ v
  have hz : z ∘ tensorFrame (fun _ : P => Equiv.refl _) = z := rfl
  have hh := movedFramePath_normSq (fun _ : P => Equiv.refl _) (physicalGates fixed U l) z
  rw [hz, physicalGates_path] at hh
  exact hh.trans (hP l hf v)

end
end HaltingLCS.NativeFreshRegister

#print axioms HaltingLCS.NativeFreshRegister.fixedReadout_probability
