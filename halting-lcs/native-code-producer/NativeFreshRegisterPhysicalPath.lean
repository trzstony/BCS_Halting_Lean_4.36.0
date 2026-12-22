import NativeFreshRegisterFixedReadout
import NativeAdaptivePhysicalPath

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace HaltingLCS.NativeFreshRegister

open Matrix NativeSequentialUnitaryDensity NativeAdaptiveTranscript
open Papers.LowTotalDegree.BCSHalting.VidickDilation
open scoped BigOperators
noncomputable section

variable {d T E : Type*} [Fintype d] [DecidableEq d]
  [Fintype T] [DecidableEq T] [Fintype E] [DecidableEq E]

abbrev readoutDim (V : Verifier) (w : Input) (fixed : T) : ℕ :=
  Fintype.card (NonReadout d T E (V.answerCount w) fixed) * V.answerCount w

def readoutBasis (V : Verifier) (w : Input) (fixed : T) :
    Basis V w (readoutDim (d := d) (E := E) V w fixed) ≃
      GlobalMem (Fin (V.provers w)) d T (Fin (V.answerCount w) × E) where
  toFun i := fun p => (packReadout fixed).symm (i p)
  invFun i := fun p => packReadout fixed (i p)
  left_inv i := by funext p; exact (packReadout fixed).apply_symm_apply (i p)
  right_inv i := by funext p; exact (packReadout fixed).symm_apply_apply (i p)

abbrev TaggedPublic (V : Verifier) (w : Input) (T : Type*) :=
  PublicEvent (Fin (V.provers w)) T ℕ (Fin (V.answerCount w))

def forgetSlots {V : Verifier} {w : Input} (l : List (TaggedPublic V w T)) : List NativeAdaptiveTranscript.Event :=
  l.map fun ((p,_),h,b) => (h,p.val,b.val)

theorem physical_reindex_gate (V : Verifier) (w : Input) (fixed : T)
    (p : Fin (V.provers w)) (h : ℕ) (b : Fin (V.answerCount w))
    (M : Matrix (ReadoutMemory d T E (V.answerCount w)) (ReadoutMemory d T E (V.answerCount w)) ℂ) :
    eventLift V w (readoutDim (d := d) (E := E) V w fixed) (h,p.val,b.val)
      (M.submatrix (packReadout fixed).symm (packReadout fixed).symm) =
    (sparseLift (localSelect p (fun i => decide ((i.2 fixed).1 = b))) M).submatrix
      (readoutBasis V w fixed) (readoutBasis V w fixed) := by
  classical
  ext i j
  simp only [eventLift,p.isLt,dite_true, Matrix.submatrix_apply, localLift_apply,
    decide_eq_true_eq]
  let f : Fin (readoutDim (d := d) (E := E) V w fixed) ≃
      ReadoutMemory d T E (V.answerCount w) := (packReadout fixed).symm
  change (if (i p).val % V.answerCount w = b.val ∧ (∀ q, q ≠ p → i q = j q)
    then M (f (i p)) (f (j p)) else 0) =
    (if ((f (i p)).2 fixed).1 = b ∧ (∀ q, q ≠ p → f (i q) = f (j q))
    then M (f (i p)) (f (j p)) else 0)
  have hp : (i p).val % V.answerCount w = ((f (i p)).2 fixed).1.val := by
    have hh := packReadout_answer fixed (f (i p))
    rw [show packReadout fixed (f (i p)) = i p from f.symm_apply_apply _] at hh
    exact hh
  have hq : (∀ q, q ≠ p → f (i q) = f (j q)) ↔ (∀ q, q ≠ p → i q = j q) := by
    exact ⟨fun h q hq => f.injective (h q hq),fun h q hq => congrArg f (h q hq)⟩
  simp only [hp,hq,Fin.val_inj]

/-- The current slot and the previous coordinate frame are recoverable from
the public history tag. This predicate is insensitive to private Kraus labels. -/
def CoherentFrames (V : Verifier) (w : Input) (fixed : T)
    (slot : ℕ → T)
    (frame : ℕ → ReadoutMemory d T E (V.answerCount w) ≃ ReadoutMemory d T E (V.answerCount w))
    (U : ℕ → Matrix (d × (Fin (V.answerCount w) × E)) (d × (Fin (V.answerCount w) × E)) ℂ) :
    List (TaggedPublic V w T) → Prop
  | [] => True
  | ((p,t),h,_)::l => t = slot h ∧
    pathFrame (fun _ => Equiv.refl _) (physicalGates fixed U l) p = frame h ∧
    CoherentFrames V w fixed slot frame U l

def packedGates (V : Verifier) (w : Input) (fixed : T) (slot : ℕ → T)
    (frame : ℕ → ReadoutMemory d T E (V.answerCount w) ≃ ReadoutMemory d T E (V.answerCount w))
    (U : ℕ → Matrix (d × (Fin (V.answerCount w) × E)) (d × (Fin (V.answerCount w) × E)) ℂ) :
    Gates (readoutDim (d := d) (E := E) V w fixed) := fun h =>
  ((lift (slot h) (U h)).submatrix (readoutSwap fixed (slot h)) (frame h)).submatrix
    (packReadout fixed).symm (packReadout fixed).symm

theorem packedGates_unitary (V : Verifier) (w : Input) (fixed : T) (slot : ℕ → T)
    (frame : ℕ → ReadoutMemory d T E (V.answerCount w) ≃ ReadoutMemory d T E (V.answerCount w))
    (U : ℕ → Matrix (d × (Fin (V.answerCount w) × E)) (d × (Fin (V.answerCount w) × E)) ℂ)
    (hU : ∀ t h (g : ReadoutMemory d T E (V.answerCount w) ≃ ReadoutMemory d T E (V.answerCount w)),
      (lift t (U h)).submatrix (readoutSwap fixed t) g ∈
        Matrix.unitaryGroup (ReadoutMemory d T E (V.answerCount w)) ℂ) (h : ℕ) :
    packedGates V w fixed slot frame U h ∈
      Matrix.unitaryGroup (Fin (readoutDim (d := d) (E := E) V w fixed)) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change (packedGates V w fixed slot frame U h)ᴴ * packedGates V w fixed slot frame U h = 1
  let M := (lift (slot h) (U h)).submatrix (readoutSwap fixed (slot h)) (frame h)
  let f : Fin (readoutDim (d := d) (E := E) V w fixed) ≃ _ := (packReadout fixed).symm
  change (M.submatrix f f)ᴴ * M.submatrix f f = 1
  have hM : Mᴴ * M = 1 := Matrix.mem_unitaryGroup_iff'.mp (hU (slot h) h (frame h))
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hM]
  exact Matrix.submatrix_one_equiv f

theorem packedGates_path (V : Verifier) (w : Input) (fixed : T) (slot : ℕ → T)
    (frame : ℕ → ReadoutMemory d T E (V.answerCount w) ≃ ReadoutMemory d T E (V.answerCount w))
    (U : ℕ → Matrix (d × (Fin (V.answerCount w) × E)) (d × (Fin (V.answerCount w) × E)) ℂ)
    (l : List (TaggedPublic V w T)) (hc : CoherentFrames V w fixed slot frame U l) :
    physicalPath V w _ (packedGates V w fixed slot frame U) (forgetSlots l) =
      (fixedReadoutPath fixed U l).submatrix
        (readoutBasis V w fixed) (readoutBasis V w fixed) := by
  induction l with
  | nil => simp [physicalPath,forgetSlots,pathOp,fixedReadoutPath,Matrix.submatrix_one_equiv]
  | cons ev l ih =>
    rcases ev with ⟨⟨p,t⟩,h,b⟩
    obtain ⟨rfl,hh,hl⟩ := hc
    change eventLift V w _ (h,p.val,b.val) (packedGates V w fixed slot frame U h) *
      physicalPath V w _ (packedGates V w fixed slot frame U) (forgetSlots l) = _
    rw [ih hl, packedGates, physical_reindex_gate, Matrix.submatrix_mul_equiv]
    simp only [fixedReadoutPath,hh]

theorem packedGates_energy (V : Verifier) (w : Input) (fixed : T) (slot : ℕ → T)
    (frame : ℕ → ReadoutMemory d T E (V.answerCount w) ≃ ReadoutMemory d T E (V.answerCount w))
    (U : ℕ → Matrix (d × (Fin (V.answerCount w) × E)) (d × (Fin (V.answerCount w) × E)) ℂ)
    (l : List (TaggedPublic V w T)) (hc : CoherentFrames V w fixed slot frame U l)
    (z : GlobalMem (Fin (V.provers w)) d T (Fin (V.answerCount w) × E) → ℂ) :
    energy (physicalPath V w _ (packedGates V w fixed slot frame U) (forgetSlots l) *ᵥ
      (z ∘ readoutBasis V w fixed)) = energy (fixedReadoutPath fixed U l *ᵥ z) := by
  rw [packedGates_path _ _ _ _ _ _ _ hc, Matrix.submatrix_mulVec_equiv]
  have hh : (z ∘ readoutBasis V w fixed) ∘ (readoutBasis V w fixed).symm = z := by
    funext i
    simp [Function.comp_apply]
  rw [hh]
  exact (readoutBasis V w fixed).sum_comp (fun i => Complex.normSq ((fixedReadoutPath fixed U l *ᵥ z) i))

theorem simulate_packed_paths (V : Verifier) (w : Input) (fixed : T)
    (slot : ℕ → T)
    (frame : ℕ → ReadoutMemory d T E (V.answerCount w) ≃ ReadoutMemory d T E (V.answerCount w))
    (a₀ : Fin (V.answerCount w) × E)
    (K : ℕ → Fin (V.answerCount w) × E → Matrix d d ℂ)
    (hK : ∀ h, ∑ a, (K h a)ᴴ * K h a = 1)
    (v : GlobalData (Fin (V.provers w)) d → ℂ) :
    ∃ U : Gates (readoutDim (d := d) (E := E) V w fixed),
      (∀ h, U h ∈ Matrix.unitaryGroup (Fin (readoutDim (d := d) (E := E) V w fixed)) ℂ) ∧
      ∃ z : Basis V w (readoutDim (d := d) (E := E) V w fixed) → ℂ,
        energy z = energy v ∧
        ∀ (l : List (TaggedPublic V w T)) (_ : (l.map Prod.fst).Nodup),
          (∀ W, CoherentFrames V w fixed slot frame W l) →
          energy (physicalPath V w _ U (forgetSlots l) *ᵥ z) =
            ∑ m ∈ refinements Prod.fst l, energy (localOldPath K m *ᵥ v) := by
  obtain ⟨U,hU,hProb⟩ := fixedReadout_probability (T := T) (P := Fin (V.provers w)) fixed a₀ K hK
  let q := globalEmbed (fun _ : Fin (V.provers w) => fun _ : T => a₀) *ᵥ v
  refine ⟨packedGates V w fixed slot frame U, packedGates_unitary V w fixed slot frame U hU,
    q ∘ readoutBasis V w fixed, ?_, fun l hf hc => ?_⟩
  · unfold energy
    simp only [Function.comp_apply]
    rw [(readoutBasis V w fixed).sum_comp (fun i => Complex.normSq (q i))]
    exact globalEmbed_energy _ v
  · exact (packedGates_energy V w fixed slot frame U l (hc U) q).trans (hProb l hf v)

end
end HaltingLCS.NativeFreshRegister
#print axioms HaltingLCS.NativeFreshRegister.packedGates_path

#print axioms HaltingLCS.NativeFreshRegister.simulate_packed_paths
