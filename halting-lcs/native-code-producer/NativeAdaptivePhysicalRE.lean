import NativeAdaptiveRE
import NativeAdaptivePhysicalPath

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace HaltingLCS.NativeAdaptiveTranscript
open Matrix NativeSequentialUnitaryDensity

abbrev Tags (V : Verifier) (w : Input) (d : ℕ) := countTags (V.rawPaths (w,d))

theorem tags_pos (V : Verifier) (w : Input) (d : ℕ) : 0 < Tags V w d := by
  change 0 < countTags (V.rawPaths (w,d))
  simp [countTags]

noncomputable def extendGates (V : Verifier) (w : Input) (d : ℕ)
    (U : Fin (Tags V w d) → Matrix (Fin d) (Fin d) ℂ) : Gates d :=
  fun t => U ⟨t % Tags V w d,Nat.mod_lt _ (tags_pos V w d)⟩

theorem rawPath_eq_numericPath (V : Verifier) (w : Input) (d : ℕ) (hd : 0 < d)
    (U : Fin (Tags V w d) → Matrix (Fin d) (Fin d) ℂ) (l : RawPath) :
    pathOp (NativeSequentialRawPath.typedHistory (V.programData (w,d)) (program_valid V w hd).1)
      (NativeSequentialRawPath.lifts (V.programData (w,d))) U l =
        numericPath V w d (extendGates V w d U) l := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    exact congrArg (fun X : Matrix (Fin (NativeSequentialRawPath.globalDim (V.programData (w,d))))
      (Fin (NativeSequentialRawPath.globalDim (V.programData (w,d)))) ℂ =>
      NativeSequentialRawPath.lifts (V.programData (w,d)) s
        (U (NativeSequentialRawPath.typedHistory (V.programData (w,d)) (program_valid V w hd).1 s)) * X) ih

theorem rawScore_eq_numericScore (V : Verifier) (w : Input) (d : ℕ) (hd : 0 < d)
    (U : Fin (Tags V w d) → Matrix (Fin d) (Fin d) ℂ)
    (v : Fin (Dim V w d) → ℂ) :
    pathScore (NativeSequentialRawPath.typedHistory (V.programData (w,d)) (program_valid V w hd).1)
      (NativeSequentialRawPath.lifts (V.programData (w,d)))
      (NativeSequentialRawPath.acceptedBranches (V.programData (w,d))) (U,v) =
        numericScore V w d (extendGates V w d U) v := by
  unfold pathScore numericScore
  congr 1
  change (List.map _ ((V.rawPaths (w,d)).map _)).sum = _
  simp only [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro l _
  exact congrArg (fun X : Matrix (Fin (Dim V w d)) (Fin (Dim V w d)) ℂ =>
    (↑((V.seedCount w : ℚ)⁻¹) : ℝ) * energy (X *ᵥ v))
    (rawPath_eq_numericPath V w d hd U l)

theorem numericPath_congr (V : Verifier) (w : Input) (d : ℕ)
    (U W : Gates d) (l : RawPath) (h : ∀ s ∈ l, U s.1 = W s.1) :
    numericPath V w d U l = numericPath V w d W l := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    change sparseLift (typedSelect _ d s) (U s.1) * numericPath V w d U l =
      sparseLift (typedSelect _ d s) (W s.1) * numericPath V w d W l
    rw [h s (List.mem_cons_self ..),ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem numericScore_restrict (V : Verifier) (w : Input) (d : ℕ)
    (U : Gates d) (v : Fin (Dim V w d) → ℂ) :
    numericScore V w d (extendGates V w d (fun t => U t.val)) v =
      numericScore V w d U v := by
  unfold numericScore pathScore
  congr 1
  simp only [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro l hl
  have he := numericPath_congr V w d (extendGates V w d (fun t => U t.val)) U l
    (fun s hs => by
      change U (s.1 % Tags V w d) = U s.1
      rw [Nat.mod_eq_of_lt (tag_lt_count hl hs)])
  change _ * energy (numericPath V w d _ l *ᵥ v) = _ * energy (numericPath V w d _ l *ᵥ v)
  rw [he]

/-- Operational adaptive tensor-product model: finite local dimension,
history-selected local unitary and the actual visible computational-basis
message projection, with the original uniform private seed. -/
def physicalWinAbove (V : Verifier) (t : ℝ) (w : Input) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∃ U : Gates d, (∀ j, U j ∈ Matrix.unitaryGroup _ ℂ) ∧
    ∃ v : Basis V w d → ℂ, v ≠ 0 ∧ t < physicalScore V w d U v

theorem physicalWinAbove_iff (V : Verifier) (hw : V.WellFormed) (p q : ℕ) (w : Input) :
    physicalWinAbove V ((p : ℝ)/q) w ↔ verifierWinAbove V p q w := by
  constructor
  · rintro ⟨d,hd,U,hU,v,hv,ht⟩
    let W : Fin (Tags V w d) → Matrix (Fin d) (Fin d) ℂ := fun s => U s.val
    let ψ : Fin (Dim V w d) → ℂ := fun i => v (finFunctionFinEquiv.symm i)
    have hψ : ψ ≠ 0 := by
      intro h
      apply hv
      funext i
      have he := congrFun h (finFunctionFinEquiv i)
      simpa [ψ] using he
    refine ⟨d,hd,W,fun i => hU i.val,ψ,hψ,?_⟩
    rw [rawScore_eq_numericScore V w d hd W ψ,numericScore_restrict V w d U ψ,
      physicalScore_reindex V hw w d U v]
    exact ht
  · rintro ⟨d,hd,U,hU,v,hv,ht⟩
    let W := extendGates V w d U
    let ψ : Basis V w d → ℂ := fun i => v (finFunctionFinEquiv i)
    have hψ : ψ ≠ 0 := by
      intro h
      apply hv
      funext i
      let j : Fin (Dim V w d) := i
      have he := congrFun h (finFunctionFinEquiv.symm j)
      change v (finFunctionFinEquiv (finFunctionFinEquiv.symm j)) = 0 at he
      rw [Equiv.apply_symm_apply] at he
      exact he
    refine ⟨d,hd,W,fun i => hU _,ψ,hψ,?_⟩
    rw [rawScore_eq_numericScore V w d hd U v] at ht
    have he := physicalScore_reindex V hw w d W ψ
    have heq : (fun i => ψ (finFunctionFinEquiv.symm i)) = v := by
      funext i; simp [ψ]
    rw [heq] at he
    rwa [← he]

theorem physicalWinAbove_re (V : Verifier) (hw : V.WellFormed) (p q : ℕ) (hq : 0 < q) :
    REPred (physicalWinAbove V ((p : ℝ)/q)) := by
  exact (verifierWinAbove_re V p q hq).of_eq (fun w => (physicalWinAbove_iff V hw p q w).symm)

end HaltingLCS.NativeAdaptiveTranscript
#print axioms HaltingLCS.NativeAdaptiveTranscript.physicalWinAbove_iff
#print axioms HaltingLCS.NativeAdaptiveTranscript.physicalWinAbove_re
