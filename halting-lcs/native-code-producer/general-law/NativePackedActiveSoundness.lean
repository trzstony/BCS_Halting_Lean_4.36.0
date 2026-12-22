import NativePackedSoundness
import Papers.LowTotalDegree.BCSHalting.LiveVerifierQuestionValue
import Papers.LowTotalDegree.BCSHalting.OutcomeLegalize

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 3500
open scoped BigOperators

/-! Dense name compaction may remove dormant variables. On the support
of the question law use the existing LiveRelabel transport, then extend
Alice's compact answer by false bits (the established POVM pushforward). -/
namespace HaltingLCS.NativePackedActive

open Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition BaseGame
open ExplicitCompiler ConcreteBaseLayout

noncomputable section

section Value
variable {X Y V W : Type} [Fintype X] [Fintype Y] [Fintype V] [Fintype W]
variable [DecidableEq V] [DecidableEq W] [Nonempty X] [Nonempty Y]
variable (L : Layout X V) (R : Layout Y W) (row : X ≃ Y) (name : V ↪ W)
variable (hs : ∀ i, (L.support i).map name = R.support (row i))
variable (hb : ∀ i, L.rhs i = R.rhs (row i))

include hs in
private theorem mapped_mem (i : X) (v : V) :
    name v ∈ R.support (row i) ↔ v ∈ L.support i := by
  rw [← hs i]
  constructor
  · intro h
    obtain ⟨w,hw,he⟩ := Finset.mem_map.mp h
    exact name.injective he ▸ hw
  · exact fun h => Finset.mem_map.mpr ⟨v,h,rfl⟩

variable [Nonempty V]

private def zeroExtend (a : V → Bool) (w : W) : Bool := by
  classical
  exact if w ∈ Set.range name then a (Function.invFun name w) else false

private theorem zeroExtend_apply_image (a : V → Bool) (v : V) :
    zeroExtend name a (name v) = a v := by
  rw [zeroExtend, ite_eq_left (Set.mem_range_self v), Function.leftInverse_invFun name.injective v]

include hs hb in
private theorem zeroExtend_legal (i : X) (a : V → Bool) :
    legal R (row i) (zeroExtend name a) ↔ legal L i a := by
  have hp : (∏ v ∈ R.support (row i), intSign (zeroExtend name a v)) =
      ∏ v ∈ L.support i, intSign (a v) := by
    rw [← hs i, Finset.prod_map]
    simp only [zeroExtend_apply_image]
  rw [legal, legal, hp, ← hb i]
  refine and_congr_left fun _ => ?_
  constructor
  · intro h v hv
    rw [← zeroExtend_apply_image name a v]
    exact h (name v) fun hv' => hv ((mapped_mem L R row name hs i v).mp hv')
  · intro h w hw
    by_cases he : w ∈ Set.range name
    · obtain ⟨v,rfl⟩ := he
      rw [zeroExtend_apply_image]
      exact h v fun hv => hw ((mapped_mem L R row name hs i v).mpr hv)
    · simp [zeroExtend, he]

include hs in
private theorem compact_weight (i : X) (v : V) :
    (game R).questionWeight (row i) (name v) = (game L).questionWeight i v := by
  change (mass R (row i) (name v) : ℝ) = (mass L i v : ℝ)
  have hc : (R.support (row i)).card = (L.support i).card := by
    rw [← hs i, Finset.card_map]
  simp only [mass_real, mapped_mem L R row name hs i v, hc, ← Fintype.card_congr row]

private def expandedQuestionGame : Game Y W (V → Bool) Bool where
  questionWeight := (game R).questionWeight
  weight_nonneg := (game R).weight_nonneg
  weight_normalized := (game R).weight_normalized
  predicate y w a b := accept R y w (zeroExtend name a) b

include hs hb in
private def activeQuestions :
    LiveVerifierQuestionValue.LiveRelabel (game L) (expandedQuestionGame R name) where
  forwardX := row
  forwardY := name
  backX := row.symm
  backY := Function.invFun name
  left_inv i v _ := ⟨row.symm_apply_apply i,Function.leftInverse_invFun name.injective v⟩
  right_inv y w h := by
    have hw : w ∈ R.support y := incidence_of_weight_pos R h
    have he : R.support y = (L.support (row.symm y)).map name := by
      rw [hs, row.apply_symm_apply]
    rw [he] at hw
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hw
    exact ⟨row.apply_symm_apply y,congrArg name (Function.leftInverse_invFun name.injective v)⟩
  forward_weight i v _ := compact_weight L R row name hs i v
  back_weight y w h := by
    have hw : w ∈ R.support y := incidence_of_weight_pos R h
    have he : R.support y = (L.support (row.symm y)).map name := by
      rw [hs, row.apply_symm_apply]
    rw [he] at hw
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hw
    have hh := (compact_weight L R row name hs (row.symm y) v).symm
    rw [row.apply_symm_apply] at hh
    change (game L).questionWeight (row.symm y) (Function.invFun name (name v)) =
      (game R).questionWeight y (name v)
    rwa [Function.leftInverse_invFun name.injective v]
  pred i v _ a b := by
    change accept R (row i) (name v) (zeroExtend name a) b = accept L i v a b
    unfold accept
    simp only [mapped_mem L R row name hs i v, zeroExtend_legal L R row name hs hb i a,
      zeroExtend_apply_image]

omit [Nonempty V] in
include hs hb in
/-- Removing dormant variable names and using the active-name
embedding cannot raise the unrestricted entangled value. -/
theorem layout_value_le_live :
    entangledValue (game L) ≤ entangledValue (game R) := by
  let x : X := Classical.choice inferInstance
  let : Nonempty V := by
    obtain ⟨v,_⟩ := L.nonempty x
    exact ⟨v⟩
  have h := LiveVerifierQuestionValue.value_eq (activeQuestions L R row name hs hb)
  rw [h]
  exact OutcomeLegalize.value_le (G := expandedQuestionGame R name) (H := game R)
    (fun _ => zeroExtend name) (fun _ b => b) rfl (fun _ _ _ _ _ hp => hp)

end Value

section Fidelity
variable {Y W : Type} [Fintype Y] [Fintype W] [DecidableEq W] [Nonempty Y]
variable (source : Layout Y W)
variable (rows : Array BaseRow) (B : ℕ) [Nonempty (Fin rows.size)]

/-- Typed support and RHS correspondence for the actual compact array.
Only active names need be embedded back into the source layout. -/
structure ActiveFidelity where
  fit : Fits rows B
  sorted : Sorted rows
  rowEquiv : Fin rows.size ≃ Y
  nameEmbedding : Fin B ↪ W
  support_eq (i : Fin rows.size) :
    ((layout rows B fit sorted).support i).map nameEmbedding = source.support (rowEquiv i)
  rhs_eq (i : Fin rows.size) : (layout rows B fit sorted).rhs i = source.rhs (rowEquiv i)

theorem ActiveFidelity.value_le (F : ActiveFidelity source rows B) :
    entangledValue (game (layout rows B F.fit F.sorted)) ≤ entangledValue (game source) :=
  layout_value_le_live _ _ F.rowEquiv F.nameEmbedding F.support_eq F.rhs_eq

end Fidelity
end
end HaltingLCS.NativePackedActive

namespace HaltingLCS.NativeBasisParametricJoint

open Filter Turing Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition
open HaltingLCS.NormalizedTiling HaltingLCS.LocalWeighted HaltingLCS.NativePackedActive
open HaltingLCS.OrderedEmitValue ExplicitCompiler

noncomputable section

variable {r : ℕ} {hr : 4 < r}
variable {T : Wang.TileSet} {marks : Finset (Fin T.length)}

local instance (A : NativeLiteralLaw T r hr marks) : DecidableEq (JointName A.registry) :=
  Classical.decEq _
local instance (A : NativeLiteralLaw T r hr marks) : DecidableEq (NativeRelators A) :=
  Classical.decEq _
local instance (A : NativeLiteralLaw T r hr marks) : Fintype (NativeRelators A) :=
  Fintype.ofFinite _
local instance (A : NativeLiteralLaw T r hr marks) (P : NativeOccurrencePacket A) :
    Nonempty (uniformRow (nativePresentationWord A P) (nativeMarker A) (nativePresentationWeight A P)) :=
  uniformRowNonempty _ _ _ (nativePresentationWeight_pos A P)

theorem uniform_native_active_packed_soundness_9135 (hRank : 10^(12 : ℕ) ≤ r)
    (hPeriodic : RoundedPeriodicTransfer r hr) :
    ∃ k : ℕ, 0 < k ∧
      ∀ {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
        [DecidableEq Γ] [DecidableEq Λ] [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
        (M : TM0.Machine Γ Λ) (input : List Γ), ¬ (TM0.eval M input).Dom →
        ∀ (law : NativeLiteralLaw (compiledTiles M input) r hr (compiledMarks M input))
          (packet : NativeOccurrencePacket law) (rows : Array BaseRow) (B : ℕ) [Nonempty (Fin rows.size)]
          (F : ActiveFidelity (nativeBaseLayout law packet) rows B),
          entangledValue (emittedGame rows B F.fit F.sorted k) ≤ (9135 / 10000 : ℝ) := by
  obtain ⟨gap,hgap,hBase⟩ := uniform_native_nonhalting_base_gap hRank hPeriodic
  obtain ⟨k,hk,hAmp⟩ := uniform_literal_comparison_9135_of_base_gap gap hgap
  refine ⟨k,hk,?_⟩
  intro Γ Λ _ _ _ _ _ _ _ _ M input hn law packet rows B _ F
  apply hAmp rows B F.fit F.sorted
  have h₀ := (hBase M input hn law packet).trans (sub_le_sub_left F.value_le 1)
  exact h₀

end
end HaltingLCS.NativeBasisParametricJoint

#print axioms HaltingLCS.NativePackedActive.layout_value_le_live
#print axioms HaltingLCS.NativeBasisParametricJoint.uniform_native_active_packed_soundness_9135
