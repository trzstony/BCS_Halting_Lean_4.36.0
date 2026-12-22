import NativeFreshRegisterMixedScore
import NativeSequentialCommonDimension

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace HaltingLCS.NativeFreshRegister

open Matrix NativeSequentialUnitaryDensity NativeAdaptiveTranscript
open NativeSequentialLocalPadding
open Papers.LowTotalDegree.BCSHalting.VidickDilation
open scoped BigOperators ComplexOrder
noncomputable section

variable {V : Verifier} {w : Input}

def decodeOwner (V : Verifier) (w : Input) (h : ℕ) : Option (Fin (V.provers w)) :=
  (Encodable.decode (α := ℕ × History × ℕ) h).bind fun j =>
    if hj : j.1 < V.provers w then some ⟨j.1,hj⟩ else none

theorem decoded_accepted_owner (V : Verifier) (w : Input) (hw : V.WellFormed)
    {l : List NativeAdaptiveTranscript.Event} (hl : l ∈ V.acceptedPaths w)
    {e : NativeAdaptiveTranscript.Event} (he : e ∈ l) :
    decodeOwner V w e.1 = some ⟨e.2.1,V.accepted_event_party hw w hl he⟩ := by
  obtain ⟨s,hs,a,ha,hbits,hacc,rfl⟩ := V.acceptedPaths_origin w hl
  unfold Verifier.path at he
  rw [List.mem_reverse] at he
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
  have hp := V.accepted_event_party hw w hl (e := V.event (w,s,a) i)
    (by exact List.mem_reverse.mpr (List.mem_map.mpr ⟨i,hi,rfl⟩))
  rw [decodeOwner,V.event_decode]
  change (if h : (V.event (w,s,a) i).2.1 < V.provers w then
    some (⟨(V.event (w,s,a) i).2.1,h⟩ : Fin (V.provers w)) else none) = _
  simp only [hp,dite_true]

variable {E n : Type*} [Fintype E] [DecidableEq E] [Fintype n] [DecidableEq n]
abbrev PrivateOutput (V : Verifier) (w : Input) (E : Type*) := Fin (V.answerCount w) × E

def canonicalGate (V : Verifier) (w : Input) (a₀ : PrivateOutput V w E)
    (Q : Fin (V.provers w) → ℕ → PrivateOutput V w E → Matrix n n ℂ)
    (h : ℕ) (a : PrivateOutput V w E) : Matrix n n ℂ :=
  match decodeOwner V w h with
  | some p => Q p h a
  | none => if a = a₀ then 1 else 0

theorem canonicalGate_normalized (V : Verifier) (w : Input) (a₀ : PrivateOutput V w E)
    (Q : Fin (V.provers w) → ℕ → PrivateOutput V w E → Matrix n n ℂ)
    (hQ : ∀ p h, ∑ a, (Q p h a)ᴴ * Q p h a = 1) (h : ℕ) :
    ∑ a, (canonicalGate V w a₀ Q h a)ᴴ * canonicalGate V w a₀ Q h a = 1 := by
  cases hh : decodeOwner V w h with
  | some p => simpa only [canonicalGate,hh] using hQ p h
  | none =>
    simp only [canonicalGate,hh]
    have hterm (a : PrivateOutput V w E) :
        (if a = a₀ then (1 : Matrix n n ℂ) else 0)ᴴ * (if a = a₀ then 1 else 0) =
          (if a = a₀ then 1 else 0) := by
      by_cases h : a = a₀ <;> simp [h]
    simp_rw [hterm]
    simp

def discardRegister (l : List (LocalEvent (Fin (V.provers w)) (Clock V w) ℕ (PrivateOutput V w E))) :
    List (Fin (V.provers w) × ℕ × PrivateOutput V w E) :=
  l.map fun ((p,_),h,a) => (p,h,a)

theorem localOldPath_eq_dep (V : Verifier) (w : Input) (a₀ : PrivateOutput V w E)
    (Q : Fin (V.provers w) → ℕ → PrivateOutput V w E → Matrix n n ℂ)
    (l : List (LocalEvent (Fin (V.provers w)) (Clock V w) ℕ (PrivateOutput V w E)))
    (hl : ∀ e ∈ l, decodeOwner V w e.2.1 = some e.1.1) :
    localOldPath (canonicalGate V w a₀ Q) l = depPath Q (discardRegister l) := by
  induction l with
  | nil => rfl
  | cons ev l ih =>
    rcases ev with ⟨⟨p,t⟩,h,a⟩
    change localUnrefined p (canonicalGate V w a₀ Q h a) * localOldPath (canonicalGate V w a₀ Q) l =
      depLift p (Q p h a) * depPath Q (discardRegister l)
    rw [← ih (fun e he => hl e (List.mem_cons_of_mem _ he))]
    congr 1
    have howner := hl _ (List.mem_cons_self ..)
    change decodeOwner V w h = some p at howner
    ext i j
    simp only [canonicalGate,howner,localUnrefined,localLift_apply,depLift,Matrix.of_apply,eq_self,true_and]
    exact @ite_cond_congr ℂ _ _ (Nat.decidableForallFin _) Fintype.decidableForallFintype _ _ rfl

theorem refined_owner (V : Verifier) (w : Input) (hw : V.WellFormed)
    (l : {l // l ∈ V.acceptedPaths w}) (m : List (LocalEvent (Fin (V.provers w))
      (Clock V w) ℕ (PrivateOutput V w E)))
    (hm : m ∈ refinements Prod.fst (taggedAccepted (d := n) (E := E) V w hw l))
    (e : LocalEvent (Fin (V.provers w)) (Clock V w) ℕ (PrivateOutput V w E)) (he : e ∈ m) :
    decodeOwner V w e.2.1 = some e.1.1 := by
  have hp := (mem_refinements Prod.fst _ m).mp hm
  have hn : publicOf Prod.fst e ∈ taggedAccepted (d := n) (E := E) V w hw l :=
    hp ▸ List.mem_map_of_mem he
  have hq := (taggedAccepted_spec (d := n) (E := E) V w hw l).1
  have hb : (e.2.1,e.1.1.val,e.2.2.1.val) ∈ l.1 := by
    rw [← hq]
    exact List.mem_map_of_mem hn
  exact decoded_accepted_owner V w hw l.2 hb

abbrev DepData (V : Verifier) (w : Input) (D : Fin (V.provers w) → Type*) := (p : Fin (V.provers w)) → D p


def heteroInstrumentBranches (V : Verifier) (w : Input) (hw : V.WellFormed)
    {D : Fin (V.provers w) → Type*} [∀ p, Fintype (D p)] [∀ p, DecidableEq (D p)]
    (K : ∀ p, ℕ → PrivateOutput V w E → Matrix (D p) (D p) ℂ) :
    List (ℚ × Matrix (DepData V w D) (DepData V w D) ℂ) :=
  (V.acceptedPaths w).attach.flatMap (fun l =>
    (refinements Prod.fst (taggedAccepted (d := Unit) (E := E) V w hw l)).toList.map
      (fun m => ((V.seedCount w : ℚ)⁻¹,depPath K (discardRegister m))))

def heteroInstrumentMixedScore (V : Verifier) (w : Input) (hw : V.WellFormed)
    {D : Fin (V.provers w) → Type*} [∀ p, Fintype (D p)] [∀ p, DecidableEq (D p)]
    (K : ∀ p, ℕ → PrivateOutput V w E → Matrix (D p) (D p) ℂ)
    (ρ : Matrix (DepData V w D) (DepData V w D) ℂ) : ℝ :=
  ((heteroInstrumentBranches V w hw K).map fun b => (b.1 : ℝ) *
    (b.2 * ρ * b.2ᴴ).trace.re).sum

theorem depPath_const (V : Verifier) (w : Input)
    (K : ℕ → PrivateOutput V w E → Matrix n n ℂ)
    (l : List (LocalEvent (Fin (V.provers w)) (Clock V w) ℕ (PrivateOutput V w E))) :
    depPath (D := fun _ => n) (fun _ => K) (discardRegister l) = localOldPath K l := by
  induction l with
  | nil => rfl
  | cons ev l ih =>
    rcases ev with ⟨⟨p,t⟩,h,a⟩
    change depLift p (K h a) * depPath (fun _ => K) (discardRegister l) =
      localUnrefined p (K h a) * localOldPath K l
    rw [ih]
    congr 1
    ext i j
    simp only [localUnrefined,localLift_apply,depLift,Matrix.of_apply,eq_self,true_and]
    exact @ite_cond_congr ℂ _ _ Fintype.decidableForallFintype (Nat.decidableForallFin _) _ _ rfl

theorem heteroInstrumentMixedScore_const (V : Verifier) (w : Input) (hw : V.WellFormed)
    (K : ℕ → PrivateOutput V w E → Matrix n n ℂ)
    (ρ : Matrix (GlobalData (Fin (V.provers w)) n) (GlobalData (Fin (V.provers w)) n) ℂ) :
    heteroInstrumentMixedScore V w hw (D := fun _ => n) (fun _ => K) ρ =
      instrumentMixedScore V w hw K ρ := by
  have hb : heteroInstrumentBranches V w hw (D := fun _ => n) (fun _ => K) =
      instrumentBranches V w hw K := by
    unfold heteroInstrumentBranches instrumentBranches
    apply List.flatMap_congr
    intro l _
    rw [taggedAccepted_type_irrel (d := Unit) (d' := n) (E := E) (E' := E) V w hw l]
    simp only [depPath_const]
  unfold heteroInstrumentMixedScore instrumentMixedScore
  rw [hb]

theorem hetero_instrument_energy_transfer (V : Verifier) (w : Input) (hw : V.WellFormed)
    {D : Fin (V.provers w) → Type*} [∀ p, Fintype (D p)] [∀ p, DecidableEq (D p)]
    (a₀ : PrivateOutput V w E)
    (K : ∀ p, ℕ → PrivateOutput V w E → Matrix (D p) (D p) ℂ)
    (Q : Fin (V.provers w) → ℕ → PrivateOutput V w E → Matrix n n ℂ)
    (v : DepData V w D → ℂ) (x : GlobalData (Fin (V.provers w)) n → ℂ)
    (hQ : ∀ l : List (Fin (V.provers w) × ℕ × PrivateOutput V w E),
      energy (depPath Q l *ᵥ x) = energy (depPath K l *ᵥ v)) :
    accumulatedEnergy (instrumentBranches V w hw (canonicalGate V w a₀ Q)) x =
      accumulatedEnergy (heteroInstrumentBranches V w hw K) v := by
  unfold accumulatedEnergy instrumentBranches heteroInstrumentBranches
  simp only [List.map_flatMap]
  apply congrArg List.sum
  apply List.flatMap_congr
  intro l _
  rw [taggedAccepted_type_irrel (d := Unit) (d' := n) (E := E) (E' := E) V w hw l]
  simp only [List.map_map,Function.comp_apply]
  apply List.map_congr_left
  intro m hm
  -- In any hidden refinement, the encoded history still identifies its owning prover.
  have hr : m ∈ refinements Prod.fst (taggedAccepted (d := n) (E := E) V w hw l) := by
    simpa using hm
  have hz := localOldPath_eq_dep V w a₀ Q m (fun e he => refined_owner (n := n) V w hw l m hr e he)
  have hq : NativeSequentialUnitaryDensity.energy (localOldPath (canonicalGate V w a₀ Q) m *ᵥ x) =
      NativeSequentialUnitaryDensity.energy (depPath K (discardRegister m) *ᵥ v) := by
    rw [hz]
    exact hQ _
  change (↑((V.seedCount w : ℚ)⁻¹) : ℝ) *
    NativeSequentialUnitaryDensity.energy (localOldPath (canonicalGate V w a₀ Q) m *ᵥ x) =
    (↑((V.seedCount w : ℚ)⁻¹) : ℝ) *
    NativeSequentialUnitaryDensity.energy (depPath K (discardRegister m) *ᵥ v)
  rw [hq]

theorem hetero_mixed_instrument_physicalWinAbove (V : Verifier) (w : Input) (hw : V.WellFormed)
    {D : Fin (V.provers w) → Type*} [∀ p, Fintype (D p)] [∀ p, DecidableEq (D p)]
    (a₀ : PrivateOutput V w E)
    (K : ∀ p, ℕ → PrivateOutput V w E → Matrix (D p) (D p) ℂ)
    (hK : ∀ p h, ∑ a, (K p h a)ᴴ * K p h a = 1)
    (ρ : Matrix (DepData V w D) (DepData V w D) ℂ)
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) (t : ℝ)
    (ht : t < heteroInstrumentMixedScore V w hw K ρ) :
    physicalWinAbove V t w := by
  obtain ⟨v,hv,hvt⟩ := mixed_strict_witness (heteroInstrumentBranches V w hw K) ρ hρ htr t ht
  obtain ⟨N,hN,Q,x,hQ,hx,hpath⟩ := common_dimension a₀ K hK v
  let : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  let K' := canonicalGate V w a₀ Q
  have hKh := canonicalGate_normalized V w a₀ Q hQ
  have hx' : energy x = energy v := hx
  have hh := hetero_instrument_energy_transfer V w hw a₀ K Q v x hpath
  have hvt' : t < accumulatedEnergy (heteroInstrumentBranches V w hw K) v / energy v := hvt
  have hs : t < instrumentScore V w hw K' x := by
    rw [← instrumentBranches_energy,hh,hx']
    exact hvt'
  obtain ⟨g,hg,z,hz,hscore⟩ := simulate_accepted_score V w hw a₀ K' hKh x
  have hz' : energy z = energy v := hz.trans hx'
  have hne : z ≠ 0 := by
    intro h
    have hp : 0 < energy v := energy_pos hv
    rw [← hz',h] at hp
    simp [energy] at hp
  exact ⟨_,readoutDim_pos V w (rankSlot V w 0) a₀,g,hg,z,hne,by rwa [hscore]⟩

def InstrumentWinAbove (V : Verifier) (hw : V.WellFormed) (t : ℝ) (w : Input) : Prop :=
  ∃ (dims : Fin (V.provers w) → ℕ) (r : ℕ) (_ : PrivateOutput V w (Fin r))
    (K : ∀ p, ℕ → PrivateOutput V w (Fin r) → Matrix (Fin (dims p)) (Fin (dims p)) ℂ)
    (ρ : Matrix (DepData V w (fun p => Fin (dims p))) (DepData V w (fun p => Fin (dims p))) ℂ),
    ρ.PosSemidef ∧ ρ.trace = 1 ∧ (∀ p h, ∑ a, (K p h a)ᴴ * K p h a = 1) ∧
    t < heteroInstrumentMixedScore V w hw K ρ

theorem instrumentWinAbove_to_physical (V : Verifier) (hw : V.WellFormed) (t : ℝ) (w : Input) :
    InstrumentWinAbove V hw t w → physicalWinAbove V t w := by
  rintro ⟨dims,r,a₀,K,ρ,hρ,htr,hK,ht⟩
  exact hetero_mixed_instrument_physicalWinAbove V w hw a₀ K hK ρ hρ htr t ht

end
end HaltingLCS.NativeFreshRegister
#print axioms HaltingLCS.NativeFreshRegister.localOldPath_eq_dep
#print axioms HaltingLCS.NativeFreshRegister.refined_owner

#print axioms HaltingLCS.NativeFreshRegister.instrumentWinAbove_to_physical
