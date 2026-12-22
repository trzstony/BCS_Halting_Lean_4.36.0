import NativeGeneralComparisonHonest
import Mathlib.Tactic
import NativeStableFourierCompletion
import NativeGeneralComparison
import NativeCVYAnswerPullback
import NativeCodeExtrasCorrect

/- Source: NativeGeneralComparisonActive.lean -/

/-! Passing from the full mathematical question alphabet to an honest
catalogue listing just the questions present in the native draws. Only
positive-mass words need to use that catalogue. -/
set_option autoImplicit false
set_option maxHeartbeats 550000

namespace HaltingLCS.NativeGeneralComparison

open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting
open CVY CVY.Weighted Matrix
open CVYBase (Binary hsSq)
open CVYFullWordWalk (Word eval signed)
open scoped BigOperators

noncomputable section

variable {Γ A S G : Type}

def renameWord (j : A → Γ) (w : Word A) : Word Γ :=
  w.map (fun a => (j a.1, a.2))

theorem eval_renameWord [Group G] (j : A → Γ) (U : Γ → G) (w : Word A) :
    eval U (renameWord j w) = eval (U ∘ j) w := by
  simp only [eval, renameWord, List.map_map]; rfl

def extendAssignment [One G] (j : A → Γ) (U : A → G) (a : Γ) : G := by
  classical
  exact if h : ∃ t, j t = a then U h.choose else 1

theorem extendAssignment_at [One G] (j : A ↪ Γ) (U : A → G) (a : A) :
    extendAssignment j U (j a) = U a := by
  classical
  have h : ∃ t, j t = j a := ⟨a, rfl⟩
  rw [extendAssignment, dite_eq_left h, j.injective h.choose_spec]

theorem eval_extendAssignment [Group G] (j : A ↪ Γ) (U : A → G) (w : Word A) :
    eval (extendAssignment j U) (renameWord j w) = eval U w := by
  rw [eval_renameWord]
  exact congrArg (fun f : A → G => eval f w) (funext (extendAssignment_at j U))

theorem active_word_honest {n : ℕ} (j : A ↪ Γ) (p : PMF S) (full : S → Word Γ)
    (active : S → Word A)
    (hword : ∀ d ∈ p.support, renameWord j (active d) = full d)
    (label : Γ → Binary n)
    (hvalid : ∀ r ∈ (p.map full).support,
      eval (fun a => Multiplicative.ofAdd (label a)) r = 1)
    (r : Word A) (hr : r ∈ (p.map active).support) :
    eval (fun a => Multiplicative.ofAdd (label (j a))) r = 1 := by
  obtain ⟨d, hd, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
  change eval ((fun a => Multiplicative.ofAdd (label a)) ∘ j) (active d) = 1
  rw [← eval_renameWord, hword d hd]
  exact hvalid _ ((PMF.mem_support_map_iff _ _ _).mpr ⟨d, hd, rfl⟩)

theorem active_defect_mean_eq [Fintype S] {D : Type} [Fintype D] [DecidableEq D]
    (j : A ↪ Γ) (p : PMF S) (full : S → Word Γ) (active : S → Word A)
    (hword : ∀ d ∈ p.support, renameWord j (active d) = full d)
    (U : A → unitary (Matrix D D ℂ)) :
    bitRealExpect p (fun d => hsSq ((eval (extendAssignment j U) (full d)).val - 1)) =
      bitRealExpect p (fun d => hsSq ((eval U (active d)).val - 1)) := by
  unfold bitRealExpect
  refine Finset.sum_congr rfl (fun d _ => ?_)
  by_cases hd : d ∈ p.support
  · dsimp only
    rw [← hword d hd, eval_extendAssignment]
  · have hz : p d = 0 := by simpa only [PMF.mem_support_iff, not_ne_iff] using hd
    simp only [hz, ENNReal.toReal_zero, zero_mul]

theorem active_fourier_stability [Fintype S] {n l : ℕ} (v : Fin l → Binary n) (μ : PMF (Fin l))
    (j : A ↪ Γ) (p : PMF S) (full : S → Word Γ) (active : S → Word A)
    (hword : ∀ d ∈ p.support, renameWord j (active d) = full d)
    (input : Fin l → A) (C : ℝ)
    {D : Type} [Fintype D] [DecidableEq D]
    (hStable : ∀ (U : Γ → unitary (Matrix D D ℂ)),
      ∃ π : Multiplicative (Binary n) →* unitary (Matrix D D ℂ),
        bitRealExpect μ (fun i => hsSq ((U (j (input i))).val -
          (π (Multiplicative.ofAdd (v i))).val)) ≤
        C * bitRealExpect p (fun d => hsSq ((eval U (full d)).val - 1)))
    (U : A → unitary (Matrix D D ℂ)) :
    ∃ π : Multiplicative (Binary n) →* unitary (Matrix D D ℂ),
      bitRealExpect μ (fun i => hsSq ((U (input i)).val -
        (π (Multiplicative.ofAdd (v i))).val)) ≤
      C * bitRealExpect p (fun d => hsSq ((eval U (active d)).val - 1)) := by
  obtain ⟨π, hπ⟩ := hStable (extendAssignment j U)
  simp only [extendAssignment_at, active_defect_mean_eq j p full active hword U] at hπ
  exact ⟨π, hπ⟩

end
end HaltingLCS.NativeGeneralComparison

#print axioms HaltingLCS.NativeGeneralComparison.active_word_honest
#print axioms HaltingLCS.NativeGeneralComparison.active_fourier_stability


/- Source: NativeGeneralComparisonMappedModel.lean -/

/-! A serialization may use a different finite occurrence index than the
analytical chart. Equality of pushed-forward word laws is enough, so
duplicate packet words need no occurrence-by-occurrence matching. -/
set_option autoImplicit false
set_option maxHeartbeats 650000

namespace HaltingLCS.NativeGeneralComparison

open Papers.LowTotalDegree.BCSHalting
open CVY CVY.Weighted Matrix
open CVYBase (Binary hsSq)
open CVYFullWordWalk (Word eval)
open scoped BigOperators
open HaltingLCSCodeNamedPresentation (ExtraIndex realExpect realExpect_map_finite)

noncomputable section

variable {Γ A S T : Type}

/-- Equal pushed-forward laws compare losses at the active assignment and
its identity extension even for different sets of drawing occurrences. -/
theorem mapped_defect_mean_eq [Fintype S] [Fintype T] {D : Type} [Fintype D] [DecidableEq D]
    (j : A ↪ Γ) (p : PMF S) (q : PMF T) (active : S → Word A) (full : T → Word Γ)
    (hMap : (p.map active).map (renameWord j) = q.map full)
    (U : A → unitary (Matrix D D ℂ)) :
    bitRealExpect q (fun d => hsSq ((eval (extendAssignment j U) (full d)).val - 1)) =
      bitRealExpect p (fun d => hsSq ((eval U (active d)).val - 1)) := by
  let cost (w : Word Γ) := hsSq ((eval (extendAssignment j U) w).val - 1)
  have h := congrArg (fun w => realExpect w cost) hMap
  rw [PMF.map_comp, realExpect_map_finite, realExpect_map_finite] at h
  exact h.symm.trans (by simp only [cost, Function.comp_apply, eval_extendAssignment, bitRealExpect])

/-- An exact real cost identity certifies the word PMF, without
identifying the finite occurrences or merging duplicates by hand. -/
theorem mapped_word_law_of_expect [Fintype S] [Fintype T]
    (j : A ↪ Γ) (p : PMF S) (q : PMF T) (active : S → Word A) (full : T → Word Γ)
    (h : ∀ c : Word Γ → ℝ,
      bitRealExpect p (fun d => c (renameWord j (active d))) =
        bitRealExpect q (fun d => c (full d))) :
    (p.map active).map (renameWord j) = q.map full := by
  classical
  rw [PMF.map_comp]
  apply PMF.ext
  intro w
  let c (x : Word Γ) : ℝ := if x = w then 1 else 0
  have eval_single (r : PMF (Word Γ)) : realExpect r c = (r w).toReal := by
    unfold realExpect
    rw [tsum_eq_single w]
    · simp [c]
    · intro x hx
      simp [c, hx]
  have he := h c
  change (∑ d, (p d).toReal * c ((renameWord j ∘ active) d)) =
    (∑ d, (q d).toReal * c (full d)) at he
  rw [← realExpect_map_finite, ← realExpect_map_finite, eval_single, eval_single] at he
  exact (ENNReal.toReal_eq_toReal_iff'
    ((p.map (renameWord j ∘ active)).apply_ne_top w) ((q.map full).apply_ne_top w)).mp he

/-- Complete the active packet law itself, regardless of how its law was
presented in the full-chart proof. -/
def activeModelOfMap [Fintype A] [Fintype S] [Fintype T] {n l : ℕ}
    (v : Fin l → Binary n) (μ : PMF (Fin l))
    (j : A ↪ Γ) (p : PMF S) (q : PMF T) (active : S → Word A) (full : T → Word Γ)
    (hMap : (p.map active).map (renameWord j) = q.map full)
    (label : Γ → Binary n) (labelA : A → Binary n)
    (hLabel : ∀ a, labelA a = label (j a))
    (input : Fin l → A) (hinput : ∀ i, labelA (input i) = v i)
    (hRat : HasRationalMass μ → HasRationalMass p) (hLen : ∀ d, (active d).length ≤ 4)
    (hValid : ∀ w ∈ (q.map full).support,
      eval (fun a => Multiplicative.ofAdd (label a)) w = 1)
    (hStable : ∀ {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
      (U : Γ → unitary (Matrix D D ℂ)),
      ∃ π : Multiplicative (Binary n) →* unitary (Matrix D D ℂ),
        bitRealExpect μ (fun i => hsSq ((U (j (input i))).val -
          (π (Multiplicative.ofAdd (v i))).val)) ≤
        (HaltingLCSCodePresentation.absoluteConstant / 2) *
          bitRealExpect q (fun d => hsSq ((eval U (full d)).val - 1))) :
    NativeStableRootCode.Model v μ := by
  letI : Nonempty (ExtraIndex labelA) := ⟨.finish (input μ.support_nonempty.choose)⟩
  have hvalid (w : Word A) (hw : w ∈ (p.map active).support) :
      eval (fun a => Multiplicative.ofAdd (labelA a)) w = 1 := by
    have h' : renameWord j w ∈ ((p.map active).map (renameWord j)).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨w, hw, rfl⟩
    rw [hMap] at h'
    simp only [hLabel]
    change eval ((fun a => Multiplicative.ofAdd (label a)) ∘ j) w = 1
    rw [← eval_renameWord]
    exact hValid _ h'
  apply NativeStableRootCode.ofFourier v μ labelA input hinput p active hRat hLen hvalid
  intro D _ _ _ U
  obtain ⟨π, hπ⟩ := hStable (extendAssignment j U)
  simp only [extendAssignment_at, mapped_defect_mean_eq j p q active full hMap U] at hπ
  exact ⟨π, hπ⟩

end
end HaltingLCS.NativeGeneralComparison

#print axioms HaltingLCS.NativeGeneralComparison.mapped_defect_mean_eq
#print axioms HaltingLCS.NativeGeneralComparison.activeModelOfMap
#print axioms HaltingLCS.NativeGeneralComparison.mapped_word_law_of_expect


/- Source: NativeGeneralComparisonTransport.lean -/

/-! The same loss bound on the actual canonical affine parametrization.
Reindex the questions and pull Alice's ordinary-line polynomial answers
back before applying the analytic soundness theorem. Bob's designated
bit measurement is shared unchanged by the two branches. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000

namespace HaltingLCS.NativeGeneralComparison

open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting
open CVY CVY.Weighted Cslib.Quantum StrategyMatrix Matrix
open CVYBase (Binary hsSq maxDensity maxDensity_psd)
open MixedBlock (prob)
open RecoveryDistance (prob_map)
open HaltingLCSCodeView
open HaltingLCSCodeRelations (namedAssignment designatedMean_bound codeConstant prescribedCode)
open NativeConcreteKernel (K)
open NativeCVYDrawTransport (Reparam)
open NativeCVYTestExposure (reparamAlice reparamBobField reparamTest)
open NativeCVYAnswerPullback (pullbackAnswer ordinaryAnswer_eval)
open ProjectionPCPFieldBitNativeCodec (Modulus)

noncomputable section

attribute [local instance] NativeConcreteKernel.nativeFintype NativeConcreteKernel.nativeDecEq

variable {e k m s : ℕ} (P : Vector Bit (e+1))
variable [Fact (Irreducible (Modulus P))] [Fact (Modulus P).Monic]
  [Fact ((Modulus P).natDegree = e)]
variable {D R : Type} [Fintype D] [DecidableEq D] [Nonempty D] [Fintype R]
variable {V : Views k R}

local notation "F₀" => K P
local notation "ρ" => maxDensity D

def pullAlice (T : Reparam F₀ k m)
    (A : AliceQuestion F₀ k m s → POVM (Coefficients F₀ s) D)
    (a : AliceQuestion F₀ k m s) : POVM (Coefficients F₀ s) D :=
  mapOutcome (pullbackAnswer P T a) (A (reparamAlice P T a))

theorem reparam_quantum_loss (T : Reparam F₀ k m) (lambda : F₀ → Bit)
    (A : AliceQuestion F₀ k m s → POVM (Coefficients F₀ s) D)
    (B : BobFieldQuestion F₀ k m s → POVM F₀ D) (Bob : Fin k → POVM Bit D)
    (t : BitTest F₀ k m s)
    (ht : match t with | .inr (.inl _, _) => False | _ => True) :
    cvyQuantumLoss ρ lambda (pullAlice P T A) (B ∘ reparamBobField P T) Bob t =
      cvyQuantumLoss ρ lambda A B Bob (reparamTest P T t) := by
  classical
  rcases t with ⟨a,b,u⟩ | ⟨a,i⟩
  · have h := prob_map maxDensity_psd (A (reparamAlice P T a)) (B (reparamBobField P T b))
      (pullbackAnswer P T a) id (fun c y => coefficientEval s u c ≠ y)
    simp only [mapOutcome_id, id_eq] at h
    change prob ρ (mapOutcome (pullbackAnswer P T a) (A (reparamAlice P T a)))
      (B (reparamBobField P T b)) (fun c y => coefficientEval s u c ≠ y) = _
    rw [h]
    rcases a with ⟨j,l⟩ | q
    · simp only [reparamTest, cvyQuantumLoss, ordinaryAnswer_eval]
    · rfl
  · have h := prob_map maxDensity_psd (A (reparamAlice P T a)) (Bob i)
      (pullbackAnswer P T a) id (fun c y => lambda (coefficientEval s 0 c) ≠ y)
    simp only [mapOutcome_id, id_eq] at h
    change prob ρ (mapOutcome (pullbackAnswer P T a) (A (reparamAlice P T a)))
      (Bob i) (fun c y => lambda (coefficientEval s 0 c) ≠ y) = _
    rw [h]
    rcases a with ⟨j,l⟩ | q
    · exact False.elim ht
    · rfl

/-- Transport the test law and leave every legal-view draw unchanged. -/
def reparamCombined (T : Reparam F₀ k m) :
    CombinedTest V F₀ m s → CombinedTest V F₀ m s :=
  Sum.map (reparamTest P T) id

theorem reparam_inl_support (T : Reparam F₀ k m)
    (p : PMF R) (ξ : PMF (Fin k)) (loc : Fin k → Point F₀ m) (hm : 0 < m) (hs : 0 < s)
    {t : BitTest F₀ k m s}
    (ht : Sum.inl t ∈ ((combinedLaw V p ξ loc hm hs).map
      (reparamCombined (V := V) P T)).support) :
    ∃ d : BitDraw F₀ k m s, reparamTest P T (testForDraw loc d) = t := by
  obtain ⟨w,hw,he⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
  cases w with
  | inl a =>
    change Sum.inl (reparamTest P T a) = Sum.inl t at he
    have h := inl_mem_combined_support hw
    change a ∈ ((drawLaw ξ hm hs).map (testForDraw loc)).support at h
    obtain ⟨d, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
    exact ⟨d,Sum.inl.inj he⟩
  | inr b => cases he

theorem reparam_draw_loss (T : Reparam F₀ k m) (lambda : F₀ → Bit)
    (A : AliceQuestion F₀ k m s → POVM (Coefficients F₀ s) D)
    (B : BobFieldQuestion F₀ k m s → POVM F₀ D) (Bob : Fin k → POVM Bit D)
    (loc : Fin k → Point F₀ m) (d : BitDraw F₀ k m s) :
    cvyQuantumLoss ρ lambda (pullAlice P T A) (B ∘ reparamBobField P T) Bob (testForDraw loc d) =
      cvyQuantumLoss ρ lambda A B Bob (reparamTest P T (testForDraw loc d)) := by
  apply reparam_quantum_loss
  rcases d with ⟨j,l,u⟩ | ⟨⟨j,t,z⟩,o⟩
  · exact True.intro
  · rcases o with _ | u
    · rcases j with l | ⟨i,v⟩
      · exact True.intro
      · by_cases h : t = 0 <;> simp [testForDraw, h]
    · exact True.intro

theorem reparam_mean_loss (T : Reparam F₀ k m) (lambda : F₀ → Bit)
    (A : AliceQuestion F₀ k m s → POVM (Coefficients F₀ s) D)
    (B : BobFieldQuestion F₀ k m s → POVM F₀ D) (Bob : Fin k → POVM Bit D)
    (L : (r : R) → POVM (Word (V.width r)) D)
    (p : PMF R) (ξ : PMF (Fin k)) (loc : Fin k → Point F₀ m) (hm : 0 < m) (hs : 0 < s) :
    bitRealExpect (combinedLaw V p ξ loc hm hs)
      (combinedReject V lambda (pullAlice P T A) (B ∘ reparamBobField P T) Bob L) =
    bitRealExpect ((combinedLaw V p ξ loc hm hs).map (reparamCombined (V := V) P T))
      (combinedReject V lambda A B Bob L) := by
  rw [combinedReject_mean, bitRealExpect_map, combinedLaw, bitRealExpect_fair]
  simp only [ite_true, Bool.false_eq_true, ite_false, bitRealExpect_map, bitRealExpect_bind,
    bitRealExpect_uniform, Function.comp_apply, reparamCombined, Sum.map_inr,
    id_eq, combinedReject, viewLoss]
  rw [testLaw]
  simp only [bitRealExpect_map]
  have he : (cvyQuantumLoss ρ lambda (pullAlice P T A) (B ∘ reparamBobField P T) Bob ∘ testForDraw loc) =
      ((combinedReject V lambda A B Bob L ∘ Sum.map (reparamTest P T) id) ∘ Sum.inl) ∘
        testForDraw loc := by
    funext d
    exact reparam_draw_loss P T lambda A B Bob loc d
  rw [he]

theorem fourier_transport_stability (C : Chart F₀ s V) (T : Reparam F₀ k m)
    (U : Named C m → unitary (Matrix D D ℂ)) {n l b : ℕ}
    (v : Fin l → Binary n) (p : PMF R) (input : Fin l → Fin k) (μ : PMF (Fin l))
    {K₀ : ℝ} (hK : 0 ≤ K₀) (hrob : Robust V p (prescribedCode v) μ input K₀)
    (hm : 0 < m) (hs : 0 < s) (hb : s * 2 ^ (s - 1) ≤ b)
    (hqs : 3200 * (s + 1) ≤ Fintype.card F₀ ∨ 8 * (s + 1) * (s + 1)^2 ≤ Fintype.card F₀)
    (hqb : 3200 * (b + 1) ≤ Fintype.card F₀ ∨ 8 * (m + 1) * (b + 1)^2 ≤ Fintype.card F₀)
    (loc : Fin k → Point F₀ m) :
    ∃ π : Multiplicative (Binary n) →* unitary (Matrix D D ℂ),
      bitRealExpect μ (fun j => hsSq ((U (bitTag C m (input j))).val -
        (π (Multiplicative.ofAdd (v j))).val)) ≤
        codeConstant K₀ * bitRealExpect
          (fourierDrawLaw C ((combinedLaw V p (mixedLaw V p input μ) loc hm hs).map
            (reparamCombined (V := V) P T))) (drawDefect C U) := by
  let law := combinedLaw V p (mixedLaw V p input μ) loc hm hs
  let mappedLaw := law.map (reparamCombined (V := V) P T)
  let e := bitRealExpect mappedLaw (combinedReject V C.lambda (gameA C U)
    (gameB C U) (gameBit C U) (gameView C U))
  obtain ⟨A, hA, hlegal, hbit⟩ := correct_from_game V p (prescribedCode v) μ input
    hK hrob hm hs hb hqs hqb loc C.lambda (pullAlice P T (gameA C U))
    (gameB C U ∘ reparamBobField P T) (gameBit C U) (gameView C U) (gameView_legal C U)
  change _ ≤ (6 * K₀ + (12 * K₀ + 4) * soundnessConstant) *
    bitRealExpect law (combinedReject V C.lambda (pullAlice P T (gameA C U))
      (gameB C U ∘ reparamBobField P T) (gameBit C U) (gameView C U)) at hbit
  rw [reparam_mean_loss P T C.lambda _ _ _ _ p (mixedLaw V p input μ) loc hm hs] at hbit
  change _ ≤ (6 * K₀ + (12 * K₀ + 4) * soundnessConstant) * e at hbit
  let Uin (i : Fin l) := namedAssignment U (rightTag C (.inr (input i)))
  have hzero (i : Fin l) : Uin i 0 = 1 := by simp [Uin, namedAssignment]
  obtain ⟨π, hπ⟩ := designatedMean_bound v μ A hA hlegal Uin hzero hbit
  have hstep (i : Fin l) : Uin i (fun _ => 1) = U (bitTag C m (input i)) :=
    dite_eq_right (by intro h; exact one_ne_zero (congrFun h ()))
  change bitRealExpect μ (fun j => hsSq ((Uin j (fun _ => 1)).val -
    (π (Multiplicative.ofAdd (v j))).val)) ≤ _ at hπ
  simp only [hstep] at hπ
  refine ⟨π,hπ.trans_eq ?_⟩
  change _ = codeConstant K₀ * bitRealExpect (fourierDrawLaw C mappedLaw) (drawDefect C U)
  rw [fourier_mean_defect, codeConstant]
  change 4 * ((6 * K₀ + (12 * K₀ + 4) * soundnessConstant) * e) = 
    (2 * (6 * K₀ + (12 * K₀ + 4) * soundnessConstant)) * (2 * e)
  ring

end
end HaltingLCS.NativeGeneralComparison

#print axioms HaltingLCS.NativeGeneralComparison.reparam_mean_loss
#print axioms HaltingLCS.NativeGeneralComparison.fourier_transport_stability

#print axioms HaltingLCS.NativeGeneralComparison.reparam_inl_support


/- Source: NativeGeneralComparisonPacketModel.lean -/

/-! The typed root model directly on the publisher's ordered rows:
its generator family and labels reduce to the native extras decoder. -/
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace HaltingLCS.NativeGeneralComparison

open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting
open CVY CVY.Weighted Matrix
open CVYBase (Binary hsSq)
open CVYFullWordWalk (Word eval)
open HaltingLCSCodeView (Views Robust combinedLaw mixedLaw)
open HaltingLCSCodeRelations (prescribedCode)
open HaltingLCSKernelSampler (concreteConstant)
open HaltingLCSCodePresentation (absoluteConstant)
open NativeConcreteKernel (K)
open NativeCVYDrawTransport (Reparam)
open ProjectionPCPFieldBitNativeCodec (Modulus)
open NativeCodeExtras (Input labels)

noncomputable section

attribute [local instance] NativeConcreteKernel.nativeFintype NativeConcreteKernel.nativeDecEq

variable {e k m s l b : ℕ} (P : Vector Bit (e+1))
variable [Fact (Irreducible (Modulus P))] [Fact (Modulus P).Monic]
  [Fact ((Modulus P).natDegree = e)]
variable {R S : Type} [Fintype R] [Fintype S] {V : Views k R}

local notation "F₀" => K P

def reparamPacketModel (E : Input) (v : Fin l → Binary E.1) (μ : PMF (Fin l))
    (C : Chart F₀ s V) (T : Reparam F₀ k m) (p : PMF R) (input : Fin l → Fin k)
    (hrob : Robust V p (prescribedCode v) μ input (concreteConstant * concreteConstant))
    (loc : Fin k → Point F₀ m) (hm : 0 < m) (hs : 0 < s) (hb : s * 2 ^ (s - 1) ≤ b)
    (hqs : 3200 * (s + 1) ≤ Fintype.card F₀ ∨ 8 * (s + 1) * (s + 1)^2 ≤ Fintype.card F₀)
    (hqb : 3200 * (b + 1) ≤ Fintype.card F₀ ∨ 8 * (m + 1) * (b + 1)^2 ≤ Fintype.card F₀)
    (j : Fin E.2.length ↪ Named C m) (inputA : Fin l → Fin E.2.length)
    (input_eq : ∀ i, j (inputA i) = bitTag C m (input i))
    (label : Named C m → Binary E.1)
    (hLabel : ∀ a, labels E a = label (j a)) (hInput : ∀ i, labels E (inputA i) = v i)
    (r : PMF S) (w : S → Word (Fin E.2.length)) (hRat : HasRationalMass r)
    (hLen : ∀ d, (w d).length ≤ 4)
    (hMap : (r.map w).map (renameWord j) =
      fourierLaw C ((combinedLaw V p (mixedLaw V p input μ) loc hm hs).map
        (reparamCombined (V := V) P T)))
    (hValid : ∀ w ∈ (fourierLaw C ((combinedLaw V p (mixedLaw V p input μ) loc hm hs).map
      (reparamCombined (V := V) P T))).support,
      eval (fun a => Multiplicative.ofAdd (label a)) w = 1) :
    NativeStableRootCode.Model v μ := by
  let law := (combinedLaw V p (mixedLaw V p input μ) loc hm hs).map
    (reparamCombined (V := V) P T)
  refine activeModelOfMap v μ j r (fourierDrawLaw C law) w (fourierWord C) hMap
    label (labels E) hLabel inputA hInput (fun _ => hRat) hLen hValid ?_
  intro D _ _ _ U
  have hC : absoluteConstant / 2 = HaltingLCSCodeRelations.codeConstant
      (concreteConstant * concreteConstant) := by
    unfold absoluteConstant
    ring
  change ∃ π : Multiplicative (Binary E.1) →* unitary (Matrix D D ℂ),
    bitRealExpect μ (fun i => hsSq ((U (j (inputA i))).val -
      (π (Multiplicative.ofAdd (v i))).val)) ≤
      (absoluteConstant / 2) * bitRealExpect (fourierDrawLaw C law) (drawDefect C U)
  simp only [input_eq, hC]
  exact fourier_transport_stability P C T U v p input μ (mul_self_nonneg concreteConstant)
    hrob hm hs hb hqs hqb loc

end
end HaltingLCS.NativeGeneralComparison

#print axioms HaltingLCS.NativeGeneralComparison.reparamPacketModel
