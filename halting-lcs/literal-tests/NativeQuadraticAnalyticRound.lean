import NativeQuadraticAnalyticJoint
import NativeQuadraticAnalyticFull
import JoinedLaw
import RationalSupport
import Papers.LowTotalDegree.BCSHalting.HaltingLCSOccurrenceReplacement
import Papers.LowTotalDegree.BCSHalting.CVYBitConditionalLaw

/-! Degree-parametric first-layer rounding of the *joint* five-family and
additive-code presentation. This uses the exact occurrence-weighted law on
tickets. The caller supplies the checked occurrence load and marker mass
bounds for the actual registry, and the exact public-word interpretation. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4000
open scoped BigOperators Matrix.Norms.Frobenius
namespace HaltingLCS.NativeQuadraticAnalytic

open Matrix Papers.LowTotalDegree.BCSHalting HaltingGroupWitness
open HaltingLCSExtendSplits HaltingLCSRootWords HaltingLCSExtendTable
open HaltingLCS.LiteralTests HaltingLCS.DetectingSupport CVY CVY.Weighted
open HaltingLCSCodeNamedPresentation (realExpect)
open CVYBase (Binary hsSq hsSq_nonneg)
open CVYFullRelatorAveraging (occurrences)
open SlofstraSixRows (hsDistance)

noncomputable section

variable {A : Type} {R : Rel A} {r : ℕ} {hr : 4 < r}
variable (D : PairRegistry A r hr) (B : Bases A R)
variable (literal : Trial B r hr → Word (PublicName D))
variable (rat : ∀ q, HasRationalMass (D.law q))

local instance : DecidableEq (PublicName D) := Classical.decEq _

def codeLaw (q : Root r hr) :=
  (D.presentation q).relatorLaw

include rat in
theorem codeLaw_rational (q : Root r hr) : HasRationalMass (codeLaw D q) :=
  (D.presentation q).rationalLaw (rat q)

def codeWeight (q : Root r hr) (w : CodeWord D q) : ℚ :=
  massRat (codeLaw D q) (codeLaw_rational D rat q) w.val

theorem codeWeight_pos (q : Root r hr) (w : CodeWord D q) :
    0 < codeWeight D rat q w :=
  massRat_pos (codeLaw D q) (codeLaw_rational D rat q) w

theorem codeWeight_total (q : Root r hr) : ∑ w, codeWeight D rat q w = 1 := by
  let : Fintype (codeLaw D q).support := jointCodeWordFintype D q
  exact massRat_support_total (codeLaw D q) (codeLaw_rational D rat q)

def jointTicketWeight : JointTicket D B → ℚ :=
  joinedWeight (weight B r hr) (codeWeight D rat)

theorem jointTicketWeight_pos (a : JointTicket D B) : 0 < jointTicketWeight D B rat a :=
  joinedWeight_pos _ _ (weight_pos B r hr) (codeWeight_pos D rat) a

theorem jointTicketWeight_total : ∑ a, jointTicketWeight D B rat a = 1 :=
  joinedWeight_normalized _ _ (weight_sum B r hr) (codeWeight_total D rat)

variable {N : Type} [Fintype N] [DecidableEq N] [Nonempty N]
variable (U : JointName D → unitary (Matrix N N ℂ))

omit [Nonempty N] in
theorem roundDistance_sq_eq (u v : unitary (Matrix N N ℂ)) :
    hsDistance u v ^ 2 = hsSq (u.val - v.val) := by
  unfold hsDistance hsSq
  rw [div_pow,Real.sq_sqrt (by positivity : (0 : ℝ) ≤ Fintype.card N)]

def jointWordDefect (w : Word (JointName D)) : ℝ :=
  hsSq ((value U w).val - 1)

def ticketMean : ℝ :=
  ∑ a : JointTicket D B, (jointTicketWeight D B rat a : ℝ) *
    jointWordDefect D U (jointWord D B literal a)

omit [Nonempty N] in
theorem ticketMean_nonneg : 0 ≤ ticketMean D B literal rat U :=
  Finset.sum_nonneg fun a _ =>
    mul_nonneg (by exact_mod_cast (jointTicketWeight_pos D B rat a).le) (hsSq_nonneg _)

omit [Nonempty N] in
theorem code_mean_eq (q : Root r hr) :
    realExpect (codeLaw D q)
      (fun w => hsSq ((CVYFullWordWalk.eval (U ∘ codeName D q) w).val - 1)) =
    ∑ a : CodeWord D q, (codeWeight D rat q a : ℝ) *
      jointWordDefect D U (jointWord D B literal (.inr ⟨q,a⟩)) := by
  classical
  let P := codeLaw D q
  let C := CodeGen D q
  let c : CVYFullWordWalk.Word C → ℝ :=
    fun w => hsSq ((CVYFullWordWalk.eval (U ∘ codeName D q) w).val - 1)
  let f := fun w => (P w).toReal * c w
  have hf : Function.support f ⊆ P.support := by
    intro w h
    by_contra hn
    have hz : P w = 0 := by simpa [PMF.mem_support_iff] using hn
    apply h
    simp [f,hz]
  change ∑' w, f w = _
  rw [← tsum_subtype_eq_of_support_subset hf]
  let : Fintype P.support := jointCodeWordFintype D q
  rw [tsum_fintype (L := SummationFilter.unconditional _) (fun w : P.support => f w.val)]
  apply Finset.sum_congr rfl
  intro a _
  have hm : (P a.val).toReal = (codeWeight D rat q a : ℝ) :=
    massRat_toReal _ _ _
  dsimp only [f]
  rw [hm]
  congr 1
  change c a.val = hsSq ((value U (rename (codeName D q) a.val)).val - 1)
  rw [value_rename_joint, value_eq_cvy_eval]

omit [Nonempty N] in
theorem code_pair_defect_le (q : Root r hr) :
    (∑ a : CodeWord D q, (codeWeight D rat q a : ℝ) *
      jointWordDefect D U (jointWord D B literal (.inr ⟨q,a⟩))) ≤
    (2 * Fintype.card (Root r hr) : ℝ) * ticketMean D B literal rat U :=
  additive_pair_le_joined (L := Trial B r hr) (P := Root r hr)
    (C := fun q => CodeWord D q)
    (weight B r hr) (codeWeight D rat)
    (fun a => (weight_pos B r hr a).le)
    (fun q a => (codeWeight_pos D rat q a).le)
    (fun a => jointWordDefect D U (jointWord D B literal a)) (fun _ => hsSq_nonneg _) q

omit [Nonempty N] in
theorem five_defect_le :
    (∑ a : Trial B r hr, (weight B r hr a : ℝ) *
      jointWordDefect D U (jointWord D B literal (.inl a))) ≤
    2 * ticketMean D B literal rat U := by
  unfold ticketMean jointTicketWeight
  rw [joined_mean_eq]
  have hn : 0 ≤ (∑ q : Root r hr, ∑ a : CodeWord D q,
    (codeWeight D rat q a : ℝ) *
      jointWordDefect D U (jointWord D B literal (.inr ⟨q,a⟩))) /
      (2 * Fintype.card (Root r hr)) := by
    apply div_nonneg _ (by positivity)
    exact Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun a _ =>
      mul_nonneg (by exact_mod_cast (codeWeight_pos D rat q a).le) (hsSq_nonneg _)
  linarith only [hn]

def lossConstant : ℝ :=
  HaltingLCSCodePresentation.absoluteConstant * (2 * Fintype.card (Root r hr))

theorem lossConstant_nonneg : 0 ≤ lossConstant (r := r) (hr := hr) :=
  mul_nonneg HaltingLCSCodePresentation.absoluteConstant_nonneg (by positivity)

abbrev BinaryPairRepr :=
  Root r hr → Multiplicative (Binary D.dim) →* unitary (Matrix N N ℂ)

def labelCost (π : BinaryPairRepr (N := N) D) (q : Root r hr) :
    Fin (D.width q) → ℝ :=
  fun j => hsSq ((U (.inl (.inr ⟨q,j⟩))).val -
    (π q (Multiplicative.ofAdd (codeVector D q j))).val)

theorem pair_stability (q : Root r hr) :
    ∃ π : Multiplicative (Binary D.dim) →* unitary (Matrix N N ℂ),
      bitRealExpect (D.law q)
        (fun j => hsSq ((U (.inl (.inr ⟨q,j⟩))).val -
          (π (Multiplicative.ofAdd (codeVector D q j))).val)) ≤
      lossConstant (r := r) (hr := hr) * ticketMean D B literal rat U := by
  obtain ⟨π,hπ⟩ := (D.presentation q).stable (U ∘ codeName D q)
  refine ⟨π,?_⟩
  have hb := code_pair_defect_le D B literal rat U q
  rw [← code_mean_eq D B literal rat U q] at hb
  have hc := mul_le_mul_of_nonneg_left hb HaltingLCSCodePresentation.absoluteConstant_nonneg
  rw [← mul_assoc] at hc
  have hd (j : Fin (D.width q)) :
      codeName D q ((D.presentation q).designated j) =
        .inl (.inr ⟨q,j⟩) := codeName_designated D q j
  simp only [Function.comp_apply,hd] at hπ
  exact hπ.trans hc

def replacePublic (π : BinaryPairRepr (N := N) D) :
    PublicName D → unitary (Matrix N N ℂ)
  | .inl g => U (.inl (.inl g))
  | .inr ⟨q,j⟩ => π q (Multiplicative.ofAdd (codeVector D q j))

def publicLoad (p : PublicName D) : ℝ :=
  ∑ s : Trial B r hr, (weight B r hr s : ℝ) * (occurrences p (literal s) : ℝ)

def publicAllocation : PublicName D → ℝ
  | .inl g => publicLoad D B literal (.inl g) / 10
  | .inr ⟨q,j⟩ => (D.law q j).toReal

/-- The public occurrence law must provide this load bound. The actual
registry includes a quarter of its mass on at most one additional marker
and the identity; the existing weighted load construction supplies it. -/
def LoadBound : Prop :=
  ∀ q j, publicLoad D B literal (.inr ⟨q,j⟩) ≤ 10 * (D.law q j).toReal

theorem load_bound (hLoad : LoadBound D B literal) (p : PublicName D) :
    publicLoad D B literal p ≤ 10 * publicAllocation D B literal p := by
  rcases p with g | ⟨q,j⟩
  · change _ ≤ 10 * (publicLoad D B literal (.inl g) / 10)
    linarith
  · exact hLoad q j

omit [Nonempty N] in
theorem five_replacement (hLoad : LoadBound D B literal)
    (hLit : ∀ a, rename (publicInterpret D) (literal a) = word B r hr a)
    (π : BinaryPairRepr (N := N) D) :
    (∑ s : Trial B r hr, (weight B r hr s : ℝ) *
      hsDistance (value (replacePublic D U π) (literal s)) 1 ^ 2) ≤
    4 * ticketMean D B literal rat U +
      100 * ∑ q, bitRealExpect (D.law q) (labelCost D U π q) := by
  classical
  let u : PublicName D → unitary (Matrix N N ℂ) := U ∘ Sum.inl
  let v := replacePublic D U π
  let μ := publicAllocation D B literal
  let ω := fun s : Trial B r hr => (weight B r hr s : ℝ)
  have hDom (p : PublicName D) :
      (∑ s, ω s * (occurrences p (literal s) : ℝ)) ≤ 2 * (5 : ℕ) * μ p := by
    norm_num
    exact load_bound D B literal hLoad p
  have hlen (s : Trial B r hr) : (literal s).length ≤ 5 := by
    have h := congrArg List.length (hLit s)
    rw [rename,List.length_map] at h
    rw [h]
    exact word_length B r hr s
  have h := HaltingLCSOccurrenceReplacement.mean_replacement u v literal ω μ
    (fun s => Rat.cast_nonneg.mpr (weight_pos B r hr s).le) 5 hlen hDom
  have hmean : (∑ s, ω s * hsDistance (value u (literal s)) 1 ^ 2) ≤
      2 * ticketMean D B literal rat U := by
    have hb := five_defect_le D B literal rat U
    refine le_trans (le_of_eq ?_) hb
    apply Finset.sum_congr rfl
    intro s _
    rw [roundDistance_sq_eq]
    unfold jointWordDefect
    change ω s * hsSq ((value u (literal s)).val - 1) =
      ω s * hsSq ((value U (rename Sum.inl (literal s))).val - 1)
    rw [value_rename_joint]
  have hcost : (∑ p, μ p * hsDistance (u p) (v p) ^ 2) =
      ∑ q, bitRealExpect (D.law q) (labelCost D U π q) := by
    rw [Fintype.sum_sum_type,Fintype.sum_sigma]
    have hz (g : Table r) : μ (.inl g) * hsDistance (u (.inl g)) (v (.inl g)) ^ 2 = 0 := by
      rw [roundDistance_sq_eq]
      change μ (.inl g) * hsSq ((U (.inl (.inl g))).val - (U (.inl (.inl g))).val) = _
      simp [hsSq]
    simp only [hz, Finset.sum_const_zero,zero_add]
    apply Finset.sum_congr rfl
    intro q _
    unfold bitRealExpect labelCost
    apply Finset.sum_congr rfl
    intro j _
    rw [roundDistance_sq_eq]
    rfl
  change (∑ s, ω s * hsDistance (value v (literal s)) 1 ^ 2) ≤
    2 * (∑ s, ω s * hsDistance (value u (literal s)) 1 ^ 2) +
      4 * (5 : ℕ)^2 * (∑ p, μ p * hsDistance (u p) (v p) ^ 2) at h
  rw [hcost] at h
  change (∑ s, ω s * hsDistance (value v (literal s)) 1 ^ 2) ≤
    4 * ticketMean D B literal rat U + 100 * ∑ q, bitRealExpect (D.law q) (labelCost D U π q)
  norm_num at h
  linarith only [h,hmean]

def coefficientRepr (π : BinaryPairRepr (N := N) D) : PairRepr (D := N) A r hr :=
  fun q => {
    toFun := fun a => π q (Multiplicative.ofAdd (D.coefficientCoordinates a.toAdd))
    map_one' := by change π q (Multiplicative.ofAdd (D.coefficientCoordinates 0)) = 1
                   rw [map_zero]; exact (π q).map_one
    map_mul' := by intro x y
                   change π q (Multiplicative.ofAdd (D.coefficientCoordinates (x.toAdd+y.toAdd))) = _
                   rw [map_add]; exact (π q).map_mul _ _
  }

omit [Nonempty N] in
theorem decoded_public (π : BinaryPairRepr (N := N) D) :
    decodedName A r hr (fun g => U (.inl (.inl g))) (coefficientRepr D π) ∘
      publicInterpret D = replacePublic D U π := by
  funext x
  rcases x with g | ⟨q,j⟩
  · rfl
  · exact decodedName_root A r hr _ _ q (D.label q j)

omit [Nonempty N] in
theorem root_mean_eq (hLit : ∀ a, rename (publicInterpret D) (literal a) = word B r hr a)
    (π : BinaryPairRepr (N := N) D) :
    rootMean A R r hr (fun g => U (.inl (.inl g))) (coefficientRepr D π) B =
    ∑ s : Trial B r hr, (weight B r hr s : ℝ) *
      hsDistance (value (replacePublic D U π) (literal s)) 1 ^ 2 := by
  unfold rootMean rootDefect
  apply Finset.sum_congr rfl
  intro s _
  rw [← hLit, value_rename_joint, decoded_public]

/-- Marker selection and occurrence rounding on the generic registry.
The pointwise label bound captures the adjoined mark's nonvanishing,
including when the input tile marker is the zero polynomial. -/
theorem round_roots (hLoad : LoadBound D B literal)
    (hLit : ∀ a, rename (publicInterpret D) (literal a) = word B r hr a)
    (qₘ : Root r hr) (jₘ : Fin (D.width qₘ))
    (hMarkerMass : 1/4 ≤ (D.law qₘ jₘ).toReal) :
    ∃ π : PairRepr (D := N) A r hr,
      rootMean A R r hr (fun g => U (.inl (.inl g))) π B ≤
        (4 + 100 * Fintype.card (Root r hr) * lossConstant (r := r) (hr := hr)) *
          ticketMean D B literal rat U ∧
      hsDistance (U (.inl (.inr ⟨qₘ,jₘ⟩)))
        (rootValue A r hr π qₘ (D.label qₘ jₘ)) ^ 2 ≤
        (4 * lossConstant (r := r) (hr := hr)) * ticketMean D B literal rat U := by
  classical
  choose π hπ using pair_stability D B literal rat U
  have h (q : Root r hr) :
      bitRealExpect (D.law q) (labelCost D U π q) ≤
        lossConstant (r := r) (hr := hr) * ticketMean D B literal rat U := hπ q
  refine ⟨coefficientRepr D π, ?_, ?_⟩
  · rw [root_mean_eq D B literal U hLit π]
    have hsum := Finset.sum_le_sum (fun q (_ : q ∈ Finset.univ) => h q)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hsum
    have hscale := mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ) ≤ 100)
    apply (five_replacement D B literal rat U hLoad hLit π).trans
    calc
      _ ≤ 4 * ticketMean D B literal rat U + 100 *
          ((Fintype.card (Root r hr) : ℝ) * (lossConstant (r := r) (hr := hr) *
            ticketMean D B literal rat U)) := add_le_add (le_refl _) hscale
      _ = _ := by ring
  · rw [roundDistance_sq_eq]
    change labelCost D U π qₘ jₘ ≤ _
    have hSingle :
        (D.law qₘ jₘ).toReal * labelCost D U π qₘ jₘ ≤
        bitRealExpect (D.law qₘ) (labelCost D U π qₘ) := by
      unfold bitRealExpect
      exact Finset.single_le_sum
        (f := fun j => (D.law qₘ j).toReal * labelCost D U π qₘ j)
        (fun j _ => mul_nonneg (by positivity) (hsSq_nonneg _)) (Finset.mem_univ jₘ)
    have hQuarter := mul_le_mul_of_nonneg_right hMarkerMass
      (hsSq_nonneg ((U (.inl (.inr ⟨qₘ,jₘ⟩))).val -
        (π qₘ (Multiplicative.ofAdd (codeVector D qₘ jₘ))).val))
    have hh := hSingle.trans (h qₘ)
    change (1/4:ℝ) * labelCost D U π qₘ jₘ ≤
      ((D.law qₘ) jₘ).toReal * labelCost D U π qₘ jₘ at hQuarter
    linarith only [hQuarter,hh]

end
end HaltingLCS.NativeQuadraticAnalytic

#print axioms HaltingLCS.NativeQuadraticAnalytic.jointTicketWeight_total
#print axioms HaltingLCS.NativeQuadraticAnalytic.pair_stability
#print axioms HaltingLCS.NativeQuadraticAnalytic.round_roots
