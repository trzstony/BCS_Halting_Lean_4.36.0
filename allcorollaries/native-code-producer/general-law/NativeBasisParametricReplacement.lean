import NativeBasisParametricCodeStability
import ActualReplacement

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000
set_option maxRecDepth 3200
open scoped BigOperators Matrix.Norms.Frobenius

/-! Basis-compatible replacement after rounding the additive code.
The only registry-specific hypothesis is the occurrence allocation bound;
no equality with the old concrete basis-indexed sample law is used. -/
namespace HaltingLCS.NativeBasisParametricJoint

open Matrix
open Papers.LowTotalDegree.BCSHalting HaltingGroupWitness CVY
open CVYBase (Binary hsSq hsSq_nonneg)
open CVYFullRelatorAveraging (occurrences)
open SlofstraSixRows (hsDistance)
open CVY.Weighted
open HaltingLCS.NativeBasisParametricFive
open HaltingLCS.LiteralTests (Root distance_sq_eq joined_mean_eq)

noncomputable section
variable {T : Wang.TileSet} {r : ℕ} {hr : 4 < r}
variable (R : PairRegistry T r hr) (B : Bases T)
variable (hR : ∀ q, HasRationalMass (R.law q))
variable (literal : Trial B r hr → Word (PublicName R))
variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]

local instance : DecidableEq (PublicName R) := Classical.decEq _

def tableAssignment (U : JointName R → unitary (Matrix D D ℂ)) (g : HaltingLCSExtendTable.Table r) :=
  U (.inl (.inl g))

def replacePublic (U : JointName R → unitary (Matrix D D ℂ))
    (π : Root r hr → Multiplicative (Binary R.codeDim) →* unitary (Matrix D D ℂ)) :
    PublicName R → unitary (Matrix D D ℂ)
  | .inl g => tableAssignment R U g
  | .inr ⟨q,j⟩ => π q (Multiplicative.ofAdd (codeVector R q j))

def labelCost (U : JointName R → unitary (Matrix D D ℂ))
    (π : Root r hr → Multiplicative (Binary R.codeDim) →* unitary (Matrix D D ℂ))
    (q : Root r hr) : Fin (R.width q) → ℝ :=
  fun j => hsSq ((U (.inl (.inr ⟨q,j⟩))).val -
    (π q (Multiplicative.ofAdd (codeVector R q j))).val)

def publicLoad (p : PublicName R) : ℝ :=
  ∑ s : Trial B r hr, (weight B r hr s : ℝ) * (occurrences p (literal s) : ℝ)

def allocation : PublicName R → ℝ
  | .inl g => publicLoad R B literal (.inl g) / 10
  | .inr ⟨q,j⟩ => (R.law q j).toReal

theorem public_decoded_eq (U : JointName R → unitary (Matrix D D ℂ))
    (π : Root r hr → Multiplicative (Binary R.codeDim) →* unitary (Matrix D D ℂ)) :
    HaltingLCS.NativeBasisParametricAnalytic.decodedName T r hr (tableAssignment R U)
      (analysisRepr R π) ∘ publicInterpret R = replacePublic R U π := by
  funext p
  rcases p with g | ⟨q,j⟩
  · rfl
  · change HaltingLCS.NativeBasisParametricAnalytic.decodedName T r hr (tableAssignment R U)
      (analysisRepr R π) (.root q.val.1 q.val.2 q.property (R.label q j).val) = _
    rw [HaltingLCS.NativeBasisParametricAnalytic.decodedName_root, analysisRepr_value]
    rfl

theorem parametric_rootMean_eq (U : JointName R → unitary (Matrix D D ℂ))
    (π : Root r hr → Multiplicative (Binary R.codeDim) →* unitary (Matrix D D ℂ))
    (hLit : ∀ a, rename (publicInterpret R) (literal a) = word B r hr a) :
    HaltingLCS.NativeBasisParametricAnalytic.rootMean T r hr (tableAssignment R U)
      (analysisRepr R π) B = ∑ a : Trial B r hr, (weight B r hr a : ℝ) *
         hsDistance (value (replacePublic R U π) (literal a)) 1 ^ 2 := by
  unfold HaltingLCS.NativeBasisParametricAnalytic.rootMean HaltingLCS.NativeBasisParametricAnalytic.rootDefect
  apply Finset.sum_congr rfl
  intro a _
  rw [← hLit a, value_rename_joint, public_decoded_eq]

theorem default_marker_eq (marks : Finset (Fin T.length))
    (π : Root r hr → Multiplicative (Binary R.codeDim) →* unitary (Matrix D D ℂ))
    (j : Fin (R.width (HaltingLCS.LiteralTests.markerPair r hr)))
    (hj : R.label (HaltingLCS.LiteralTests.markerPair r hr) j =
      HaltingLCS.LiteralTests.firstInclude T (HaltingLCS.DetectingSupport.literalMarker marks)) :
    HaltingLCS.LiteralTests.replacedMarker T r hr marks (analysisRepr R π) =
      π (HaltingLCS.LiteralTests.markerPair r hr)
        (Multiplicative.ofAdd (codeVector R (HaltingLCS.LiteralTests.markerPair r hr) j)) := by
  let q := HaltingLCS.LiteralTests.markerPair r hr
  change HaltingLCS.LiteralTests.rootValue T r hr (analysisRepr R π) q
    (HaltingLCS.LiteralTests.firstInclude T (HaltingLCS.DetectingSupport.literalMarker marks)) = _
  rw [← hj, analysisRepr_value]
  rfl

theorem literal_part_le (c : Word (JointName R) → ℝ) (hc : ∀ w, 0 ≤ c w) :
    (∑ a : Trial B r hr, (weight B r hr a : ℝ) * c (jointWord R B literal (.inl a))) ≤
      2 * ∑ a : JointTicket R B, (jointWeight R B hR a : ℝ) * c (jointWord R B literal a) := by
  change _ ≤ 2 * ∑ a, (HaltingLCS.LiteralTests.joinedWeight (weight B r hr)
    (additiveWeight R hR) a : ℝ) * c (jointWord R B literal a)
  rw [joined_mean_eq]
  have hn : 0 ≤ (∑ p : Root r hr, ∑ a,
    (additiveWeight R hR p a : ℝ) * c (jointWord R B literal (.inr ⟨p,a⟩))) /
    (2 * Fintype.card (Root r hr)) := by
    apply div_nonneg _ (by positivity)
    exact Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun a _ =>
      mul_nonneg (by exact_mod_cast (additiveWeight_pos R hR p a).le) (hc _)
  linarith only [hn]

theorem parametric_replacement
    (U : JointName R → unitary (Matrix D D ℂ))
    (π : Root r hr → Multiplicative (Binary R.codeDim) →* unitary (Matrix D D ℂ))
    (hLit : ∀ a, rename (publicInterpret R) (literal a) = word B r hr a)
    (hLoad : ∀ q j, publicLoad R B literal (.inr ⟨q,j⟩) ≤ 10 * (R.law q j).toReal) :
    HaltingLCS.NativeBasisParametricAnalytic.rootMean T r hr (tableAssignment R U)
      (analysisRepr R π) B ≤
      4 * jointMean R B hR literal U + 100 * ∑ q, bitRealExpect (R.law q) (labelCost R U π q) := by
  rw [parametric_rootMean_eq R B literal U π hLit]
  let u : PublicName R → unitary (Matrix D D ℂ) := U ∘ Sum.inl
  let v := replacePublic R U π
  let μ := allocation R B literal
  let ω := fun s : Trial B r hr => (weight B r hr s : ℝ)
  have hDom (p : PublicName R) :
      (∑ s, ω s * (occurrences p (literal s) : ℝ)) ≤ 2 * (5 : ℕ) * μ p := by
    rcases p with g | ⟨q,j⟩
    · change publicLoad R B literal (.inl g) ≤ 2 * (5 : ℕ) * (publicLoad R B literal (.inl g) / 10)
      norm_num
      ring_nf
      rfl
    · norm_num
      exact hLoad q j
  have hlen (s : Trial B r hr) : (literal s).length ≤ 5 := by
    have h := congrArg List.length (hLit s)
    simp only [rename, List.length_map] at h
    rw [h]
    exact word_length B r hr s
  have h := HaltingLCSOccurrenceReplacement.mean_replacement u v literal ω μ
    (fun s => Rat.cast_nonneg.mpr (weight_pos B r hr s).le) 5 hlen hDom
  have hmean : (∑ s, ω s * hsDistance (value u (literal s)) 1 ^ 2) ≤ 2 * jointMean R B hR literal U := by
    rw [jointMean_eq]
    refine (le_of_eq ?_).trans (literal_part_le R B hR literal (wordDefect R U) (fun _ => hsSq_nonneg _))
    apply Finset.sum_congr rfl
    intro s _
    rw [distance_sq_eq]
    unfold wordDefect
    change ω s * hsSq ((value u (literal s)).val - 1) =
      ω s * hsSq ((value U (rename Sum.inl (literal s))).val - 1)
    rw [value_rename_joint]
  have hcost : (∑ p, μ p * hsDistance (u p) (v p) ^ 2) =
      ∑ q, bitRealExpect (R.law q) (labelCost R U π q) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sigma]
    have hz (g : HaltingLCSExtendTable.Table r) : μ (.inl g) * hsDistance (u (.inl g)) (v (.inl g)) ^ 2 = 0 := by
      rw [distance_sq_eq]
      change μ (.inl g) * hsSq ((U (.inl (.inl g))).val - (U (.inl (.inl g))).val) = _
      simp [hsSq]
    simp only [hz, Finset.sum_const_zero, zero_add]
    apply Finset.sum_congr rfl
    intro q _
    unfold bitRealExpect labelCost
    apply Finset.sum_congr rfl
    intro j _
    rw [distance_sq_eq]
    rfl
  change (∑ s, ω s * hsDistance (value v (literal s)) 1 ^ 2) ≤
    2 * (∑ s, ω s * hsDistance (value u (literal s)) 1 ^ 2) +
      4 * (5 : ℕ)^2 * (∑ p, μ p * hsDistance (u p) (v p) ^ 2) at h
  rw [hcost] at h
  norm_num at h
  change (∑ s, ω s * hsDistance (value v (literal s)) 1 ^ 2) ≤
    4 * jointMean R B hR literal U + 100 * ∑ q, bitRealExpect (R.law q) (labelCost R U π q)
  linarith only [h, hmean]


end
end HaltingLCS.NativeBasisParametricJoint

#print axioms HaltingLCS.NativeBasisParametricJoint.parametric_rootMean_eq
#print axioms HaltingLCS.NativeBasisParametricJoint.parametric_replacement
#print axioms HaltingLCS.NativeBasisParametricJoint.default_marker_eq
