import PublicOccurrence
import ActualCodeStability

set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped BigOperators Matrix.Norms.Frobenius

namespace HaltingLCS.LiteralTests
open Matrix Papers.LowTotalDegree.BCSHalting HaltingGroupWitness HaltingLCSExtendTable
open CVYFullCornerWord (signedUnitary)
open CVYFullRelatorAveraging (occurrences)
open SlofstraSixRows (hsDistance)
open CVYBase (Binary hsSq hsSq_nonneg)
open CVY

noncomputable section
variable (T : Wang.TileSet) (r : ℕ) (hr : 4 < r) (mark : Finset (Fin T.length))
variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]

abbrev PN := PublicName (ExactRegistry T r hr mark)
local instance : DecidableEq (PN T r hr mark) := Classical.decEq _

def replacePublic (U : JN T r hr mark → unitary (Matrix D D ℂ))
    (π : Root r hr → Multiplicative (Binary (Dim T)) →* unitary (Matrix D D ℂ)) :
    PN T r hr mark → unitary (Matrix D D ℂ)
  | .inl g => U (.inl (.inl g))
  | .inr ⟨q,j⟩ => π q (Multiplicative.ofAdd (codeVector (ExactRegistry T r hr mark) q j))

def labelCost (U : JN T r hr mark → unitary (Matrix D D ℂ))
    (π : Root r hr → Multiplicative (Binary (Dim T)) →* unitary (Matrix D D ℂ))
    (q : Root r hr) : Fin ((ExactRegistry T r hr mark).width q) → ℝ :=
  fun j => hsSq ((U (.inl (.inr ⟨q,j⟩))).val -
    (π q (Multiplicative.ofAdd (codeVector (ExactRegistry T r hr mark) q j))).val)

omit [Nonempty D] in
theorem distance_sq_eq (u v : unitary (Matrix D D ℂ)) :
    hsDistance u v ^ 2 = hsSq (u.val - v.val) := by
  unfold hsDistance hsSq
  rw [div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ Fintype.card D)]

def publicLoad (p : PN T r hr mark) : ℝ :=
  ∑ s : ActualSeed T r hr, (seedWeight r hr _ _ _ s : ℝ) *
    (occurrences p (actualLiteral T r hr mark s) : ℝ)

def publicAllocation : PN T r hr mark → ℝ
  | .inl b => publicLoad T r hr mark (.inl b) / 10
  | .inr ⟨q,j⟩ => (registryPMF T r hr mark q j).toReal

theorem actual_load_bound (p : PN T r hr mark) :
    publicLoad T r hr mark p ≤ 10 * publicAllocation T r hr mark p := by
  rcases p with b | ⟨q,j⟩
  · change _ ≤ 10 * (publicLoad T r hr mark (.inl b) / 10)
    ring_nf
    rfl
  · let a := registryIndex T r hr mark q j
    have haddr : publicRoot T r hr mark q a = .inr ⟨q,j⟩ :=
      congrArg (fun j : Fin ((ExactRegistry T r hr mark).width q) =>
        (Sum.inr ⟨q,j⟩ : PN T r hr mark)) ((registryIndex T r hr mark q).symm_apply_apply j)
    have he : publicLoad T r hr mark (.inr ⟨q,j⟩) = (actualOccurrenceMass T r hr mark q a : ℝ) := by
      rw [← haddr]
      unfold publicLoad actualOccurrenceMass
      simp only [actual_occurrence_count, Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast]
    change _ ≤ 10 * (registryPMF T r hr mark q j).toReal
    have hm : (registryPMF T r hr mark q j).toReal = (actualLabelLaw T r hr mark q a : ℝ) :=
      (congrArg ENNReal.toReal (registryPMF_mass T r hr mark q j)).trans
        (ENNReal.toReal_ofReal (by exact_mod_cast (actualLabelLaw_pos T r hr mark q a).le))
    rw [he, hm]
    exact_mod_cast actualLabelLaw_load T r hr mark q a

omit [Nonempty D] in
theorem actual_five_replacement
    (U : JN T r hr mark → unitary (Matrix D D ℂ))
    (π : Root r hr → Multiplicative (Binary (Dim T)) →* unitary (Matrix D D ℂ)) :
    (∑ s : ActualSeed T r hr, (seedWeight r hr _ _ _ s : ℝ) *
      hsDistance (value (replacePublic T r hr mark U π) (actualLiteral T r hr mark s)) 1 ^ 2) ≤
    4 * jointMean T r hr mark U + 100 * ∑ q,
      bitRealExpect ((ExactRegistry T r hr mark).law q) (labelCost T r hr mark U π q) := by
  let S := ExactRegistry T r hr mark
  let u : PN T r hr mark → unitary (Matrix D D ℂ) := U ∘ Sum.inl
  let v := replacePublic T r hr mark U π
  let μ := publicAllocation T r hr mark
  let ω := fun s : ActualSeed T r hr => (seedWeight r hr _ _ _ s : ℝ)
  have hDom (p : PN T r hr mark) :
      (∑ s, ω s * (occurrences p (actualLiteral T r hr mark s) : ℝ)) ≤ 2 * (5 : ℕ) * μ p := by
    norm_num
    exact actual_load_bound T r hr mark p
  have hlen (s : ActualSeed T r hr) : (actualLiteral T r hr mark s).length ≤ 5 := by
    have h := congrArg List.length (actualLiteral_interpret T r hr mark s)
    rw [rename, List.length_map] at h
    rw [h]
    exact actualWords_length T r hr s.1 s.2
  have h := HaltingLCSOccurrenceReplacement.mean_replacement u v (actualLiteral T r hr mark) ω μ
    (fun s => Rat.cast_nonneg.mpr (seedWeight_pos r hr _ _ _ s).le) 5 hlen hDom
  have hmean : (∑ s, ω s * hsDistance (value u (actualLiteral T r hr mark s)) 1 ^ 2) ≤
      2 * jointMean T r hr mark U := by
    have hb := actual_five_defect_le T r hr mark (wordDefect T r hr mark U) (fun _ => hsSq_nonneg _)
    refine le_trans (le_of_eq ?_) hb
    apply Finset.sum_congr rfl
    intro s _
    rw [distance_sq_eq]
    unfold wordDefect
    change ω s * hsSq ((value u (actualLiteral T r hr mark s)).val - 1) =
      ω s * hsSq ((value U (rename Sum.inl (actualLiteral T r hr mark s))).val - 1)
    rw [value_rename_joint]
  have hcost : (∑ p, μ p * hsDistance (u p) (v p) ^ 2) =
      ∑ q, bitRealExpect (S.law q) (labelCost T r hr mark U π q) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sigma]
    have hz (g : Table r) : μ (.inl g) * hsDistance (u (.inl g)) (v (.inl g)) ^ 2 = 0 := by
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
  change (∑ s, ω s * hsDistance (value v (actualLiteral T r hr mark s)) 1 ^ 2) ≤
    2 * (∑ s, ω s * hsDistance (value u (actualLiteral T r hr mark s)) 1 ^ 2) +
      4 * (5 : ℕ)^2 * (∑ p, μ p * hsDistance (u p) (v p) ^ 2) at h
  rw [hcost] at h
  change (∑ s, ω s * hsDistance (value v (actualLiteral T r hr mark s)) 1 ^ 2) ≤
    4 * jointMean T r hr mark U + 100 * ∑ q,
      bitRealExpect (S.law q) (labelCost T r hr mark U π q)
  norm_num at h
  linarith only [h, hmean]

end
end HaltingLCS.LiteralTests

#print axioms HaltingLCS.LiteralTests.actual_load_bound
#print axioms HaltingLCS.LiteralTests.actual_five_replacement
