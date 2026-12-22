import HaltingLCSLocalCertificateWeighted
import Papers.LowTotalDegree.BCSHalting.HaltingLCSWeightedMarker

/-! Interpret the three concrete symbolic defects on the common
rounded space in the manuscript's original generators. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace HaltingLCS.LocalWeighted

open Finset Papers.LowTotalDegree.BCSHalting
open BaseRestrictionGap LocalCertificates SlofstraSixRows
open HaltingLCSWeightedMarker
open HaltingGroupWitness (Word Letter)

noncomputable section

variable {I R d : Type} [DecidableEq I] [DecidableEq R] [Fintype R]
  [Fintype d] [DecidableEq d]
variable (rels : R → Word I) (W : Word I) (Z : GlobalVar rels W → U d)

def oldZ (v : Letter I) : U d := Z (original rels W v)

def originalU (i : I) : U d :=
  oldZ rels W Z (.inl (i, false)) * oldZ rels W Z (.inl (i, true))

def markerT : U d := Z (markerName rels W LocalMarker.localT)

theorem wordTarget_eval (k : R ⊕ Unit) :
    roundedEval (Z ∘ wordName rels W k) (wordTarget rels W k) =
      HaltingConjugacyWords.eval (oldZ rels W Z) (rewritten rels W k) := by
  letI : DecidableEq (WordVar rels W k) := by
    rcases k with k | b
    · exact localVarDecEq rels W (.inl k)
    · cases b
      exact localVarDecEq rels W (.inr false)
  let X := Z ∘ wordName rels W k
  change roundedEval X (HaltingConjugacyWords.eval
    (gen ∘ LocalWord.publicName (LocalWord.supportedWord (rewritten rels W k)))
    (LocalWord.supportedWord (rewritten rels W k))) = _
  rw [roundedEval_word]
  have he : X ∘ LocalWord.publicName (LocalWord.supportedWord (rewritten rels W k)) =
      oldZ rels W Z ∘ Subtype.val := by
    funext j
    simp [X, Function.comp_apply, oldZ]
  rw [he, LocalWord.eval_map_labels, LocalWord.supportedWord_labels]

theorem hs_relative (A B : U d) : hsDistance (A * B⁻¹) 1 = hsDistance A B := by
  rw [← hsDistance_right B, inv_mul_cancel_right, one_mul]

theorem old_defect_eq (hZ : ∀ v, Z v * Z v = 1) (k : R) :
    systemDefect rels W Z (.inl k) =
      hsDistance (HaltingGroupWitness.value (originalU rels W Z) (rels k)) 1 ^ 2 := by
  change hsDistance (roundedEval (Z ∘ wordName rels W (.inl k)) (wordTarget rels W (.inl k))) 1 ^ 2 = _
  rw [wordTarget_eval]
  exact congrArg (fun u => hsDistance u 1 ^ 2)
    (HaltingGroupWitness.eval_expand _ _ (fun v => hZ (original rels W v)) (fun _ => rfl) (rels k))

theorem marked_defect_eq (hZ : ∀ v, Z v * Z v = 1) :
    let w := HaltingGroupWitness.value (originalU rels W Z) W
    let a := oldZ rels W Z (HaltingGroupWitness.a I)
    let j := oldZ rels W Z (HaltingGroupWitness.j I)
    systemDefect rels W Z (.inr false) = hsDistance j (w * a * w⁻¹ * a⁻¹) ^ 2 := by
  dsimp only
  let w := HaltingGroupWitness.value (originalU rels W Z) W
  let a := oldZ rels W Z (HaltingGroupWitness.a I)
  let j := oldZ rels W Z (HaltingGroupWitness.j I)
  change hsDistance (roundedEval (Z ∘ wordName rels W (.inr ())) (wordTarget rels W (.inr ()))) 1 ^ 2 =
    hsDistance j (w * a * w⁻¹ * a⁻¹) ^ 2
  rw [wordTarget_eval]
  have hSq (v : Letter I) : oldZ rels W Z v * oldZ rels W Z v = 1 := hZ (original rels W v)
  have hj : j⁻¹ = j := inv_eq_of_mul_eq_one_right (hSq _)
  have ha : a⁻¹ = a := inv_eq_of_mul_eq_one_right (hSq _)
  have hup (q : Word I) : HaltingConjugacyWords.eval (oldZ rels W Z) (HaltingGroupWitness.expand q) =
      HaltingGroupWitness.value (originalU rels W Z) q :=
    HaltingGroupWitness.eval_expand _ _ hSq (fun _ => rfl) q
  have happ (l v : List (Letter I)) :
      HaltingConjugacyWords.eval (oldZ rels W Z) (l ++ v) =
        HaltingConjugacyWords.eval (oldZ rels W Z) l *
          HaltingConjugacyWords.eval (oldZ rels W Z) v := by
    simp [HaltingConjugacyWords.eval]
  have hEval : HaltingConjugacyWords.eval (oldZ rels W Z) (rewritten rels W (.inr ())) =
      (w * a * w⁻¹ * a⁻¹) * j⁻¹ := by
    simp only [rewritten, HaltingGroupWitness.markedRelators, happ, hup, HaltingGroupWitness.value_wordInverse,
      HaltingConjugacyWords.eval_cons, HaltingConjugacyWords.eval_nil, mul_one, hj, ha]
    change w * a * w⁻¹ * (a * j) = w * a * w⁻¹ * a * j
    simp only [mul_assoc]
  rw [hEval, hs_relative, hsDistance_symm]

theorem flip_defect_eq :
    let j := oldZ rels W Z (HaltingGroupWitness.j I)
    let t := markerT rels W Z
    systemDefect rels W Z (.inr true) = hsDistance (t * j * t⁻¹) (-j) ^ 2 := by
  dsimp only
  let j := oldZ rels W Z (HaltingGroupWitness.j I)
  let t := markerT rels W Z
  change hsDistance (roundedEval (Z ∘ markerName rels W) markerTarget) 1 ^ 2 =
    hsDistance (t * j * t⁻¹) (-j) ^ 2
  simp only [markerTarget, map_mul, map_inv, roundedEval_gen, roundedEval_marker, Function.comp_apply,
    markerName_public]
  change hsDistance (t * j * t⁻¹ * (j * -1)⁻¹) 1 ^ 2 = _
  rw [hs_relative, mul_neg_one]

variable [Nonempty d]

theorem rounded_rejection_gap (ν : R → ℚ) (hν : ∀ r, 0 < ν r)
    (S : LocalSlots rels W) (hZ : ∀ v, Z v * Z v = 1) (K : ℕ) (hK : 1 ≤ K)
    (hSize : ∀ s, (systemRows rels W s).card ≤ K)
    (hCert : ∀ s, ∃ C : List (BaseNormalClosureCertificate.Letter (F (localVar rels W s))
        (Relator (localVar rels W s) (localRow rels W s))),
        BaseNormalClosureCertificate.eval (relator (localLayout rels W s) (S s)) C =
          systemTarget rels W s ∧ C.length ≤ K)
    (δ η : ℝ) (hδ : 0 < δ)
    (hMean : 1 / 2 ≤ hsDistance (HaltingGroupWitness.value (originalU rels W Z) W) 1 →
      δ ≤ ∑ k, (ν k : ℝ) *
        hsDistance (HaltingGroupWitness.value (originalU rels W Z) (rels k)) 1 ^ 2)
    (hRow : (∑ r, (rowWeightRat rels W ν r : ℝ) * globalRowError rels W S Z r) ≤
      25 * (768 + 12 * Real.sqrt 2) * Real.sqrt η) :
    (min (δ / 2) (1 / 16) / (100 * (768 + 12 * Real.sqrt 2) * (K : ℝ) ^ 3)) ^ 2 < η := by
  let w := HaltingGroupWitness.value (originalU rels W Z) W
  let a := oldZ rels W Z (HaltingGroupWitness.a I)
  let j := oldZ rels W Z (HaltingGroupWitness.j I)
  let t := markerT rels W Z
  let μ := ∑ k, (ν k : ℝ) *
    hsDistance (HaltingGroupWitness.value (originalU rels W Z) (rels k)) 1 ^ 2
  let C := 100 * (768 + 12 * Real.sqrt 2) * (K : ℝ) ^ 3
  have hμ : 0 ≤ μ := Finset.sum_nonneg fun k _ =>
    mul_nonneg (by exact_mod_cast (hν k).le) (sq_nonneg _)
  have hKp : 0 < (K : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hK)
  have hCp : 0 < C := by dsimp [C]; positivity
  have h := combined_certificate_error rels W S Z ν hν hZ K hSize hCert
  simp only [old_defect_eq rels W Z hZ, marked_defect_eq rels W Z hZ, flip_defect_eq rels W Z] at h
  apply forbidden_rejection w a j t δ μ C η hδ hCp hμ hMean
  exact h.trans (calc
    _ ≤ 4 * (K : ℝ) ^ 3 * (25 * (768 + 12 * Real.sqrt 2) * Real.sqrt η) :=
      mul_le_mul_of_nonneg_left hRow (by positivity)
    _ = C * Real.sqrt η := by dsimp [C]; ring)

end
end HaltingLCS.LocalWeighted
