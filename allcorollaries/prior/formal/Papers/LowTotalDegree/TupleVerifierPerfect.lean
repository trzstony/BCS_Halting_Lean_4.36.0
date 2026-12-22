module

public import Papers.LowTotalDegree.TupleVerifierWitness
public import Papers.LowTotalDegree.TupleVerifierBudgets
import Mathlib.Tactic

/-! Perfect completeness for the actual verifier questions. Choose one certificate
per accepting pair, with the first two arrays always retaining their player's
original answer even on zero-weight nonaccepting pairs. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset Matrix MvPolynomial EndToEnd StrategyMatrix Cslib.Quantum
open scoped ComplexOrder

variable {F U X Y A B H : Type} [Field F] [Fintype F] [DecidableEq F]
  [Fintype A] [Fintype B] [Fintype H] [DecidableEq H] {h d s : ℕ}

local notation "Pt" => (Fin h → F)
local notation "Sym" => (AnswerIndex h → F)
local notation "Poly" => MvPolynomial (Fin h) F

noncomputable def defaultArrays (L : FiveLayout (Fin h))
    (f₁ : (Fin (L.width 0) → Bool) → Bool) (f₂ : (Fin (L.width 1) → Bool) → Bool) :
    L.Arrays := by
  intro i
  by_cases hi : i = 0
  · subst i
    exact f₁
  · by_cases hj : i = 1
    · subst i
      exact f₂
    · exact fun _ => false

@[simp] theorem defaultArrays_left (L : FiveLayout (Fin h)) (f₁ f₂) :
    defaultArrays L f₁ f₂ 0 = f₁ := by simp [defaultArrays]

@[simp] theorem defaultArrays_right (L : FiveLayout (Fin h)) (f₁ f₂) :
    defaultArrays L f₁ f₂ 1 = f₂ := by simp [defaultArrays, show (1 : Fin 5) ≠ 0 by decide]

noncomputable def witnessAlice (L : FiveLayout (Fin h)) (a : L.Arrays) (c : Fin h → Poly)
    (x : FiveQuestion L U X Y F) : FiveAnswer F h d :=
  match x with
  | .line _ v r => witnessLine L a c r v
  | .left _ y => witnessPrediction L a 0 y
  | .right _ y => witnessPrediction L a 1 y
  | .auxiliary i _ y => witnessPrediction L a i y
  | .dummy _ => .dummy

omit [Fintype F] in
private theorem fiveAliceQuestion_dummy (L : FiveLayout (Fin h)) (L₁ : U → X) (L₂ : U → Y)
    (u : U) (z v : Pt) (t : Fin 8) (ht : 5 < t.val) :
    fiveAliceQuestion L L₁ L₂ u z v t = AliceView.dummy t := by
  have h0 : t ≠ 0 := by
    intro e
    rw [e] at ht
    exact (by decide : ¬5 < (0 : Fin 8).val) ht
  simp [fiveAliceQuestion, h0, Nat.not_le.mpr ht]

private theorem tag_is_prediction {t : Fin 8} (h0 : t ≠ 0) (h5 : t.val ≤ 5) :
    ∃ i, predictionTag i = t := by
  have hn : t.val ≠ 0 := fun h => h0 (Fin.ext h)
  refine ⟨⟨t.val - 1, by omega⟩, Fin.ext ?_⟩
  change t.val - 1 + 1 = t.val
  omega

omit [Fintype F] [DecidableEq F] in
private theorem witness_predictionView (L : FiveLayout (Fin h)) (L₁ : U → X) (L₂ : U → Y)
    (a : L.Arrays) (c : Fin h → Poly) (i : Fin 5) (u : U) (y : Fin (L.width i) → F) :
    witnessAlice (d := d) L a c (predictionView L₁ L₂ i u y) = witnessPrediction L a i y := by
  by_cases h0 : i = 0
  · subst i
    simp [witnessAlice]
  · by_cases h1 : i = 1
    · subst i
      simp [witnessAlice]
    · simp [predictionView, h0, h1, witnessAlice]

omit [Fintype F] in
private theorem certificate_passes_every_draw (L : FiveLayout (Fin h))
    (G : U → CircuitCheck (Fin h) s)
    (L₁ : U → X) (L₂ : U → Y) (u : U) (a : L.Arrays) (c : Fin h → Poly)
    (hw : ∀ i, L.width i ≤ d) (hc : ∀ j, (c j).totalDegree ≤ d)
    (hid : L.identityLeft (G u) (L.encodeArray a) = certificateRight c) (z v : Pt) (t : Fin 8) :
    fiveAccept (d := d) L G u z v t (witnessAlice L a c (fiveAliceQuestion L L₁ L₂ u z v t))
      (witnessBob L a c z) := by
  refine ⟨witness_identityAt L (G u) a c hid z, ?_⟩
  by_cases hz : t = 0
  · subst t
    by_cases hv : v = 0
    · subst v
      rw [fiveAliceQuestion_line_zero]
      simp [witnessAlice, witnessLine, fiveComparison]
    · rw [fiveAliceQuestion_line L L₁ L₂ u z v hv]
      simpa only [dite_eq_right hv, witnessAlice] using witness_line_comparison L a c hw hc z v
  · by_cases hp : t.val ≤ 5
    · obtain ⟨i, rfl⟩ := tag_is_prediction hz hp
      rw [fiveAliceQuestion_prediction, witness_predictionView]
      exact witness_prediction_comparison (d := d) L a c z v i
    · have hh : 5 < t.val := by omega
      rw [fiveAliceQuestion_dummy L L₁ L₂ u z v t hh]
      exact witness_dummy_comparison L a c z v t hh

open scoped Classical in
private theorem copy_consistent_pair {G : Type} [Fintype G] (ψ : EuclideanSpace ℂ (H × H))
    (P : POVM G H) (hP : IsProjPOVM P) (hC : ∀ g, CopyConsistent (coeff ψ) (P.effect g))
    (a b : G) :
    (P.kronecker P).prob ψ (a, b) =
      if a = b then ((coeff ψ)ᴴ * (P.effect a * coeff ψ)).trace.re else 0 := by
  classical
  rw [prob_trace, Matrix.mul_assoc (P.effect a) (coeff ψ), ← hC b,
    ← Matrix.mul_assoc (P.effect a) (P.effect b)]
  by_cases he : a = b
  · subst b
    simp [hP a]
  · have horth := Round.orth_of_sum_one
      (fun g => ⟨(P.posSemidef g).isHermitian.eq, hP g⟩) P.sum_effect
    simp [he, horth a b he]

private theorem const_readout {G T : Type} [Fintype G] [Fintype T] [DecidableEq T]
    (P : POVM G H) (t : T) : mapOutcome (fun _ => t) P = POVM.const t := by
  apply POVM.ext
  intro a
  by_cases h : t = a <;> simp [h, POVM.const, P.sum_effect, eq_comm]

/-- The actual questions have a perfect projective strategy on the original pure
state, with state-dependent consistency and commutation on every supported
question pair. The hypothesis `hPerfect` is the zero-loss property of `W` at
each uniform seed. -/
theorem five_verifier_perfect_completeness
    (ψ : EuclideanSpace ℂ (H × H)) (L : FiveLayout (Fin h)) (G : U → CircuitCheck (Fin h) s)
    (L₁ : U → X) (L₂ : U → Y) (M₀ : X → POVM A H) (N₀ : Y → POVM B H)
    (hM₀ : ∀ x, IsProjPOVM (M₀ x)) (hN₀ : ∀ y, IsProjPOVM (N₀ y))
    (hC₁ : ∀ x a, CopyConsistent (coeff ψ) ((M₀ x).effect a))
    (hC₂ : ∀ y b, CopyConsistent (coeff ψ) ((N₀ y).effect b))
    (hComm : ∀ u a b, Commute ((M₀ (L₁ u)).effect a) ((N₀ (L₂ u)).effect b))
    (accept : U → A → B → Prop)
    (hPerfect : ∀ u a b, ¬accept u a b →
      ((M₀ (L₁ u)).kronecker (N₀ (L₂ u))).prob ψ (a, b) = 0)
    (enc₁ : A → (Fin (L.width 0) → Bool) → Bool)
    (enc₂ : B → (Fin (L.width 1) → Bool) → Bool)
    (hExtend : ∀ u a b, accept u a b →
      ∃ w : L.Arrays, L.satisfies (G u) w ∧ w 0 = enc₁ a ∧ w 1 = enc₂ b)
    (hwidth : ∀ i, 1 ≤ L.width i) (hd : 3 * s + 1 + ∑ i, L.width i ≤ d) :
    ∃ (M : FiveQuestion L U X Y F → POVM (FiveAnswer F h d) H) (N : U → Pt → POVM Sym H),
      (∀ q, IsProjPOVM (M q)) ∧ (∀ u z, IsProjPOVM (N u z)) ∧
      (∀ u z v t a b,
        let q := fiveAliceQuestion L L₁ L₂ u z v t
        CopyConsistent (coeff ψ) ((M q).effect a) ∧
        CopyConsistent (coeff ψ) ((N u z).effect b) ∧
        Commute ((M q).effect a) ((N u z).effect b)) ∧
      ∀ u z v t, pr ψ (M (fiveAliceQuestion L L₁ L₂ u z v t)) (N u z)
        (fun a b => ¬fiveAccept L G u z v t a b) = 0 := by
  classical
  have hw (i : Fin 5) : L.width i ≤ d := by
    have hs : L.width i ≤ ∑ j, L.width j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (L.width j)) (Finset.mem_univ i)
    omega
  have hWitness (u : U) (ab : A × B) :
      ∃ (w : L.Arrays) (c : Fin h → Poly), w 0 = enc₁ ab.1 ∧ w 1 = enc₂ ab.2 ∧
        (accept u ab.1 ab.2 → (∀ j, (c j).totalDegree ≤ d) ∧
          L.identityLeft (G u) (L.encodeArray w) = certificateRight c) := by
    by_cases ha : accept u ab.1 ab.2
    · obtain ⟨w, hs, he₁, he₂⟩ := hExtend u ab.1 ab.2 ha
      obtain ⟨c, hc, hid⟩ := L.acceptance_certificate (F := F) (G u) w hs hwidth hd
      exact ⟨w, c, he₁, he₂, fun _ => ⟨hc, hid⟩⟩
    · exact ⟨defaultArrays L (enc₁ ab.1) (enc₂ ab.2), fun _ => 0, by simp, by simp,
        fun h => (ha h).elim⟩
  choose w c he₁ he₂ hvalid using hWitness
  let J := fun u => commutingJoint (M₀ (L₁ u)) (N₀ (L₂ u)) (hM₀ (L₁ u)) (hComm u)
  have hJ (u : U) : IsProjPOVM (J u) :=
    commutingJoint_projective _ _ (hM₀ _) (hN₀ _) (hComm u)
  have hJC (u : U) (g : A × B) : CopyConsistent (coeff ψ) ((J u).effect g) :=
    commutingJoint_consistent _ _ _ (hM₀ _) (hComm u) (hC₁ _) (hC₂ _) g
  let M : FiveQuestion L U X Y F → POVM (FiveAnswer F h d) H := fun q =>
    match q with
    | .line u _ _ => mapOutcome (fun ab => witnessAlice L (w u ab) (c u ab) q) (J u)
    | .left x y => mapOutcome (fun a => witnessPrediction L
        (defaultArrays L (enc₁ a) (fun _ => false)) 0 y) (M₀ x)
    | .right y z => mapOutcome (fun b => witnessPrediction L
        (defaultArrays L (fun _ => false) (enc₂ b)) 1 z) (N₀ y)
    | .auxiliary _ u _ => mapOutcome (fun ab => witnessAlice L (w u ab) (c u ab) q) (J u)
    | .dummy _ => POVM.const .dummy
  let N := fun u z => mapOutcome (fun ab => witnessBob L (w u ab) (c u ab) z) (J u)
  have hRead (u : U) (z v : Pt) (t : Fin 8) :
      M (fiveAliceQuestion L L₁ L₂ u z v t) = mapOutcome (fun ab =>
        witnessAlice L (w u ab) (c u ab) (fiveAliceQuestion L L₁ L₂ u z v t)) (J u) := by
    by_cases ht : t = 0
    · subst t
      by_cases hv : v = 0
      · subst v
        rw [fiveAliceQuestion_line_zero]
      · rw [fiveAliceQuestion_line L L₁ L₂ u z v hv]
    · by_cases hp : t.val ≤ 5
      · obtain ⟨i, rfl⟩ := tag_is_prediction ht hp
        rw [fiveAliceQuestion_prediction]
        by_cases h0 : i = 0
        · subst i
          rw [predictionView_left]
          change mapOutcome _ (M₀ (L₁ u)) = _
          rw [← commutingJoint_left_readout _ _ (hM₀ (L₁ u)) (hComm u)]
          congr 1
          funext ab
          simp [witnessAlice, witnessPrediction, he₁, Function.comp_apply]
        · by_cases h1 : i = 1
          · subst i
            rw [predictionView_right]
            change mapOutcome _ (N₀ (L₂ u)) = _
            rw [← commutingJoint_right_readout _ _ (hM₀ (L₁ u)) (hComm u)]
            congr 1
            funext ab
            simp [witnessAlice, witnessPrediction, he₂, Function.comp_apply]
          · rw [predictionView_auxiliary _ _ h0 h1]
      · have hlt : 5 < t.val := by omega
        rw [fiveAliceQuestion_dummy L L₁ L₂ u z v t hlt]
        exact (const_readout (J u) _).symm
  refine ⟨M, N, ?_, fun u _ => mapOutcome_isProj _ _ (hJ u), ?_, ?_⟩
  · intro x
    cases x with
    | line u _ _ => exact mapOutcome_isProj _ _ (hJ u)
    | left x _ => exact mapOutcome_isProj _ _ (hM₀ x)
    | right y _ => exact mapOutcome_isProj _ _ (hN₀ y)
    | auxiliary _ u _ => exact mapOutcome_isProj _ _ (hJ u)
    | dummy t => intro a; by_cases ha : a = FiveAnswer.dummy <;> simp [M, POVM.const, ha]
  · intro u z v t a b
    dsimp only
    rw [hRead]
    have hl := consistent_commuting_readouts _ (J u) (hJ u) (hJC u)
      (fun ab => witnessAlice L (w u ab) (c u ab) (fiveAliceQuestion L L₁ L₂ u z v t))
      (fun ab => witnessBob L (w u ab) (c u ab) z) a b
    have hr := consistent_commuting_readouts _ (J u) (hJ u) (hJC u)
      (fun ab => witnessBob L (w u ab) (c u ab) z)
      (fun ab => witnessAlice L (w u ab) (c u ab) (fiveAliceQuestion L L₁ L₂ u z v t)) b a
    exact ⟨hl.1, hr.1, hl.2⟩
  · intro u z v t
    rw [hRead]
    dsimp only [N]
    rw [pr_mapOutcome]
    unfold EndToEnd.pr
    refine sum_eq_zero fun ab _ => sum_eq_zero fun ab' _ => ?_
    rw [copy_consistent_pair ψ (J u) (hJ u) (hJC u)]
    by_cases he : ab = ab'
    · subst ab'
      by_cases ha : accept u ab.1 ab.2
      · obtain ⟨hc, hid⟩ := hvalid u ab ha
        exact ite_eq_right (not_not.mpr (certificate_passes_every_draw L G L₁ L₂ u
          (w u ab) (c u ab) hw hc hid z v t))
      · have hf := commutingJoint_outcome_probability ψ (M₀ (L₁ u)) (N₀ (L₂ u))
          (hM₀ (L₁ u)) (hComm u) (hC₂ (L₂ u)) ab.1 ab.2
        change _ = ((coeff ψ)ᴴ * ((J u).effect ab * coeff ψ)).trace.re at hf
        rw [ite_eq_left (rfl : ab = ab), ← hf, hPerfect u ab.1 ab.2 ha]
        split_ifs <;> rfl
    · rw [ite_eq_right he]
      split_ifs <;> rfl

end Papers.LowTotalDegree.Tuple
