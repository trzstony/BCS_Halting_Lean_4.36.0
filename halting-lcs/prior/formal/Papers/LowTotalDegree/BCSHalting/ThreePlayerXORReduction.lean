module

public import Papers.LowTotalDegree.BCSHalting.ThreePlayerXORRepetition
public import Papers.LowTotalDegree.BCSHalting.ThreePlayerBellThresholds
import Mathlib.Tactic

/-! Endpoints of the XOR/Bell transfer that do not assume an NP-hardness
theorem for a particular source encoding. In the yes case the actual local
coordinate readers win with probability at least 1-ε. In the no case the
repeated projection gap is the only analytic input. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.ThreePlayerXORReduction

open Matrix QuantumParallelRepetition ComparisonOperatorCauchy Cslib.BitString
open ThreePlayerXORFolded ThreePlayerXORNormalize ThreePlayerXORSoundness
open ThreePlayerXORRepetition
open Finset hiding expect
open scoped Kronecker

variable {X Y A B n m k : Type}
  [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype n] [Fintype m] [Fintype k]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]

/-- Actual deterministic local coordinate readers. Alice and Charlie read
the coordinate chosen from x, and Bob's choice depends only on y. -/
noncomputable def localCoordinateCorr (a : X → A) (b : Y → B) {a₀ : A} {b₀ : B}
    (q : Displayed (X × Y) a₀ b₀) : ℝ :=
  signVal (q.2.1.val (a q.1.1)) * signVal (q.2.2.1.val (b q.1.2)) *
    signVal (q.2.2.2.val (a q.1.1))

/-- The honest normalized bias is precisely r/Z under a globally satisfying
projection labeling. The compatibility condition is only on sampled edges. -/
theorem local_coordinate_normalized_bias (G : Game X Y A B) (π : X → Y → A → B)
    (a : X → A) (b : Y → B) (a₀ : A) (b₀ : B) (r : ℝ)
    (hlabel : ∀ x y, 0 < G.questionWeight x y → π x y (a x) = b y) :
    let p (e : X × Y) := G.questionWeight e.1 e.2
    let φ (e : X × Y) := π e.1 e.2
    (∑ q, foldedWeight (displayed φ a₀ b₀) (originalWeight p r) (discardedSign φ a₀ b₀) q *
      foldedSign (displayed φ a₀ b₀) (originalWeight p r) (discardedSign φ a₀ b₀) q *
      localCoordinateCorr a b q) = r / normalization p φ a₀ b₀ r := by
  let p (e : X × Y) := G.questionWeight e.1 e.2
  let φ (e : X × Y) := π e.1 e.2
  let α (e : X × Y) := a e.1
  have hp : ∑ e, p e = 1 := by simpa only [p, Fintype.sum_prod_type] using G.weight_normalized
  change (∑ q, foldedWeight (displayed φ a₀ b₀) (originalWeight p r) (discardedSign φ a₀ b₀) q *
      foldedSign (displayed φ a₀ b₀) (originalWeight p r) (discardedSign φ a₀ b₀) q *
      localCoordinateCorr a b q) = _
  rw [foldedBias_eq_div]
  apply congrArg (fun c => c / normalization p φ a₀ b₀ r)
  refine Eq.trans ?_ (coordinate_raw_bias p φ α a₀ b₀ r hp)
  refine sum_congr rfl fun t _ => ?_
  by_cases h : p t.1 = 0
  · simp [originalWeight, h]
  · have hp' : 0 < p t.1 := lt_of_le_of_ne (G.weight_nonneg t.1.1 t.1.2) (fun he => h he.symm)
    have hlabel' := hlabel t.1.1 t.1.2 hp'
    simp only [localCoordinateCorr, coordinateCorr, displayed, φ, α, hlabel']

/-- In the yes case the tested local coordinate strategy has success at
least 1-ε, with any fixed positive noise rate p₀ at most ε. -/
theorem local_coordinate_completeness (G : Game X Y A B) (π : X → Y → A → B)
    (a : X → A) (b : Y → B) (a₀ : A) (b₀ : B) (p₀ ε : ℝ)
    (hp₀ : 0 < p₀) (hε : p₀ ≤ ε) (hr : p₀ < 1 / 2)
    (hlabel : ∀ x y, 0 < G.questionWeight x y → π x y (a x) = b y) :
    let p (e : X × Y) := G.questionWeight e.1 e.2
    let φ (e : X × Y) := π e.1 e.2
    let r := 1 - 2 * p₀
    let bias := ∑ q,
      foldedWeight (displayed φ a₀ b₀) (originalWeight p r) (discardedSign φ a₀ b₀) q *
      foldedSign (displayed φ a₀ b₀) (originalWeight p r) (discardedSign φ a₀ b₀) q *
      localCoordinateCorr a b q
    1 - ε ≤ (1 + bias) / 2 := by
  dsimp only
  rw [local_coordinate_normalized_bias G π a b a₀ b₀ _ hlabel]
  let p (e : X × Y) := G.questionWeight e.1 e.2
  let φ (e : X × Y) := π e.1 e.2
  let r := 1 - 2 * p₀
  let Z := normalization p φ a₀ b₀ r
  have hZ := normalization_bounds p φ a₀ b₀ r (fun e => G.weight_nonneg e.1 e.2)
    (by simpa only [p, Fintype.sum_prod_type] using G.weight_normalized)
    (by dsimp [r]; linarith) (by dsimp [r]; linarith)
  have hp : 0 < r := by dsimp [r]; linarith
  have hle : r ≤ r / Z :=
    (le_div_iff₀ (hp.trans_le hZ.1)).mpr (mul_le_of_le_one_right hp.le hZ.2)
  change 1 - ε ≤ (1 + r / Z) / 2
  dsimp [r] at hle
  linarith

/-- The parameter choice can be baked into a rational finite compiler for
every real admissible ε,η. -/
theorem exists_rational_noise (ε η : ℝ)
    (hε : 0 < ε) (hη : 0 < η) (h : 2 * ε + η < 1) :
    ∃ p : ℚ, 0 < (p : ℝ) ∧ (p : ℝ) ≤ ε ∧ (p : ℝ) < 1 / 2 := by
  obtain ⟨p, hp, hpε⟩ := exists_rat_btwn hε
  exact ⟨p, hp, hpε.le, by linarith⟩

/-- Global sign flip on Alice's observables negates the normalized
correlation, exactly as used for the Bell absolute-value supremum. -/
theorem normalized_flip_left {E : Type} [Fintype E] [DecidableEq E]
    (ρ : DensityMatrix ((n × m) × k)) (p : E → ℝ) (π : E → A → B)
    (a₀ : A) (b₀ : B) (r : ℝ)
    (U : E → Rep a₀ → Matrix n n ℂ) (V : E → Rep b₀ → Matrix m m ℂ)
    (W : E → Rep a₀ → Matrix k k ℂ) :
    normalizedBias ρ p π a₀ b₀ r (fun e f => -U e f) V W =
      -normalizedBias ρ p π a₀ b₀ r U V W := by
  have h (q : Displayed E a₀ b₀) :
      displayedCorrelation ρ (fun e f => -U e f) V W q =
        -displayedCorrelation ρ U V W q := by
    dsimp only [displayedCorrelation]
    rw [← neg_one_smul ℝ (U q.1 q.2.1), Matrix.smul_kronecker, Matrix.smul_kronecker,
      neg_one_smul]
    simp [expect]
  simp only [normalizedBias, h, mul_neg, sum_neg_distrib]

#print axioms local_coordinate_completeness
#print axioms normalized_flip_left

end Papers.LowTotalDegree.BCSHalting.ThreePlayerXORReduction
