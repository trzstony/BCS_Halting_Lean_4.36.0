module

public import Papers.LowTotalDegree.BCSHalting.ALTFiniteReconstruction
public import Papers.LowTotalDegree.BCSHalting.PrecisionMachineComputability
public import Papers.LowTotalDegree.BCSHalting.PrecisionVerifierEndpoint
public import Papers.LowTotalDegree.BCSHalting.UniversalFiniteTM0
public import Papers.LowTotalDegree.BCSHalting.FiniteRegularWordGap
import Mathlib.Tactic

/-! The actual finite marked presentation, with its computable list of relators,
finite quotient in the halting case, and the strict tracial obstruction otherwise. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.MarkedPresentationEndpoint

open Turing MatrixMachineWitness PrecisionFiniteCompiler PrecisionMachineChecks
open PrecisionFixedVerifier PrecisionMachineComputability PrecisionTupleObstruction
open HaltingGroupWitness (Word value)
open RationalSOSFreeGroupEvaluation (asFree lift_asFree)
open PrimitiveGaussianCodes (RatCode ratValue)
open BaseRestrictionGap (U)
open SlofstraSixRows (hsDistance)
open scoped Matrix.Norms.Frobenius

/-- The exact finite list, interpreted as relators in the ordinary free group. -/
def relatorSet {I : Type} (L : List (Word I)) : Set (FreeGroup I) :=
  {r | ∃ w ∈ L, asFree w = r}

abbrev Presentation {I : Type} (L : List (Word I)) := PresentedGroup (relatorSet L)

def marked {I : Type} (L : List (Word I)) (w : Word I) : Presentation L :=
  PresentedGroup.mk (relatorSet L) (asFree w)

def FiniteQuotient {I : Type} (L : List (Word I)) (w : Word I) : Prop :=
  ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (φ : Presentation L →* Q),
    Function.Surjective φ ∧ φ (marked L w) ≠ 1

def TracialObstruction {I : Type} (L : List (Word I)) (w : Word I) (d : ℚ) : Prop :=
  ∀ {m : Type} [Fintype m] [DecidableEq m] [Nonempty m] (f : I → U m),
    (∀ v ∈ L, hsDistance (value f v) 1 ≤ (d : ℝ)) →
    hsDistance (value f w) 1 < (1 : ℝ) / 2

theorem quotient_of_assignment {I Q : Type} [Group Q] [Finite Q]
    (L : List (Word I)) (w : Word I) (f : I → Q)
    (hL : ∀ v ∈ L, value f v = 1) (hw : value f w ≠ 1) : FiniteQuotient L w := by
  have hR : ∀ r ∈ relatorSet L, FreeGroup.lift f r = 1 := by
    rintro _ ⟨v, hv, rfl⟩
    rw [lift_asFree]
    exact hL v hv
  let φ : Presentation L →* Q := PresentedGroup.toGroup hR
  refine ⟨φ.range, inferInstance, inferInstance, φ.rangeRestrict,
    φ.rangeRestrict_surjective, ?_⟩
  intro he
  apply hw
  rw [← lift_asFree]
  exact congrArg Subtype.val he

theorem quotient_evaluates {I Q : Type} [Group Q] (L : List (Word I))
    (φ : Presentation L →* Q) (w : Word I) :
    value (fun i => φ (PresentedGroup.of i)) w = φ (marked L w) := by
  rw [← lift_asFree]
  exact (FreeGroup.lift_unique (φ.comp (PresentedGroup.mk (relatorSet L))) (fun _ => rfl)).symm

/-- The regular permutation representation viewed as actual complex unitaries. -/
def regularUnitary (Q : Type) [Group Q] [Fintype Q] [DecidableEq Q] : Q →* U Q where
  toFun g := ⟨((HaltingMarkerRepresentation.leftRegular g)⁻¹).permMatrix ℂ, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul]
    simp⟩
  map_one' := by
    apply Subtype.ext
    change ((HaltingMarkerRepresentation.leftRegular (1 : Q))⁻¹).permMatrix ℂ = 1
    rw [map_one, inv_one, Matrix.permMatrix_one]
  map_mul' g h := by
    apply Subtype.ext
    change ((HaltingMarkerRepresentation.leftRegular (g * h))⁻¹).permMatrix ℂ =
      ((HaltingMarkerRepresentation.leftRegular g)⁻¹).permMatrix ℂ *
        ((HaltingMarkerRepresentation.leftRegular h)⁻¹).permMatrix ℂ
    rw [map_mul, mul_inv_rev, Matrix.permMatrix_mul]

/-- The two promises are disjoint using the exact normalized distance √2. -/
theorem finite_quotient_not_tracial_obstruction {I : Type}
    (L : List (Word I)) (w : Word I) {d : ℚ} (hd : 0 ≤ d)
    (hYes : FiniteQuotient L w) : ¬ TracialObstruction L w d := by
  classical
  obtain ⟨Q, hG, hF, φ, _, hφ⟩ := hYes
  let := hG
  let := hF
  let := Fintype.ofFinite Q
  let f : I → U Q := fun i => (regularUnitary Q) (φ (PresentedGroup.of i))
  have he (v : Word I) : value f v = (regularUnitary Q) (φ (marked L v)) :=
    quotient_evaluates L ((regularUnitary Q).comp φ) v
  have hr (v : Word I) (hv : v ∈ L) : hsDistance (value f v) 1 ≤ (d : ℝ) := by
    rw [he, show marked L v = 1 from PresentedGroup.one_of_mem ⟨v, hv, rfl⟩,
      map_one, map_one, hsDistance, sub_self, norm_zero, zero_div]
    exact_mod_cast hd
  intro hNo
  have hlt := hNo f hr
  rw [he] at hlt
  change ‖((HaltingMarkerRepresentation.leftRegular (φ (marked L w)))⁻¹).permMatrix ℂ -
      (1 : Matrix Q Q ℂ)‖ / Real.sqrt (Fintype.card Q : ℝ) < 1 / 2 at hlt
  rw [← map_inv,
    FiniteRegularWordGap.regular_word_distance (inv_ne_one.mpr hφ)] at hlt
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg (2 : ℝ)]

abbrev GroupCode (n : ℕ) := List (Word (Letter n)) × (Word (Letter n) × RatCode)

section Machine

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Primcodable Γ] [Primcodable Λ] [Fintype Γ] [Fintype Λ]

def groupCode (n k : ℕ) (hk : 0 < k) (h : Bounds n) (M : TM0.Machine Γ Λ)
    (u : List Γ) : GroupCode (n + 1) :=
  let x := machineWireFull n k hk h M u
  (x.1, markedWord (n + 1), x.2)

theorem groupCode_computable (n k : ℕ) (hk : 0 < k) (h : Bounds n) (M : TM0.Machine Γ Λ) :
    Computable (groupCode n k hk h M) := by
  have hM := machineWireFull_computable n k hk h M
  exact (Computable.fst.comp hM).pair ((Computable.const _).pair (Computable.snd.comp hM))

theorem halts_finite_quotient (n k : ℕ) (hk : 0 < k) (h : Bounds n) (M : TM0.Machine Γ Λ)
    (u : List Γ) (hHalt : (TM0.eval M u).Dom) :
    let o := groupCode n k hk h M u
    FiniteQuotient o.1 o.2.1 := by
  obtain ⟨R, hR, hF, v, hr, hw, _⟩ := halts_finite_matrix_witness (n + 1)
    (checks n k hk h M u) M u (checks_true n k hk h M u) hHalt
  let := hR
  let := hF
  let := finite_matrix_units (n + 1) R
  apply quotient_of_assignment _ _ (letterValue (n + 1) v) _ hw
  change ∀ w ∈ (machineWireFull n k hk h M u).1, _
  rw [(machineWireFull_exact n k hk h M u).1]
  intro w hW
  rcases List.mem_append.mp hW with hl | hl
  · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hl
    exact hr (.inl i)
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    exact hr (.inr i)

theorem obstruction_of_tuple (n k : ℕ) (hk : 0 < k) (h : Bounds n) (M : TM0.Machine Γ Λ)
    (u : List Γ) (hN : ∀ {m : Type} [Fintype m] [DecidableEq m] [Nonempty m]
      (f : Letter (n + 1) → U m), TuplePasses n k hk h M u f →
      hsDistance (value f (markedWord (n + 1))) 1 < (1 : ℝ) / 2) :
    let o := groupCode n k hk h M u
    TracialObstruction o.1 o.2.1 (ratValue o.2.2) := by
  dsimp only [groupCode, TracialObstruction]
  intro m fm dm nm f hf
  have hv := (machineWireFull_exact n k hk h M u).2
  change ∀ w ∈ (machineWireFull n k hk h M u).1, _ ≤ (ratValue
    (machineWireFull n k hk h M u).2 : ℝ) at hf
  rw [(machineWireFull_exact n k hk h M u).1, hv] at hf
  apply hN f
  constructor
  · intro w hw
    exact hf w (List.mem_append_left _ hw)
  · intro i
    exact hf _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i, rfl⟩))

theorem exists_group_reduction_of_cutoff (n : ℕ) (h : Bounds n) (M : TM0.Machine Γ Λ)
    (hCut : UniformCutoff n h M) :
    ∃ o : List Γ → GroupCode (n + 1), Computable o ∧ ∀ u,
      0 < ratValue (o u).2.2 ∧
        ((TM0.eval M u).Dom → FiniteQuotient (o u).1 (o u).2.1) ∧
        (¬ (TM0.eval M u).Dom → TracialObstruction (o u).1 (o u).2.1 (ratValue (o u).2.2)) := by
  obtain ⟨k₀, h₀⟩ := hCut
  let k := k₀ + 1
  have hk : 0 < k := Nat.zero_lt_succ k₀
  refine ⟨groupCode n k hk h M, groupCode_computable n k hk h M, fun u => ⟨
    machineWireFull_tolerance_pos n k hk h M u, halts_finite_quotient n k hk h M u, ?_⟩⟩
  intro hNo
  exact obstruction_of_tuple n k hk h M u (h₀ k (Nat.le_succ k₀) hk u hNo)

end Machine

open PrecisionVerifierEndpoint (pinnedRank)
open UniversalTM0Pipeline (Program)
open UniversalTM0TapeComputability (programTape programTape_computable)

/-- The manuscript's group theorem for the fixed universal machine. -/
theorem exists_universal_group_reduction :
    ∃ o : Program → GroupCode (pinnedRank + 1),
      Computable o ∧ ∀ p,
        0 < ratValue (o p).2.2 ∧
          ((p.eval 0).Dom → FiniteQuotient (o p).1 (o p).2.1) ∧
          (¬ (p.eval 0).Dom → TracialObstruction (o p).1 (o p).2.1 (ratValue (o p).2.2)) := by
  have hr : 10 ^ (12 : ℕ) ≤ Fintype.card (PrecisionActualSignCovariance.HSign pinnedRank) := by
    rw [Fintype.card_fin]
    unfold pinnedRank
    omega
  have hc := PrecisionCoordinateReconstruction.uniform_cutoff_of_coordinate_reconstruction
    (n := pinnedRank) (h := EJPrecisionBounds.bounds pinnedRank)
    (M₀ := UniversalFiniteTM0.machine) ALTFiniteReconstruction.coordinate_reconstruction hr
  obtain ⟨o, ho, hspec⟩ := exists_group_reduction_of_cutoff _ _ _ hc
  refine ⟨o ∘ programTape, ho.comp programTape_computable, fun p => ?_⟩
  simpa only [Function.comp_apply, UniversalFiniteTM0.machine_dom] using hspec (programTape p)


end Papers.LowTotalDegree.BCSHalting.MarkedPresentationEndpoint
