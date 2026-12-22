module

public import Papers.LowTotalDegree.BCSHalting.HaltingLCSCodeViewModel
public import Papers.LowTotalDegree.BCSHalting.CVYBaseAveraging
public import Papers.LowTotalDegree.BCSHalting.CVYBaseLabels
public import Papers.LowTotalDegree.BCSHalting.CVYBaseCharacter
import Mathlib.Tactic

/-! Halting-LCS §3 Fourier conversion without identifying question names
that happen to represent the same vector. The chosen codeword's linear
functional is used only in the soundness witness. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSCodeRelations

open Matrix Finset Cslib.Quantum StrategyMatrix CVY CVYBase
open CVYFullWordWalk (Word eval eval_append)
open MixedBlock (prob)
open RecoveryDistance (prob_map)
open scoped BigOperators ComplexOrder Kronecker Matrix.Norms.Frobenius

section Words

variable {Γ I J W : Type} [Fintype I] [Fintype J] [Fintype W]

/-- One literal named symbol for every nonzero mask at a given question. A
zero mask contributes the empty word, never a new generator. -/
def maskLetter (tag : {p : Bits I // p ≠ 0} → Γ) (p : Bits I) (inverse : Bool) : Word Γ :=
  if hp : p = 0 then [] else [(tag ⟨p, hp⟩, inverse)]

theorem maskLetter_length (tag : {p : Bits I // p ≠ 0} → Γ)
    (p : Bits I) (inverse : Bool) : (maskLetter tag p inverse).length ≤ 1 := by
  unfold maskLetter
  split <;> simp

def namedAssignment {G : Type} [One G] (U : Γ → G)
    (tag : {p : Bits I // p ≠ 0} → Γ) (p : Bits I) : G :=
  if hp : p = 0 then 1 else U (tag ⟨p, hp⟩)

theorem maskLetter_eval {G : Type} [Group G] (U : Γ → G)
    (tag : {p : Bits I // p ≠ 0} → Γ) (p : Bits I) (inverse : Bool) :
    eval U (maskLetter tag p inverse) =
      if inverse then (namedAssignment U tag p)⁻¹ else namedAssignment U tag p := by
  by_cases h : p = 0 <;> simp [maskLetter, namedAssignment, h, eval, CVYFullWordWalk.signed]

/-- The inverse of the left mask difference followed by the right mask
difference. Names can be tagged by question and player before calling this. -/
def namedComparisonWord (left : {p : Bits I // p ≠ 0} → Γ)
    (right : {q : Bits J // q ≠ 0} → Γ) (p t : Bits I) (q u : Bits J) : Word Γ :=
  maskLetter left (t + p) true ++ maskLetter left t false ++
    maskLetter right u true ++ maskLetter right (u + q) false

theorem namedComparisonWord_length (left : {p : Bits I // p ≠ 0} → Γ)
    (right : {q : Bits J // q ≠ 0} → Γ) (p t : Bits I) (q u : Bits J) :
    (namedComparisonWord left right p t q u).length ≤ 4 := by
  simp only [namedComparisonWord, List.length_append]
  have h1 := maskLetter_length left (t + p) true
  have h2 := maskLetter_length left t false
  have h3 := maskLetter_length right u true
  have h4 := maskLetter_length right (u + q) false
  omega

theorem namedComparisonWord_eval {G : Type} [Group G] (U : Γ → G)
    (left : {p : Bits I // p ≠ 0} → Γ) (right : {q : Bits J // q ≠ 0} → Γ)
    (p t : Bits I) (q u : Bits J) :
    eval U (namedComparisonWord left right p t q u) =
      ((namedAssignment U left t)⁻¹ * namedAssignment U left (t + p))⁻¹ *
        ((namedAssignment U right u)⁻¹ * namedAssignment U right (u + q)) := by
  simp only [namedComparisonWord, eval_append, maskLetter_eval, ite_true,
    Bool.false_eq_true, ite_false, _root_.mul_inv_rev, inv_inv, mul_assoc]

variable [DecidableEq I] [DecidableEq J]

/-- Assigning each separately named symbol its prescribed dual vector
satisfies each actual independent Fourier-mask word. -/
theorem namedComparisonWord_trivial {n : ℕ}
    (label : Γ → Binary n) (left : {p : Bits I // p ≠ 0} → Γ)
    (right : {q : Bits J // q ≠ 0} → Γ)
    (f : Binary n →ₗ[CVY.Bit] Bits I) (g : Binary n →ₗ[CVY.Bit] Bits J)
    (L : Bits I →ₗ[CVY.Bit] Bits W) (R : Bits J →ₗ[CVY.Bit] Bits W)
    (hleft : ∀ p, label (left p) = pulledMask f p.val)
    (hright : ∀ q, label (right q) = pulledMask g q.val)
    (honest : ∀ a, L (f a) = R (g a)) (w : Bits W) (t : Bits I) (u : Bits J) :
    eval (fun j => Multiplicative.ofAdd (label j))
      (namedComparisonWord left right (pulledMask L w) t (pulledMask R w) u) = 1 := by
  let U (j : Γ) := Multiplicative.ofAdd (label j)
  have hl (x : Bits I) : namedAssignment U left x = Multiplicative.ofAdd (pulledMask f x) := by
    by_cases h : x = 0
    · subst x
      simp [namedAssignment, pulledMask_zero]
    · simp [namedAssignment, h, U, hleft]
  have hr (x : Bits J) : namedAssignment U right x = Multiplicative.ofAdd (pulledMask g x) := by
    by_cases h : x = 0
    · subst x
      simp [namedAssignment, pulledMask_zero]
    · simp [namedAssignment, h, U, hright]
  have hp : pulledMask f (pulledMask L w) = pulledMask g (pulledMask R w) := by
    rw [← pulledMask_comp, ← pulledMask_comp]
    have hcomp : L.comp f = R.comp g := LinearMap.ext honest
    rw [hcomp]
  change eval U _ = _
  rw [namedComparisonWord_eval]
  simp only [hl, hr, pulledMask_add]
  change (-(-pulledMask f t + (pulledMask f t + pulledMask f (pulledMask L w)))) +
    (-pulledMask g u + (pulledMask g u + pulledMask g (pulledMask R w))) = 0
  rw [hp]
  abel

end Words

section Fourier

variable {D Γ I J W : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype W] [DecidableEq W]

local notation "M" => Matrix D D ℂ
local notation "ρ" => (maxDensity D)

omit [Nonempty D] in
/-- The prior mask separation identity, applied directly to arbitrary
physical question measurements without a vector-name quotient. -/
theorem uniformMask_loss (P : POVM (Bits I) D) (Q : POVM (Bits J) D)
    (L : Bits I →ₗ[CVY.Bit] Bits W) (R : Bits J →ₗ[CVY.Bit] Bits W) :
    (𝔼 w : Bits W, prob ρ P Q (fun a b => a ⬝ᵥ pulledMask L w ≠ b ⬝ᵥ pulledMask R w)) =
      prob ρ P Q (fun a b => L a ≠ R b) / 2 := by
  classical
  have h (a : Bits I) (b : Bits J) (r : ℝ) :
      (𝔼 w : Bits W, (if L a ⬝ᵥ w ≠ R b ⬝ᵥ w then r else 0)) =
        (if L a ≠ R b then r else 0) / 2 := by
    have he (w : Bits W) :
        (if L a ⬝ᵥ w ≠ R b ⬝ᵥ w then r else 0) =
          (if L a ⬝ᵥ w ≠ R b ⬝ᵥ w then (1 : ℝ) else 0) * r := by
      split <;> simp
    simp_rw [he]
    rw [← expect_mul univ, uniformMask_separates]
    split <;> ring
  unfold prob
  simp_rw [pulledMask_pair, expect_sum_comm, h, sum_div]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases hb : L a ≠ R b
  · simp only [ite_eq_left hb]
  · simp only [ite_eq_right hb]

/-- The added independent comparison mask gives exactly twice the game
rejection as mean squared relator defect, for separately named questions. -/
theorem namedComparison_defect_exact (U : Γ → unitary M)
    (left : {p : Bits I // p ≠ 0} → Γ) (right : {q : Bits J // q ≠ 0} → Γ)
    (L : Bits I →ₗ[CVY.Bit] Bits W) (R : Bits J →ₗ[CVY.Bit] Bits W) :
    (𝔼 w : Bits W, 𝔼 t : Bits I, 𝔼 u : Bits J,
      hsSq (((eval U (namedComparisonWord left right (pulledMask L w) t (pulledMask R w) u) :
        unitary M) : M) - 1)) =
      2 * prob ρ (transposePOVM (fourierPOVM (namedAssignment U left)))
        (fourierPOVM (namedAssignment U right)) (fun a b => L a ≠ R b) := by
  simp_rw [namedComparisonWord_eval]
  change (𝔼 w : Bits W, 𝔼 t : Bits I, 𝔼 u : Bits J,
    hsSq ((((shiftUnitary (namedAssignment U left) t (pulledMask L w))⁻¹ *
      shiftUnitary (namedAssignment U right) u (pulledMask R w) : unitary M) : M) - 1)) = _
  simp_rw [parityRelator_average_exact]
  simp only [← smul_eq_mul (4 : ℝ), ← smul_expect, uniformMask_loss]
  ring

end Fourier

section Representation

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] {n k : ℕ}
local notation "M" => Matrix D D ℂ
local notation "ρ" => (maxDensity D)

/-- The prescribed-vector code is the range of the actual map from dual
coordinates to evaluations of the supplied vectors. -/
def evalCodeMap (v : Fin k → Binary n) : Binary n →ₗ[CVY.Bit] Binary k :=
  LinearMap.pi fun i => maskFunctional (v i)

def prescribedCode (v : Fin k → Binary n) : Submodule CVY.Bit (Binary k) :=
  LinearMap.range (evalCodeMap v)

/-- Pick a fixed dual representative, putting the irrelevant unsupported
strings at zero. This choice is not part of the emitted verifier. -/
def representative (v : Fin k → Binary n) (a : Binary k) : Binary n := by
  classical
  exact if h : a ∈ prescribedCode v then (LinearMap.mem_range.mp h).choose else 0

theorem representative_apply (v : Fin k → Binary n) {a : Binary k}
    (ha : a ∈ prescribedCode v) (i : Fin k) : representative v a ⬝ᵥ v i = a i := by
  rw [representative, dite_eq_left ha]
  exact congrFun (LinearMap.mem_range.mp ha).choose_spec i

/-- A pointwise error identity for a general designated vector, rather
than just a coordinate basis vector. -/
theorem physicalRep_vector_error (P : POVM (Binary n) D) (hP : EndToEnd.IsProjPOVM P)
    (v : Binary n) (U : Bits Unit → unitary M) (hU : U 0 = 1) :
    hsSq ((U (fun _ => 1) : M) - (physicalRep P hP (Multiplicative.ofAdd v) : M)) =
      4 * prob ρ P (fourierPOVM U) (fun a b => a ⬝ᵥ v ≠ b ()) := by
  let Q := transposePOVM P
  let V := physicalRep P hP (Multiplicative.ofAdd v)
  let X := U (fun _ => 1)
  have hp : transposePOVM Q = P := POVM.ext fun a => Matrix.transpose_transpose _
  have hV : (V : M) = characterMatrix Q v := rfl
  have hV' : parityObservable Q (fun a => a ⬝ᵥ v) = (V : M) := hV.symm
  have hVh : (V : M)ᴴ = V := by rw [hV, characterMatrix_selfAdjoint]
  have hu : parityObservable (fourierPOVM U) (fun b => b ()) =
      fourierObservable U (fun _ => 1) := by
    unfold parityObservable fourierObservable
    refine sum_congr rfl fun b _ => ?_
    rw [dotProduct, Fintype.sum_unique, mul_one]
  have hr := parityDisagreement_eq Q (fourierPOVM U) (fun a => a ⬝ᵥ v) (fun b => b ())
  rw [hp, hV', hu, bitObservable_eq U hU] at hr
  rw [hsSq_unitary_sub X V, hr]
  have ht : normTrace ((V : M) * (X : M)) = normTrace ((X : M)ᴴ * (V : M)) := by
    rw [← normTrace_adj ((V : M) * (X : M)), conjTranspose_mul, hVh]
  rw [Matrix.mul_smul, Matrix.mul_add, map_smul, map_add, smul_eq_mul, ht,
    normTrace_mul_comm (V : M) ((X : M)ᴴ)]
  ring

/-- Converting the original bit Fourier measurements to their one-bit
answers preserves the exact defect bound of the representative lift. -/
def fourierBit (U : Bits Unit → unitary M) : POVM CVY.Bit D :=
  mapOutcome (fun b => b ()) (fourierPOVM U)

theorem designatedMean_bound (v : Fin k → Binary n) (μ : PMF (Fin k))
    (P : POVM (Binary k) D) (hP : EndToEnd.IsProjPOVM P)
    (hcode : ∀ a, a ∉ prescribedCode v → P.effect a = 0)
    (U : Fin k → Bits Unit → unitary M) (hU : ∀ i, U i 0 = 1)
    {err : ℝ} (hbit : bitRealExpect μ (fun i =>
      prob ρ P (fourierBit (U i)) (fun a b => a i ≠ b)) ≤ err) :
    ∃ π : Multiplicative (Binary n) →* unitary M,
      bitRealExpect μ (fun i => hsSq ((U i (fun _ => 1) : M) -
        (π (Multiplicative.ofAdd (v i)) : M))) ≤ 4 * err := by
  classical
  let P' := mapOutcome (representative v) P
  have hP' : EndToEnd.IsProjPOVM P' := mapOutcome_isProj _ P hP
  refine ⟨physicalRep P' hP', ?_⟩
  have he (i : Fin k) :
      hsSq ((U i (fun _ => 1) : M) -
        (physicalRep P' hP' (Multiplicative.ofAdd (v i)) : M)) =
          4 * prob ρ P (fourierBit (U i)) (fun a b => a i ≠ b) := by
    rw [physicalRep_vector_error P' hP' (v i) (U i) (hU i)]
    congr 1
    have hL := prob_map maxDensity_psd P (fourierPOVM (U i)) (representative v) id
      (fun a b => a ⬝ᵥ v i ≠ b ())
    have hR := prob_map maxDensity_psd P (fourierPOVM (U i)) id (fun b => b ())
      (fun a b => a i ≠ b)
    simp only [mapOutcome_id, id_eq] at hL hR
    change prob ρ P' _ _ = _ at hL
    rw [hL, fourierBit, hR]
    apply cvy_prob_congr_supported
    intro a b ha _
    have hc : a ∈ prescribedCode v := by
      by_contra h
      exact ha (hcode _ h)
    rw [representative_apply v hc]
  simp_rw [he]
  rw [Weighted.realExpect_const_mul]
  exact mul_le_mul_of_nonneg_left hbit (by norm_num)

end Representation

end Papers.LowTotalDegree.BCSHalting.HaltingLCSCodeRelations
