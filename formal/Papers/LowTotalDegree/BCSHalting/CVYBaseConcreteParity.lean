module

public import Papers.LowTotalDegree.BCSHalting.CVYBaseCharacter
public import Papers.LowTotalDegree.BCSHalting.CVYBaseComparisons
public import Papers.LowTotalDegree.BCSHalting.CVYBitConcreteSoundness
import Mathlib.Tactic

/-! Apply the checked concrete CVY bit decoder to the exact short-relator
parity experiment, yielding linear same-dimension stability on the
designated basis generators. Extra-generator stability is separate. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYBase

open Matrix Finset Cslib.Quantum StrategyMatrix CVY CVYFullWordWalk
open MixedBlock (prob)
open scoped BigOperators ComplexOrder Kronecker Matrix.Norms.Frobenius

variable {D : Type} [Fintype D] [DecidableEq D]
local notation "Mat" => Matrix D D ℂ

section Reindex

variable {A B C E : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype E]

/-- Relabel outcomes by an equivalence without changing any effect. -/
def outcomePullback (e : A ≃ B) (P : POVM B D) : POVM A D where
  effect a := P.effect (e a)
  posSemidef a := P.posSemidef (e a)
  sum_effect := (Fintype.sum_equiv e (fun a => P.effect (e a)) P.effect
    (fun _ => rfl)).trans P.sum_effect

theorem prob_outcomePullback {ρ : Matrix (D × D) (D × D) ℂ} (e : A ≃ B) (g : C ≃ E)
    (P : POVM B D) (Q : POVM E D) (bad : B → E → Prop) :
    prob ρ (outcomePullback e P) (outcomePullback g Q) (fun a b => bad (e a) (g b)) =
      prob ρ P Q bad := by
  unfold prob
  refine Fintype.sum_equiv e _ _ fun a => ?_
  exact Fintype.sum_equiv g _ _ fun _ => rfl

end Reindex

variable (k : ℕ) [Fintype (BitField 3200 k)] [DecidableEq (BitField 3200 k)]

local notation "F₀" => BitField 3200 k
local notation "M₀" => bitOuterDim k
local notation "S₀" => bitInnerDim k

def parityAlice (U : Binary k → unitary Mat) (a : AliceQuestion F₀ k M₀ S₀) :
    POVM (Coefficients F₀ S₀) D :=
  outcomePullback (coeffCoordinates S₀).toEquiv
    (transposePOVM (fourierPOVM (questionUnitary U (linearAlice k a))))

def parityBobField (U : Binary k → unitary Mat) (b : BobFieldQuestion F₀ k M₀ S₀) : POVM F₀ D :=
  outcomePullback fieldCoordinates.toEquiv
    (fourierPOVM (questionUnitary U (linearBobField k b)))

def parityBobBit (U : Binary k → unitary Mat) (i : Fin k) : POVM Bit D :=
  outcomePullback bitCoordinates.toEquiv (fourierPOVM (questionUnitary U (linearBobBit k i)))

/-- The private comparison law of the checked game followed by its three
independent uniform masks. The resulting word has length at most four. -/
def comparisonWordMean (U : Binary k → unitary Mat) : BitTest F₀ k M₀ S₀ → ℝ
  | .inl (a, b, t₀) =>
    𝔼 w : Bits (BobFieldIndex k), 𝔼 t : Bits (AliceIndex k), 𝔼 u : Bits (BobFieldIndex k),
      hsSq ((eval U (actualParityWord k (linearAlice k a) (linearBobField k b)
        (linearScalarRead k t₀) LinearMap.id w t u)).val - 1)
  | .inr (a, i) =>
    𝔼 w : Bits Unit, 𝔼 t : Bits (AliceIndex k), 𝔼 u : Bits Unit,
      hsSq ((eval U (actualParityWord k (linearAlice k a) (linearBobBit k i)
        (linearBitRead k) LinearMap.id w t u)).val - 1)

def initialParityDefect (hk : 0 < k) (U : Binary k → unitary Mat) : ℝ :=
  bitRealExpect (concreteBitTestLaw 3200 k hk) (comparisonWordMean k U)

theorem comparisonWordMean_eq [Nonempty D] (U : Binary k → unitary Mat) (h0 : U 0 = 1)
    (test : BitTest F₀ k M₀ S₀) :
    comparisonWordMean k U test =
      2 * cvyQuantumLoss (maxDensity D) (concreteBitFunctional 3200 k)
        (parityAlice k U) (parityBobField k U) (parityBobBit k U) test := by
  rcases test with ⟨a, b, t⟩ | ⟨a, i⟩
  · simp only [comparisonWordMean, cvyQuantumLoss]
    rw [actualComparison_defect_exact U h0]
    simp only [LinearMap.id_apply]
    congr 1
    symm
    unfold parityAlice parityBobField
    rw [← prob_outcomePullback (coeffCoordinates (F := F₀) S₀).toEquiv
      (fieldCoordinates (F := F₀)).toEquiv _ _ (fun x y => linearScalarRead k t x ≠ y)]
    congr 1
    funext x y
    change (_ ≠ _) = (fieldCoordinates
      (scalarRead S₀ t ((coeffCoordinates S₀).symm ((coeffCoordinates S₀) x))) ≠
      fieldCoordinates y)
    rw [LinearEquiv.symm_apply_apply]
    apply propext
    constructor
    · intro hbad heq
      exact hbad (fieldCoordinates.injective heq)
    · intro hbad heq
      exact hbad (congrArg fieldCoordinates heq)
  · simp only [comparisonWordMean, cvyQuantumLoss]
    rw [actualComparison_defect_exact U h0]
    simp only [LinearMap.id_apply]
    congr 1
    symm
    unfold parityAlice parityBobBit
    rw [← prob_outcomePullback (coeffCoordinates (F := F₀) S₀).toEquiv
      bitCoordinates.toEquiv _ _ (fun x y => linearBitRead k x ≠ y)]
    congr 1
    funext x y
    change (_ ≠ _) = (bitCoordinates (bitRead S₀ (concreteBitFunctional 3200 k)
      ((coeffCoordinates S₀).symm ((coeffCoordinates S₀) x))) ≠ bitCoordinates y)
    rw [LinearEquiv.symm_apply_apply]
    apply propext
    constructor
    · intro hbad heq
      exact hbad (bitCoordinates.injective heq)
    · intro hbad heq
      exact hbad (congrArg bitCoordinates heq)

theorem initialParityDefect_eq [Nonempty D] (hk : 0 < k) (U : Binary k → unitary Mat)
    (h0 : U 0 = 1) :
    initialParityDefect k hk U =
      2 * bitRealExpect (concreteBitTestLaw 3200 k hk)
        (cvyQuantumLoss (maxDensity D) (concreteBitFunctional 3200 k)
          (parityAlice k U) (parityBobField k U) (parityBobBit k U)) := by
  unfold initialParityDefect bitRealExpect
  simp_rw [comparisonWordMean_eq k U h0, mul_left_comm _ (2 : ℝ), ← mul_sum]

omit [Fintype F₀] [DecidableEq F₀] in
theorem parityBobBit_error [Nonempty D] (U : Binary k → unitary Mat) (h0 : U 0 = 1)
    (P : POVM (Binary k) D) (hP : EndToEnd.IsProjPOVM P) (i : Fin k) :
    hsSq ((U (standard i) : Mat) -
      (physicalRep P hP (Multiplicative.ofAdd (standard i)) : Mat)) =
      4 * prob (maxDensity D) P (parityBobBit k U i) (fun a b => a i ≠ b) := by
  have h := physicalRep_bit_error P hP i (questionUnitary U (linearBobBit k i))
    (questionUnitary_zero U h0 _)
  have hu : questionUnitary U (linearBobBit k i) (fun _ => 1) = U (standard i) := by
    rw [questionUnitary, linearBobBit_mask]
  rw [hu] at h
  rw [h]
  congr 1

def concreteBasisConstant : ℝ :=
  2 * (21 + 39 * RevisedTensor.revisedConstant 100) *
    cvyProbeConstant (RevisedTensor.revisedConstant 100)

/-- The exact parity experiment, with the actual proved bit decoder,
stabilizes the standard basis in the original dimension. This conclusion
uses no stability assumption. -/
theorem concreteBasisStability [Nonempty D] (hk : 0 < k) (U : Binary k → unitary Mat)
    (h0 : U 0 = 1) :
    ∃ π : Multiplicative (Binary k) →* unitary Mat,
      (𝔼 i : Fin k, hsSq ((U (standard i) : Mat) -
        (π (Multiplicative.ofAdd (standard i)) : Mat))) ≤
          concreteBasisConstant * initialParityDefect k hk U := by
  obtain ⟨P, hP, hbound⟩ := concreteBitSoundness k maxDensity_psd maxDensity_trace hk
    (parityAlice k U) (parityBobField k U) (parityBobBit k U)
  refine ⟨physicalRep P hP, ?_⟩
  simp_rw [parityBobBit_error k U h0 P hP, ← smul_eq_mul (4 : ℝ), ← smul_expect]
  rw [initialParityDefect_eq k hk U h0, concreteBasisConstant]
  have hm := mul_le_mul_of_nonneg_left hbound (show (0 : ℝ) ≤ 4 by norm_num)
  change (4 : ℝ) * _ ≤ _
  convert hm using 1
  ring

end Papers.LowTotalDegree.BCSHalting.CVYBase
