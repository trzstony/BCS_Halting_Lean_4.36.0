module

public import Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelTwoLayer
public import Papers.LowTotalDegree.BCSHalting.HaltingLCSCodeComparisonSoundness
public import Papers.LowTotalDegree.BCSHalting.HaltingLCSCodeComparisonHonest
public import Papers.LowTotalDegree.BCSHalting.HaltingLCSCodeNamedPresentation
public import Papers.LowTotalDegree.BCSHalting.HaltingLCSCodeComparisonSize
public import Papers.LowTotalDegree.BCSHalting.HaltingLCSCodeRational
import Mathlib.Tactic

/-! The finite mathematical weighted additive presentation in Halting-LCS
§3: actual two-layer kernel tests, actual half-CVY game, independent Fourier
masks, and the half-mass basis and partial-sum relations. This module does
not claim a native rational emitter. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSCodePresentation

open Matrix CVY CVY.Weighted
open CVYBase (Binary hsSq hsSq_nonneg)
open HaltingLCSKernelSampler (concreteConstant)
open HaltingLCSKernelSampler.Chosen
open HaltingLCSCodeRelations
open HaltingLCSCodeNamedPresentation
open CVYFullWordWalk (eval)
open scoped BigOperators

variable {n l : ℕ} (v : Fin l → Binary n) (μ : PMF (Fin l))

abbrev C := prescribedCode v

def honest : Binary n →ₗ[Bit] HaltingLCSCodeView.Word (Fintype.card (AllNames (C v))) :=
  (shortHonest (C v)).comp (evalCodeMap v)

theorem honest_legal (μ : PMF (Fin l)) (a : Binary n)
    (r : Σ r : Tests l, Tests ((views (C v)).width r)) :
    HaltingLCSCodeView.restrict (shortViews (C v)) r (honest v a) ∈ (shortViews (C v)).legal r :=
  shortHonest_legal (C v) μ (evalCodeMap v a) ⟨a, rfl⟩ r

abbrev Orig := Named (shortViews (C v))

def labels : Orig v → Binary n := labelOf (shortViews (C v)) (honest v) (honest_legal v μ)

instance : Nonempty (ExtraIndex (labels v μ)) :=
  ⟨.finish (bitTag (shortViews (C v)) (shortInput (C v) μ.support_nonempty.choose))⟩

abbrev Gen := Generator (labels v μ)

def designated (j : Fin l) : Gen v μ :=
  .original (bitTag (shortViews (C v)) (shortInput (C v) j))

theorem designated_label (j : Fin l) : generatorLabel (labels v μ) (designated v μ j) = v j := by
  exact label_bitTag (shortViews (C v)) (honest v) (honest_legal v μ) v (shortInput (C v))
    (fun a i => shortHonest_input (C v) (evalCodeMap v a) i) j

def sampledGame : PMF (T (shortViews (C v))) :=
  gameLaw (shortViews (C v)) (shortDraws (C v) μ) (shortInput (C v)) μ

def relatorLaw : PMF (CVYFullWordWalk.Word (Gen v μ)) :=
  completedLaw (labels v μ) (fourierLaw (shortViews (C v)) (sampledGame v μ))

theorem relatorLaw_finite : (relatorLaw v μ).support.Finite := by
  apply completedLaw_support_finite
  rw [fourierLaw, PMF.support_map]
  exact (Set.toFinite _).image _

theorem relatorLaw_rational (hμ : HasRationalMass μ) :
    HasRationalMass (relatorLaw v μ) :=
  HaltingLCSCodeRational.shortCompletedLaw_rational (C v) μ hμ (labels v μ)

theorem generator_card :
    Fintype.card (Gen v μ) ≤
      n + sizeBase l ^ (comparisonCountExponent + comparisonWidthFactor + 1) * (n + 2) :=
  (card_generator_le (labels v μ)).trans <|
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (comparisonNamed_card_le (C v))) _

theorem relator_support_card :
    ∃ K : Finset (CVYFullWordWalk.Word (Gen v μ)), (relatorLaw v μ).support ⊆ K ∧
      K.card ≤ sizeBase l ^ (comparisonCountExponent + 3 * comparisonWidthFactor) +
        n + n * n + sizeBase l ^ (comparisonCountExponent + comparisonWidthFactor + 1) * (n + 2) := by
  obtain ⟨K,hK,h⟩ := completedLaw_support_size (labels v μ)
    (fourierDrawLaw (shortViews (C v)) (sampledGame v μ)) (fourierWord (shortViews (C v)))
  exact ⟨K,hK, h.trans <| Nat.add_le_add
    (Nat.add_le_add_right (Nat.add_le_add_right (comparisonFourierDraw_card_le (C v)) _) _)
    (Nat.mul_le_mul_right _ (comparisonNamed_card_le (C v)))⟩

theorem relator_length (r : CVYFullWordWalk.Word (Gen v μ))
    (hr : r ∈ (relatorLaw v μ).support) : r.length ≤ 4 := by
  refine completedLaw_length (labels v μ) _ ?_ r hr
  intro s hs
  obtain ⟨d, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
  exact fourierWord_length _ d

theorem exact_group :
    ∃ e : PresentedGroup (freeWord '' (relatorLaw v μ).support) ≃* Multiplicative (Binary n),
      ∀ s, e (PresentedGroup.of s) = Multiplicative.ofAdd (generatorLabel (labels v μ) s) := by
  apply completedLaw_identification
  exact fun _ hr => fourierWord_honest (shortViews (C v)) (honest v) (honest_legal v μ)
    (shortDraws (C v) μ) (shortInput (C v)) μ hr

theorem honest_homomorphism {G : Type} [Group G] (ρ : Multiplicative (Binary n) →* G)
    (r : CVYFullWordWalk.Word (Gen v μ)) (hr : r ∈ (relatorLaw v μ).support) :
    eval (fun s => ρ (Multiplicative.ofAdd (generatorLabel (labels v μ) s))) r = 1 := by
  obtain ⟨e,he⟩ := exact_group v μ
  rw [show (fun s => ρ (Multiplicative.ofAdd (generatorLabel (labels v μ) s))) =
      fun s => (ρ.comp e.toMonoidHom) (PresentedGroup.of s) by funext s; simp [he]]
  rw [← freeWord_eval]
  have h : freeWord r ∈ freeWord '' (relatorLaw v μ).support := ⟨r,hr,rfl⟩
  rw [show FreeGroup.lift (fun s => (ρ.comp e.toMonoidHom) (PresentedGroup.of s)) =
      (ρ.comp e.toMonoidHom).comp (PresentedGroup.mk _) by
    apply FreeGroup.ext_hom
    intro s
    simp [PresentedGroup.of]]
  change (ρ.comp e.toMonoidHom) (PresentedGroup.mk _ (freeWord r)) = 1
  rw [PresentedGroup.one_of_mem h, map_one]

def absoluteConstant : ℝ := 2 * codeConstant (concreteConstant * concreteConstant)

theorem absoluteConstant_nonneg : 0 ≤ absoluteConstant := by
  have h := lineConstant_nonneg
  have hc := concreteConstant_nonneg
  unfold absoluteConstant codeConstant soundnessConstant cvyProbeConstant
  positivity

theorem stability {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    (U : Gen v μ → unitary (Matrix D D ℂ)) :
    ∃ π : Multiplicative (Binary n) →* unitary (Matrix D D ℂ),
      bitRealExpect μ (fun j => hsSq ((U (designated v μ j)).val -
        (π (Multiplicative.ofAdd (v j))).val)) ≤
        absoluteConstant * realExpect (relatorLaw v μ) (fun r => hsSq ((eval U r).val - 1)) := by
  let V := shortViews (C v)
  let _ : Fintype (FourierDraw V) := comparisonFourierDrawFintype (C v)
  let K := concreteConstant * concreteConstant
  let cost (r : CVYFullWordWalk.Word (Gen v μ)) := hsSq ((eval U r).val - 1)
  have hK : 0 ≤ K := mul_self_nonneg _
  obtain ⟨π,hπ⟩ := fourier_stability V (fun g => U (.original g)) v (shortDraws (C v) μ)
    (shortInput (C v)) μ hK (shortRobust (C v) μ)
  refine ⟨π,hπ.trans ?_⟩
  have h := completedLaw_expect_bound (labels v μ) (fourierDrawLaw V (sampledGame v μ))
    (fourierWord V) cost (fun r => hsSq_nonneg _)
  simp only [cost, eval_liftWord] at h
  change bitRealExpect (fourierDrawLaw V (sampledGame v μ))
      (drawDefect V (fun g => U (.original g))) ≤
    2 * realExpect (relatorLaw v μ) cost at h
  have hk : 0 ≤ codeConstant K := by
    have hn := lineConstant_nonneg
    unfold codeConstant soundnessConstant cvyProbeConstant
    positivity
  have hfin := mul_le_mul_of_nonneg_left h hk
  exact hfin.trans_eq (by unfold absoluteConstant; dsimp only [K, cost]; ring)

end Papers.LowTotalDegree.BCSHalting.HaltingLCSCodePresentation
