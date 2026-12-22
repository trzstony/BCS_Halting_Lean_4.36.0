module

public import Papers.LowTotalDegree.BCSHalting.ProbabilityBLRManuscript
import Mathlib.Tactic

/-! The abstract sign-algebra pullback of the spatial lemma. The probabilistic
construction of its input is a separate step. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ProbabilityBLRAbstractPullback

open MeasureTheory Filter Set
open ProbabilityBLRErgodicity ProbabilityBLRCodeSeparation
open ProbabilityBLRInvariantSigma ProbabilityBLRInvariantIteration ProbabilityBLRRound
open ProbabilityBLRSignCompleteness ProbabilityBLRManuscript
open TracialBLRCorrectionSeparation (first second)
open TracialPOneSignRounding EJPOneProjection EJPrecisionBounds
open BinaryCoordinateStabilizer BinaryBLRRows BinarySpanAngle
open CorrectedCodeMatrixAction BinarySpanTransport BinaryLinearElementary
open scoped symmDiff

variable (n : ℕ)
local notation "V" => Fin (n + 4) → ZMod 2
local notation "stab" => spanStabilizer (A := MatrixMachineWitness.A)
local notation "λmat" => binaryGL (A := MatrixMachineWitness.A)

/-- Only these operations and the Hamming metric are needed to pull back
the corrective sign and the exact equations. -/
structure AbstractSigns (B : Type*) where
  zero : B
  one : B
  xor : B → B → B
  act : CoordGroup n →* Equiv.Perm B
  ergodic : ∀ a : B, (∀ g, act g a = a) → a = zero ∨ a = one

variable {B : Type*} [MetricSpace B] (M : AbstractSigns n B)
variable (T : Transports n)

/-- The prescribed transports are the same as on the original action. -/
def extensionIn (A : B) (a : V) : B :=
  if a = 0 then M.zero else M.act (λmat (T.mat a)) A

def etaIn (A : B) : ℝ :=
  sSup (Set.range fun s : MatrixSOSKazhdanInputs.POneLetter (n + 1) =>
    dist A (M.act (columnGenerator n s).val A))

def rhoIn (A : B) : ℝ :=
  dist (M.xor (extensionIn n M T A (first n)) (extensionIn n M T A (second n)))
    (extensionIn n M T A (first n + second n))

def codewordIn (A : B) : Prop :=
  (∀ g ∈ stab (line (first n)), M.act g A = A) ∧
    ∀ a b : V, extensionIn n M T A (a + b) =
      M.xor (extensionIn n M T A a) (extensionIn n M T A b)

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
variable (u : CoordGroup n →* Equiv.Perm X)
variable (hu : ∀ g : CoordGroup n, MeasurePreserving (u g) μ μ)

/-- The negative constant sign represented by the full event. -/
def topEvent : Events μ := ⟨Set.univ, MeasurableSet.univ⟩

/-- A measure-algebra isometric pullback commutes with the sign operations
and action; no σ-algebra finiteness or spatiality of the codomain is required. -/
structure Pullback where
  image : Events μ → B
  isometry : Isometry image
  map_zero : image (emptyEvent μ) = M.zero
  map_one : image (topEvent μ) = M.one
  map_xor : ∀ A D, image (xorEvent μ A D) = M.xor (image A) (image D)
  equivariant : ∀ g A, image (move μ u hu g A) = M.act g (image A)

variable (F : Pullback n M μ u hu)

private theorem image_eq_iff (A D : Events μ) : F.image A = F.image D ↔ A.neg =ᵐ[μ] D.neg := by
  rw [← dist_eq_zero, F.isometry.dist_eq, dist_zero_iff]

include F in
/-- Ergodicity passes to the spatial factor via the isometric pullback. -/
theorem spatial_ergodic : EventErgodic μ u := by
  intro S hS hInv
  let A : Events μ := ⟨S, hS⟩
  have hFixed g : M.act g (F.image A) = F.image A := by
    rw [← F.equivariant]
    exact (image_eq_iff n M μ u hu F _ _).mpr (hInv g⁻¹)
  rcases M.ergodic (F.image A) hFixed with h | h
  · rw [← F.map_zero] at h
    exact (eventuallyEmptyOrUniv_iff').2 (Or.inl
      ((image_eq_iff n M μ u hu F _ _).1 h))
  · rw [← F.map_one] at h
    exact (eventuallyEmptyOrUniv_iff').2 (Or.inr
      ((image_eq_iff n M μ u hu F _ _).1 h))

private def extensionEvent (A : Events μ) (a : V) : Events μ :=
  if a = 0 then emptyEvent μ else move μ u hu (λmat (T.mat a)) A

omit [IsProbabilityMeasure μ] in
private theorem extensionEvent_neg (A : Events μ) (a : V) :
    (extensionEvent n T μ u hu A a).neg = extension n u T A.neg a := by
  by_cases ha : a = 0 <;> simp [extensionEvent, extension, emptyEvent, move, ha]

private theorem map_extensionEvent (A : Events μ) (a : V) :
    F.image (extensionEvent n T μ u hu A a) = extensionIn n M T (F.image A) a := by
  by_cases ha : a = 0
  · simp only [extensionEvent, extensionIn, ite_eq_left ha, F.map_zero]
  · simp only [extensionEvent, extensionIn, ite_eq_right ha, F.equivariant]

theorem eta_preserved (A : Events μ) : etaIn n M (F.image A) = eta μ n u A.neg := by
  unfold etaIn eta
  apply congrArg sSup
  apply congrArg Set.range
  funext s
  change dist (F.image A) (M.act (columnGenerator n s).val (F.image A)) =
    μ.real (A.neg ∆ actEvent u (columnGenerator n s).val A.neg)
  rw [← F.equivariant, F.isometry.dist_eq]
  rfl

theorem rho_preserved (A : Events μ) :
    rhoIn n M T (F.image A) = rhoUsing μ n u T A.neg := by
  unfold rhoIn
  simp_rw [← map_extensionEvent n M T μ u hu F A]
  rw [← F.map_xor, F.isometry.dist_eq]
  change μ.real (((extensionEvent n T μ u hu A (first n)).neg ∆
    (extensionEvent n T μ u hu A (second n)).neg) ∆
    (extensionEvent n T μ u hu A (first n + second n)).neg) = _
  simp_rw [extensionEvent_neg]
  rfl

theorem map_codeword (A : Events μ) (hA : IsCodewordUsing μ n u T A.neg) :
    codewordIn n M T (F.image A) := by
  refine ⟨fun g hg => ?_, fun a b => ?_⟩
  · rw [← F.equivariant]
    exact (image_eq_iff n M μ u hu F _ _).mpr (hA.1.2 _ ((stab _).inv_mem hg))
  · simp_rw [← map_extensionEvent n M T μ u hu F A]
    rw [← F.map_xor]
    apply (image_eq_iff n M μ u hu F _ _).mpr
    change (extensionEvent n T μ u hu A (a+b)).neg =ᵐ[μ]
      (extensionEvent n T μ u hu A a).neg ∆ (extensionEvent n T μ u hu A b).neg
    simp_rw [extensionEvent_neg]
    exact hA.2 a b

/-- Pull an exact corrected sign back with its exact source Hamming bound,
using the prescribed transports and unchanged input sign. -/
theorem correction_in_image (hr : 10 ^ (12 : ℕ) ≤ n + 4) (A : Events μ) :
    (∃ C, codewordIn n M T C ∧ dist (F.image A) C ≤
      (100 + 1204 * (pOneFactor n : ℝ) ^ 2) *
        (etaIn n M (F.image A) + rhoIn n M T (F.image A))) ∧
    (etaIn n M (F.image A) = 0 → rhoIn n M T (F.image A) ≤ 1 / 100 →
      ∃ C, codewordIn n M T C ∧ dist (F.image A) C ≤ 3 * rhoIn n M T (F.image A)) := by
  have h := ProbabilityBLRManuscript.correction_and_separation μ n u T hu hr
    (spatial_ergodic n M μ u hu F)
  rw [eta_preserved n M μ u hu F, rho_preserved n M T μ u hu F]
  constructor
  · obtain ⟨C, hC, hd⟩ := h.2.1 A.neg A.measurable_neg
    let D : Events μ := ⟨C, invariantSigma_le μ u _ _ hC.1⟩
    exact ⟨F.image D, map_codeword n M T μ u hu F D hC,
      (F.isometry.dist_eq A D).trans_le hd⟩
  · intro hη hρ
    obtain ⟨C, hC, hd⟩ := h.2.2 A.neg A.measurable_neg hη hρ
    let D : Events μ := ⟨C, invariantSigma_le μ u _ _ hC.1⟩
    exact ⟨F.image D, map_codeword n M T μ u hu F D hC,
      (F.isometry.dist_eq A D).trans_le hd⟩

end Papers.LowTotalDegree.BCSHalting.ProbabilityBLRAbstractPullback
