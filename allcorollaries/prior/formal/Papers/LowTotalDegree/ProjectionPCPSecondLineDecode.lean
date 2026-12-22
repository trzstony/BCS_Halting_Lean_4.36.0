module

public import Papers.LowTotalDegree.ProjectionPCPOuterPointChain
import Mathlib.Tactic

/-! The second revised line-theorem application: on the outer line
branch, read the job-only inner decoder along the moment curve, keeping
the original Bob outer-point measurements and unchanged state. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPSecondLineDecode

open Matrix Cslib.Quantum Polynomial EndToEnd Finset StrategyMatrix DiagonalSampling
open BCSHalting LocalVerifierSampler CVY RecoveryDistance
open ProjectionPCPFieldCurves ProjectionPCPFieldSampler ProjectionPCPLineLaw
open ProjectionPCPFieldLineWords ProjectionPCPFirstLineDecode ProjectionPCPFirstCurveCollision
open ProjectionPCPOuterPointChain
open scoped BigOperators ComplexOrder

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m ℓ q s : ℕ}
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
local notation "Pt" => (Fin s → F)
local notation "Outer" => (Fin m → F)

variable (C : Config F m ℓ q) (S : Strategy F m ℓ s ι κ)
variable (P : Job F m ℓ → POVM ((Fin s → F) → F) ι)

def outerDegree (s : ℕ) : ℕ := s * 2 ^ (s - 1)

def momentWord (l : Line F m) (g : Pt → F) : Outer → F :=
  word C.labels l (momentRestrict s (selectedPolynomial g))

theorem momentWord_legal (l : Line F m) (g : Pt → F) :
    Legal (code F m (outerDegree s)) l.val (momentWord C l g) := by
  rw [← CanonicalVerifierLines.line_eq C.labels l]
  apply (legal_iff_univariate (CanonicalVerifierLines.step_ne_zero C.labels l) _).2
  refine ⟨momentRestrict s (selectedPolynomial g), ?_, at_point C.labels l _⟩
  exact momentRestrict_natDegree_le _ (selected_degree g)

theorem momentWord_at (l : Line F m) (g : Pt → F) (hg : g ∈ code F s s) (t : F) :
    momentWord C l g (CanonicalVerifierLines.point C.labels l t) = g (moment s t) := by
  rw [momentWord, at_point, eval_momentRestrict]
  exact eval_selected hg _

def outerLeft (l : Finset Outer) : POVM (Outer → F) ι :=
  if hl : l ∈ lines then mapOutcome (momentWord C ⟨l, hl⟩) (P (.inl ⟨l, hl⟩))
  else POVM.const (fun _ => 0)

theorem outerLeft_legal (l : Finset Outer) (hl : lineLaw l ≠ 0)
    (g : Outer → F) (hg : ¬ Legal (code F m (outerDegree s)) l g) :
    (outerLeft C P l).effect g = 0 := by
  have hm : l ∈ lines := by by_contra h; exact hl (by simp [lineLaw, h])
  rw [outerLeft, dite_eq_left hm]
  apply mapOutcome_effect_zero
  intro b hb
  exact hg (hb ▸ momentWord_legal C ⟨l, hm⟩ b)

def actualOuterLineLoss : ℝ :=
  𝔼 l : Line F m, 𝔼 t : F,
    MixedBlock.prob S.state (P (.inl l)) (outerBob S (outerPoint C (.inl l) t))
      (fun g b => g (moment s t) ≠ b)

theorem outerPointLoss_eq (hP : ∀ j g, g ∉ code F s s → (P j).effect g = 0)
    (l : Line F m) (t : F) :
    MixedBlock.prob S.state (outerLeft C P l.val) (outerBob S (outerPoint C (.inl l) t))
      (fun g b => g (outerPoint C (.inl l) t) ≠ b) =
    MixedBlock.prob S.state (P (.inl l)) (outerBob S (outerPoint C (.inl l) t))
      (fun g b => g (moment s t) ≠ b) := by
  rw [outerLeft, dite_eq_left l.property]
  let x := outerPoint C (.inl l) t
  have h := prob_map S.positive (P (.inl l)) (outerBob S x) (momentWord C l) id
    (fun g b => g x ≠ b)
  rw [mapOutcome_id] at h
  rw [h]
  have hAt (g : Pt → F) (hn : (P (.inl l)).effect g ≠ 0) :
      momentWord C l g x = g (moment s t) := by
    have hg : g ∈ code F s s := by by_contra he; exact hn (hP _ _ he)
    change momentWord C l g (outerPoint C (.inl l) t) = _
    rw [outer_line C, momentWord_at C l g hg]
  apply le_antisymm
  · refine Tuple.prob_mono_supported S.positive _ _ fun g b hg _ hbad => ?_
    simpa only [id_eq, hAt g hg] using hbad
  · refine Tuple.prob_mono_supported S.positive _ _ fun g b hg _ hbad => ?_
    simpa only [id_eq, hAt g hg] using hbad

theorem outerLineLoss_eq (hP : ∀ j g, g ∉ code F s s → (P j).effect g = 0) :
    MixedBlock.loss S.state lineLaw (outerLeft C P) (outerBob S) = actualOuterLineLoss C S P := by
  rw [loss_eq_avg]
  unfold actualOuterLineLoss
  apply Finset.expect_congr rfl
  intro l _
  rw [← uniform_parameter C.labels]
  apply Finset.expect_congr rfl
  intro t _
  simpa only [outer_line C] using outerPointLoss_eq C S P hP l t

theorem decode_second_line (hm : 1 ≤ m)
    (hSize : 3200 * (outerDegree s + 1) ≤ Fintype.card F)
    (hP : ∀ j g, g ∉ code F s s → (P j).effect g = 0) :
    MixedBlock.ThreeBounds S.state (code F m (outerDegree s)) lineLaw
      (outerLeft C P) (outerBob S) (sharpBlockConstant 100) (actualOuterLineLoss C S P) := by
  rw [← outerLineLoss_eq C S P hP]
  exact sharp_line_absolute hm hSize S.positive S.normalized _ _ (outerLeft_legal C P)

end Papers.LowTotalDegree.ProjectionPCPSecondLineDecode
