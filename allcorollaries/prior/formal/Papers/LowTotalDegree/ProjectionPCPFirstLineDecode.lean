module

public import Papers.LowTotalDegree.ProjectionPCPFieldLineWords
public import Papers.LowTotalDegree.BCSHalting.SharpLine
public import Papers.LowTotalDegree.BCSHalting.RecoveryDistance
import Mathlib.Tactic

/-! The first of the two mixed line-theorem applications, with the
same local spaces, state, and question names as the actual field
verifier's first check. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFirstLineDecode

open Matrix Cslib.Quantum EndToEnd Finset DiagonalSampling StrategyMatrix FilterIteration
open BCSHalting LocalVerifierSampler RecoveryDistance
open ProjectionPCPFieldLineWords ProjectionPCPLineLaw
open ProjectionPCPFieldSampler ProjectionPCPFieldChecks
open scoped BigOperators ComplexOrder Kronecker

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m ℓ q s : ℕ}
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
local notation "Pt" => (Fin s → F)
local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ

structure Strategy (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (m ℓ s : ℕ) (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] where
  state : Matrix (ι × κ) (ι × κ) ℂ
  positive : state.PosSemidef
  normalized : state.trace = 1
  alice : AliceQuestion F m ℓ s → POVM (Answer F s) ι
  bob : BobQuestion F m ℓ s → POVM F κ

variable (C : Config F m ℓ q) (S : Strategy F m ℓ s ι κ)

def leftWord (j : Job F m ℓ) (l : Finset Pt) : POVM (Pt → F) ι :=
  if hl : l ∈ lines then
    mapOutcome (legalAnswer C.labels ⟨l, hl⟩) (S.alice (.inl (j, ⟨l, hl⟩)))
  else POVM.const (fun _ => 0)

def rightPoint (j : Job F m ℓ) (x : Pt) : POVM F κ :=
  S.bob (.inl (j, x))

theorem legal_leftWord (j : Job F m ℓ) (l : Finset Pt) (hl : lineLaw l ≠ 0)
    (p : Pt → F) (hp : ¬ Legal (code F s s) l p) : (leftWord C S j l).effect p = 0 := by
  have hm : l ∈ lines := by by_contra h; exact hl (by simp [lineLaw, h])
  rw [leftWord, dite_eq_left hm]
  apply mapOutcome_effect_zero
  intro a ha
  exact hp (ha ▸ legalAnswer_legal C.labels ⟨l, hm⟩ a)

def rawLineReject (j : Job F m ℓ) (l : Line F s) (t : F) : ℝ :=
  MixedBlock.prob S.state (S.alice (.inl (j, l)))
    (rightPoint S j (CanonicalVerifierLines.point C.labels l t))
    (fun a b => lineAccept a t b = false)

theorem point_loss_le (j : Job F m ℓ) (l : Line F s) (t : F) :
    MixedBlock.prob S.state (leftWord C S j l.val)
      (rightPoint S j (CanonicalVerifierLines.point C.labels l t))
      (fun a b => a (CanonicalVerifierLines.point C.labels l t) ≠ b) ≤ rawLineReject C S j l t := by
  rw [leftWord, dite_eq_left l.property]
  let x := CanonicalVerifierLines.point C.labels l t
  have h := prob_map S.positive (S.alice (.inl (j, l))) (rightPoint S j x)
    (legalAnswer C.labels l) id (fun a b => a x ≠ b)
  rw [mapOutcome_id] at h
  change _ ≤ MixedBlock.prob S.state _ _ (fun a b => lineAccept a t b = false)
  rw [h]
  apply prob_mono S.positive
  intro a b hBad
  cases hTest : lineAccept a t b
  · rfl
  · exact False.elim (hBad (accepts_implies_agrees C.labels l a t b hTest))

theorem loss_eq_avg (A : Finset Pt → POVM (Pt → F) ι) (B : Pt → POVM F κ) (ρ : Density) :
    MixedBlock.loss ρ lineLaw A B =
      𝔼 l : Line F s, avg l.val
        (fun x => MixedBlock.prob ρ (A l.val) (B x) (fun a b => a x ≠ b)) := by
  classical
  let R (l : Finset Pt) (x : Pt) := MixedBlock.prob ρ (A l) (B x) (fun a b => a x ≠ b)
  have hROW (l : Finset Pt) : (∑ x, queryWeight (lineLaw (F := F) (m := s)) (l, x) * R l x) =
      lineLaw l * avg l (R l) := by
    rw [avg, sum_div, mul_sum]
    calc
      _ = ∑ x, if x ∈ l then lineLaw l * (R l x / l.card) else 0 := by
        refine sum_congr rfl fun x _ => ?_
        unfold queryWeight
        split_ifs
        · simp only [div_eq_mul_inv, one_mul]
          ring
        · simp
      _ = _ := by rw [← sum_filter]; simp
  unfold MixedBlock.loss
  rw [Fintype.sum_prod_type]
  change (∑ l, ∑ x, queryWeight lineLaw (l, x) * R l x) = _
  simp_rw [hROW]
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_coe]
  unfold lineLaw
  rw [← sum_subset (subset_univ (lines (F := F) (m := s))) (fun l _ hl => by simp [hl])]
  have hsum : (∑ l : Line F s, avg l.val (R l.val)) = ∑ l ∈ lines, avg l (R l) := by
    rw [Finset.univ_eq_attach]
    exact sum_attach (lines (F := F) (m := s)) (fun l => avg l (R l))
  rw [hsum, sum_div]
  refine sum_congr rfl fun l hl => ?_
  rw [ite_eq_left hl]
  ring

theorem legalized_loss_le (j : Job F m ℓ) :
    MixedBlock.loss S.state lineLaw (leftWord C S j) (rightPoint S j) ≤
      𝔼 l : Line F s, 𝔼 t : F, rawLineReject C S j l t := by
  rw [loss_eq_avg]
  simp only [Fintype.expect_eq_sum_div_card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun l _ => ?_
  rw [← uniform_parameter C.labels]
  simp only [Fintype.expect_eq_sum_div_card]
  exact div_le_div_of_nonneg_right (sum_le_sum fun t _ => point_loss_le C S j l t) (by positivity)

theorem decode_first_line (hs : 1 ≤ s) (hq : 3200 * (s + 1) ≤ Fintype.card F)
    (j : Job F m ℓ) :
    MixedBlock.ThreeBounds S.state (code F s s) lineLaw (leftWord C S j) (rightPoint S j)
      (sharpBlockConstant 100) (𝔼 l : Line F s, 𝔼 t : F, rawLineReject C S j l t) := by
  obtain ⟨P, Q, hP, hQ, hPcode, hQcode, h₁, h₂, h₃⟩ :=
    sharp_line_absolute hs hq S.positive S.normalized _ _ (legal_leftWord C S j)
  have hK : 0 ≤ sharpBlockConstant 100 := by norm_num [sharpBlockConstant]
  have h := mul_le_mul_of_nonneg_left (legalized_loss_le C S j) hK
  exact ⟨P, Q, hP, hQ, hPcode, hQcode, h₁.trans h, h₂.trans h, h₃.trans h⟩

end Papers.LowTotalDegree.ProjectionPCPFirstLineDecode
