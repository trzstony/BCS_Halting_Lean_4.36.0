module

public import Papers.LowTotalDegree.BCSHalting.ALTClassProjectionBasis
public import Papers.LowTotalDegree.BCSHalting.ALTClassTransportFormula
import Mathlib.Tactic

/-! The physical frame gives the exact spanning family for the trace test. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTClassProjectionFrame

open Matrix ALTClassFrames ALTClassTransportFormula ALTFullFrameTransport
open CenterRankClassAlgebra CenterRankExpectation ALTClassProjectionBasis
open scoped ComplexOrder

variable {d C : Type} [Fintype d] [DecidableEq d] [Fintype C] [DecidableEq C]
variable (n r : C → ℕ)
local notation "M" => Matrix d d ℂ
abbrev UIndex := Σ c, Fin (n c) × Fin (n c)

def unitAt (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ) (a : UIndex n) : M :=
  units n r V a.1 a.2.1 a.2.2

theorem frame_expand
    (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ) (hg : Gram n r V)
    (hc : frame n r V * (frame n r V)ᴴ = 1) (Y : M)
    (hY : Y ∈ rankAlgebra n r (changeFrame (frame n r V) (frame_gram n r V hg) hc)) :
    ∃ c : UIndex n → ℂ, Y = ∑ a, c a • unitAt n r V a := by
  obtain ⟨X, rfl⟩ := (in_rankAlgebra n r _ _).mp hY
  refine ⟨fun a => X a.1 a.2.1 a.2.2, ?_⟩
  rw [CenterBlockRealTwirl.transported, changeFrame_apply, physical_units_formula,
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

theorem unitAt_mem
    (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ) (hg : Gram n r V)
    (hc : frame n r V * (frame n r V)ᴴ = 1) (a : UIndex n) :
    unitAt n r V a ∈ rankAlgebra n r (changeFrame (frame n r V) (frame_gram n r V hg) hc) := by
  classical
  let X : ∀ c, Matrix (Fin (n c)) (Fin (n c)) ℂ :=
    fun c => if h : c = a.1 then h.symm ▸ Matrix.single a.2.1 a.2.2 1 else 0
  refine (in_rankAlgebra n r _ _).mpr ⟨X, ?_⟩
  rw [CenterBlockRealTwirl.transported, changeFrame_apply, physical_units_formula,
    Finset.sum_eq_single a.1]
  · simp only [X, dite_eq_left rfl, Matrix.single_apply, ite_smul, one_smul, zero_smul]
    rw [Finset.sum_eq_single a.2.1]
    · simp only [eq_self, true_and, unitAt]
      rw [Finset.sum_eq_single a.2.2]
      · rw [ite_eq_left rfl]
      · intro j _ hj
        rw [ite_eq_right hj.symm]
      · simp
    · intro i _ hi
      exact Finset.sum_eq_zero fun j _ => by simp only [hi.symm, false_and, ite_false]
    · simp
  · intro c _ hc
    simp only [X, dite_eq_right hc, Matrix.zero_apply, zero_smul, Finset.sum_const_zero]
  · simp

omit [DecidableEq d] [Fintype C] [DecidableEq C] in
theorem unitAt_trace_gram
    (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ) (hg : Gram n r V)
    (a : UIndex n) : ((unitAt n r V a)ᴴ * unitAt n r V a).trace = (r a.1 : ℂ) := by
  rcases a with ⟨c, i, j⟩
  simp only [unitAt]
  rw [units_star, units_mul n r V hg, ite_eq_left rfl, units,
    Matrix.trace_mul_comm, hg.1, Matrix.trace_one, Fintype.card_fin]

omit [DecidableEq d] [Fintype C] [DecidableEq C] in
theorem unitAt_left_support
    (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ) (a : UIndex n)
    (P : M) (h : P * V a.1 a.2.1 = V a.1 a.2.1) :
    P * unitAt n r V a = unitAt n r V a := by
  unfold unitAt units
  rw [← Matrix.mul_assoc, h]

omit [DecidableEq d] [Fintype C] [DecidableEq C] in
theorem unitAt_right_support
    (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ) (a : UIndex n)
    (P : M) (hH : Pᴴ = P) (h : P * V a.1 a.2.2 = V a.1 a.2.2) :
    unitAt n r V a * P = unitAt n r V a := by
  have hh : (V a.1 a.2.2)ᴴ * P = (V a.1 a.2.2)ᴴ := by
    simpa only [Matrix.conjTranspose_mul, hH] using congrArg Matrix.conjTranspose h
  unfold unitAt units
  rw [Matrix.mul_assoc, hh]

omit [DecidableEq d] [Fintype C] [DecidableEq C] in
theorem unit_locations_injective {K : Type} (place : Slot n → K)
    (hp : Function.Injective place) :
    Function.Injective (fun a : UIndex n => (place ⟨a.1, a.2.1⟩, place ⟨a.1, a.2.2⟩)) := by
  rintro ⟨c, i, j⟩ ⟨d, k, l⟩ he
  have h₁ := hp (congrArg Prod.fst he)
  have h₂ := hp (congrArg Prod.snd he)
  obtain rfl : c = d := congrArg Sigma.fst h₁
  obtain rfl : i = k := by simpa only [Sigma.mk.injEq, heq_eq_eq, true_and] using h₁
  obtain rfl : j = l := by simpa only [Sigma.mk.injEq, heq_eq_eq, true_and] using h₂
  rfl

theorem actual_grouped_rectangle {K : Type} [∀ c, NeZero (r c)]
    (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ) (hg : Gram n r V)
    (hc : frame n r V * (frame n r V)ᴴ = 1)
    (P : K → M) (hH : ∀ i, (P i)ᴴ = P i) (hP : ∀ i j, i ≠ j → P i * P j = 0)
    (place : Slot n → K)
    (hV : ∀ c j, P (place ⟨c, j⟩) * V c j = V c j)
    (a : UIndex n)
    (hUnique : ∀ b : UIndex n, b ≠ a →
      (place ⟨a.1, a.2.1⟩, place ⟨a.1, a.2.2⟩) ≠
        (place ⟨b.1, b.2.1⟩, place ⟨b.1, b.2.2⟩)) (X : M)
    (hXl : P (place ⟨a.1, a.2.1⟩) * X = X) (hXr : X * P (place ⟨a.1, a.2.2⟩) = X) :
    ambient n r (changeFrame (frame n r V) (frame_gram n r V hg) hc) X =
      (((unitAt n r V a)ᴴ * X).trace / (r a.1 : ℂ)) • unitAt n r V a := by
  let loc (b : UIndex n) := (place ⟨b.1, b.2.1⟩, place ⟨b.1, b.2.2⟩)
  have hn : ((unitAt n r V a)ᴴ * unitAt n r V a).trace ≠ 0 := by
    rw [unitAt_trace_gram n r V hg a, Nat.cast_ne_zero]
    exact NeZero.ne _
  rw [← unitAt_trace_gram n r V hg a]
  refine eq_rect_single n r _ _ (frame_expand n r V hg hc) P hH hP loc
    (fun b => unitAt_left_support n r V b _ (hV _ _))
    (fun b => unitAt_right_support n r V b _ (hH _) (hV _ _))
    X a (unitAt_mem n r V hg hc a) hn hXl hXr hUnique

theorem actual_same_rectangle {K : Type} [∀ c, NeZero (r c)]
    (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ) (hg : Gram n r V)
    (hc : frame n r V * (frame n r V)ᴴ = 1)
    (P : K → M) (hH : ∀ i, (P i)ᴴ = P i) (hP : ∀ i j, i ≠ j → P i * P j = 0)
    (place : Slot n → K) (hp : Function.Injective place)
    (hV : ∀ c j, P (place ⟨c, j⟩) * V c j = V c j)
    (a : UIndex n) (X : M)
    (hXl : P (place ⟨a.1, a.2.1⟩) * X = X) (hXr : X * P (place ⟨a.1, a.2.2⟩) = X) :
    ambient n r (changeFrame (frame n r V) (frame_gram n r V hg) hc) X =
      (((unitAt n r V a)ᴴ * X).trace / (r a.1 : ℂ)) • unitAt n r V a := by
  let loc (b : UIndex n) := (place ⟨b.1, b.2.1⟩, place ⟨b.1, b.2.2⟩)
  have hn : ((unitAt n r V a)ᴴ * unitAt n r V a).trace ≠ 0 := by
    rw [unitAt_trace_gram n r V hg a, Nat.cast_ne_zero]
    exact NeZero.ne _
  rw [← unitAt_trace_gram n r V hg a]
  refine eq_rect_single n r _ _ (frame_expand n r V hg hc) P hH hP loc
    (fun b => unitAt_left_support n r V b _ (hV _ _))
    (fun b => unitAt_right_support n r V b _ (hH _) (hV _ _))
    X a (unitAt_mem n r V hg hc a) hn hXl hXr ?_
  intro b hb h
  exact hb ((unit_locations_injective n place hp h).symm)

theorem actual_missing_rectangle {K : Type} [∀ c, NeZero (r c)]
    (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ) (hg : Gram n r V)
    (hc : frame n r V * (frame n r V)ᴴ = 1)
    (P : K → M) (hH : ∀ i, (P i)ᴴ = P i) (hP : ∀ i j, i ≠ j → P i * P j = 0)
    (place : Slot n → K) (hV : ∀ c j, P (place ⟨c, j⟩) * V c j = V c j)
    (i j : K) (hmissing : ∀ a : UIndex n, (i, j) ≠ (place ⟨a.1, a.2.1⟩, place ⟨a.1, a.2.2⟩))
    (X : M) (hXl : P i * X = X) (hXr : X * P j = X) :
    ambient n r (changeFrame (frame n r V) (frame_gram n r V hg) hc) X = 0 :=
  eq_rect_zero n r _ _ (frame_expand n r V hg hc) P hH hP
    (fun b => (place ⟨b.1, b.2.1⟩, place ⟨b.1, b.2.2⟩))
    (fun b => unitAt_left_support n r V b _ (hV _ _))
    (fun b => unitAt_right_support n r V b _ (hH _) (hV _ _)) X i j hXl hXr hmissing

end Papers.LowTotalDegree.BCSHalting.ALTClassProjectionFrame
