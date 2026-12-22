module

public import Papers.LowTotalDegree.BCSHalting.RecoveryLineConditioning
import Mathlib.Tactic

/-! Exact geometry of the Step 1 punctured line word: the point and
slope-only slices, uniform conditioning, and the public names they issue. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.RecoveryStepOneGeometry

open Finset LocalVerifierSampler RecoveryMaskMarginals RecoveryLineConditioning
open scoped BigOperators

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

local notation "NZ" => ThreeVariableVerifierCore.TraceIndex F

/-- The private slope address of a nonzero slope index. -/
def slopeIndex (w : NZ) : Index F :=
  ⟨(0, w.val), fun h => w.property (congrArg Prod.snd h)⟩

def decodeIndex (i : Index F) : (NZ × F) ⊕ NZ :=
  if h : i.val.1 = 0 then
    .inr ⟨i.val.2, fun he => i.property (Prod.ext h he)⟩
  else .inl (⟨i.val.1, h⟩, i.val.2 / i.val.1)

/-- All punctured indices partition exactly into the point slice indexed
by (r,z), and the slope-only slice indexed by a nonzero w. -/
def indexSplit : ((NZ × F) ⊕ NZ) ≃ Index F where
  toFun := Sum.elim (fun a => pointIndex a.1 a.2) slopeIndex
  invFun := decodeIndex
  left_inv := by
    rintro (⟨r, z⟩ | w)
    · simp only [Sum.elim_inl, decodeIndex, pointIndex, dite_eq_right r.property,
        mul_div_cancel_left₀ z r.property]
    · change decodeIndex (slopeIndex w) = Sum.inr w
      unfold decodeIndex
      have hw : (slopeIndex w).val.1 = 0 := rfl
      rw [dite_eq_left hw]
      rfl
  right_inv i := by
    by_cases hi : i.val.1 = 0
    · simp only [decodeIndex, dite_eq_left hi, Sum.elim_inr, slopeIndex]
      exact Subtype.ext (Prod.ext hi.symm rfl)
    · simp only [decodeIndex, dite_eq_right hi, Sum.elim_inl, pointIndex]
      apply Subtype.ext
      refine Prod.ext rfl ?_
      change i.val.1 * (i.val.2 / i.val.1) = i.val.2
      rw [mul_comm, div_mul_cancel₀ _ hi]

theorem address_slopeIndex {n : ℕ} (l : Line F n) (w : NZ) :
    address l (slopeIndex w) = .inr w := by
  unfold address
  have hw : (slopeIndex w).val.1 = 0 := rfl
  rw [dite_eq_left hw]
  rfl

theorem index_card_factor :
    (Fintype.card (Index F) : ℝ) = Fintype.card NZ * ((Fintype.card F : ℝ) + 1) := by
  have h := Fintype.card_congr (indexSplit (F := F))
  rw [Fintype.card_sum, Fintype.card_prod] at h
  rw [← h, Nat.cast_add, Nat.cast_mul]
  ring

private theorem sum_eq_card_mul_expect {T : Type} [Fintype T] [Nonempty T] (f : T → ℝ) :
    (∑ x, f x) = (Fintype.card T : ℝ) * (𝔼 x, f x) := by
  rw [expect_eq_inv_sum, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
    one_mul]

/-- Exact uniform law of a punctured word: the point slice has weight
q/(q+1), with independent uniform nonzero trace and uniform parameter;
the remaining 1/(q+1) is the private slope slice. -/
theorem expect_index_split (f : Index F → ℝ) :
    (𝔼 i, f i) =
      ((Fintype.card F : ℝ) / ((Fintype.card F : ℝ) + 1)) *
        (𝔼 r : NZ, 𝔼 z : F, f (pointIndex r z)) +
      (1 / ((Fintype.card F : ℝ) + 1)) * (𝔼 w : NZ, f (slopeIndex w)) := by
  let : Nonempty NZ := ⟨⟨1, one_ne_zero⟩⟩
  have he := Fintype.expect_equiv (indexSplit (F := F)) (fun i => f (indexSplit i)) f
    (fun _ => rfl)
  rw [← he, expect_eq_inv_sum, Fintype.sum_sum_type]
  change (Fintype.card ((NZ × F) ⊕ NZ) : ℝ)⁻¹ *
    ((∑ p : NZ × F, f (pointIndex p.1 p.2)) + (∑ w : NZ, f (slopeIndex w))) = _
  rw [Fintype.card_congr (indexSplit (F := F)), index_card_factor,
    sum_eq_card_mul_expect (fun p : NZ × F => f (pointIndex p.1 p.2)),
    sum_eq_card_mul_expect (fun w : NZ => f (slopeIndex w)),
    RecoveryMaskMarginals.expect_product, Fintype.card_prod, Nat.cast_mul]
  have hn : (Fintype.card NZ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hq : (Fintype.card F : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- The exact inverse slice weight in the paper, rather than just the
coarser upper bound two used in the final error budget. -/
theorem condition_nonzero_exact (f : Index F → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (𝔼 r : NZ, 𝔼 z : F, f (pointIndex r z)) ≤
      (((Fintype.card F : ℝ) + 1) / (Fintype.card F : ℝ)) * (𝔼 i, f i) := by
  let q : ℝ := Fintype.card F
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  let m : ℝ := 𝔼 r : NZ, 𝔼 z : F, f (pointIndex r z)
  let s : ℝ := 𝔼 w : NZ, f (slopeIndex w)
  have hs : 0 ≤ s := by
    dsimp only [s]
    rw [expect_eq_inv_sum]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sum_nonneg fun _ _ => hf _)
  rw [expect_index_split]
  change m ≤ ((q + 1) / q) * ((q / (q + 1)) * m + (1 / (q + 1)) * s)
  have hq₁ : q + 1 ≠ 0 := by positivity
  have he : ((q + 1) / q) * ((q / (q + 1)) * m + (1 / (q + 1)) * s) = m + s / q := by
    field_simp [hq.ne', hq₁]
  rw [he]
  exact le_add_of_nonneg_right (div_nonneg hs hq.le)

omit [DecidableEq F] in
/-- The exact conditioning cost implies the coarse factor two used by the
subsequent local-decoder bound. -/
theorem condition_nonzero_factor_le_two :
    ((Fintype.card F : ℝ) + 1) / (Fintype.card F : ℝ) ≤ 2 := by
  have hq : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hq₀ : (0 : ℝ) < Fintype.card F := by linarith
  apply (div_le_iff₀ hq₀).mpr
  linarith

/-- Each of the three checked slots names a different actual variable
for any injective public naming scheme. -/
theorem public_triple_distinct [CharP F 2] {n : ℕ} {V : Type} (l : Line F n)
    (p : DistinctPair F)
    (name : ((Fin n → F) × NZ) ⊕ NZ → V) (hn : Function.Injective name) :
    Function.Injective fun i : Fin 3 => name (address l (entry p i)) :=
  hn.comp ((address_injective l).comp (entry_injective p))

end Papers.LowTotalDegree.BCSHalting.RecoveryStepOneGeometry
