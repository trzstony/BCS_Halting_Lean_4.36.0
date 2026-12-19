module

public import Papers.LowTotalDegree.BCSHalting.RecoveryComparison
public import Papers.LowTotalDegree.BCSHalting.ThreeVariableLegalize
public import Papers.LowTotalDegree.BCSHalting.BinaryAffineExtraction
import Mathlib.Tactic

/-! Reading the binary repeated-game answers from the fixed-space affine
polynomial measurements (Section 9.3, Step 4). -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.RecoveryReadout

open Matrix Finset Cslib.Quantum StrategyMatrix RecoveryDistance RecoveryComparison
open MixedBlock (prob)
open scoped ComplexOrder MatrixOrder
open scoped Kronecker

variable {F I J : Type} [Field F] [Algebra (ZMod 2) F] [Fintype I] [Fintype J]

abbrev LeftCoeffs (F I : Type) := (I → F) × F × F
abbrev RightCoeffs (F J : Type) := (J → F) × F

noncomputable def traceBit (r x : F) : Bool :=
  decide (Algebra.trace (ZMod 2) F (r * x) ≠ 0)

private theorem bool_bit_add (a b : ZMod 2) :
    decide (a + b ≠ 0) = (decide (a ≠ 0) ^^ decide (b ≠ 0)) := by
  fin_cases a <;> fin_cases b <;> decide

theorem traceBit_add (r x y : F) : traceBit r (x + y) = (traceBit r x ^^ traceBit r y) := by
  simp only [traceBit, mul_add, map_add, bool_bit_add]

theorem traceBit_eq_false_iff (r x : F) :
    traceBit r x = false ↔ Algebra.trace (ZMod 2) F (r * x) = 0 := by
  simp [traceBit]

theorem traceBit_ne_iff_xor (a b : Bool) : a ≠ b ↔ (a ^^ b) = true := by
  cases a <;> cases b <;> decide

theorem traceBit_character (r x : F) :
    TraceCharacter.sign r x = if traceBit r x then -1 else 1 := by
  by_cases h : Algebra.trace (ZMod 2) F (r * x) = 0 <;>
    simp [TraceCharacter.sign, TraceCharacter.bitSign, traceBit, h]

theorem add_self_zero (v : F) : v + v = 0 := by
  have h := congrArg (algebraMap (ZMod 2) F) (show (1 : ZMod 2) + 1 = 0 by decide)
  rw [map_add, map_one, map_zero] at h
  rw [← one_mul v, ← add_mul, h, zero_mul]

noncomputable def left_trace (r : F) (h : I → F) (t : F) (a : LeftCoeffs F I) : Bool :=
  traceBit r (h ⬝ᵥ a.1 + t * a.2.1 + a.2.2)

noncomputable def right_trace (r : F) (s : J → F) (b : RightCoeffs F J) : Bool :=
  traceBit r (s ⬝ᵥ b.1 + b.2)

theorem rhs_trace (r : F) (s c : J → F) :
    comparisonRhs (r • c) s = traceBit r (s ⬝ᵥ c) := by
  unfold comparisonRhs traceBit
  rw [smul_dotProduct, dotProduct_comm c, smul_eq_mul]

/-- Cancellation of the uniform h and spare coordinate t. The only variable
part of the trace check is the dot product with the violation vector. -/
theorem endpoint_mismatch (L : Matrix J I F) (c s : J → F) (r t : F) (h : I → F)
    (a : LeftCoeffs F I) (b : RightCoeffs F J) :
    (traceBit r (s ⬝ᵥ c) ^^
      (left_trace r h t a ^^ left_trace r (h + Lᵀ *ᵥ s) (t + 1) a)) ≠ right_trace r s b ↔
      traceBit r (s ⬝ᵥ (L *ᵥ a.1 + c + b.1) + (a.2.1 + b.2)) = true := by
  have hh : (Lᵀ *ᵥ s) ⬝ᵥ a.1 = s ⬝ᵥ (L *ᵥ a.1) := by
    rw [dotProduct_mulVec, ← mulVec_transpose]
  have he :
      (s ⬝ᵥ c) + ((h ⬝ᵥ a.1 + t * a.2.1 + a.2.2) +
        ((h + Lᵀ *ᵥ s) ⬝ᵥ a.1 + (t + 1) * a.2.1 + a.2.2)) +
          (s ⬝ᵥ b.1 + b.2) =
        s ⬝ᵥ (L *ᵥ a.1 + c + b.1) + (a.2.1 + b.2) := by
    rw [add_dotProduct, hh, add_mul, one_mul, dotProduct_add, dotProduct_add]
    calc
      _ = (h ⬝ᵥ a.1 + h ⬝ᵥ a.1) + (t * a.2.1 + t * a.2.1) + (a.2.2 + a.2.2) +
          (s ⬝ᵥ (L *ᵥ a.1) + s ⬝ᵥ c + s ⬝ᵥ b.1 + (a.2.1 + b.2)) := by ring
      _ = _ := by simp only [add_self_zero, zero_add]
  rw [traceBit_ne_iff_xor]
  unfold left_trace right_trace
  rw [← traceBit_add, ← traceBit_add, ← traceBit_add, he]

section FiniteMask
variable [Fintype F] [DecidableEq J]

/-- On every nonzero trace slice, a nonzero coefficient vector gives exactly
half failures under the uniform s mask, irrespective of the affine offset. -/
theorem uniform_trace_half (r : F) (hr : r ≠ 0) (a : J → F) (ha : a ≠ 0) (d : F) :
    (∑ s : J → F, if traceBit r (s ⬝ᵥ a + d) = true then (1 : ℝ) else 0) /
      Fintype.card (J → F) = 1 / 2 := by
  have hc : (r • a : J → F) ≠ 0 := smul_ne_zero hr ha
  have hs (s : J → F) : TraceCharacter.sign r (s ⬝ᵥ a) =
      TraceCharacter.vectorSign (r • a) s := by
    rw [TraceCharacter.sign, TraceCharacter.vectorSign_dotProduct, smul_dotProduct,
      dotProduct_comm a, smul_eq_mul]
  have hz : ∑ s : J → F, TraceCharacter.sign r (s ⬝ᵥ a + d) = 0 := by
    simp only [TraceCharacter.sign_add, hs, ← sum_mul]
    have hk := TraceCharacter.sum_vectorSign (r • a)
    rw [ite_eq_right hc] at hk
    have hsum : (∑ s : J → F, TraceCharacter.vectorSign (r • a) s) = 0 := by
      convert hk using 1
      apply sum_congr _ fun _ _ => rfl
      ext s
      simp only [mem_univ]
    rw [hsum, zero_mul]
  have hcount (s : J → F) :
      TraceCharacter.sign r (s ⬝ᵥ a + d) =
        1 - 2 * (if traceBit r (s ⬝ᵥ a + d) = true then (1 : ℝ) else 0) := by
    rw [traceBit_character]
    cases traceBit r (s ⬝ᵥ a + d) <;> norm_num
  simp only [hcount, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, mul_one] at hz
  have hn : (Fintype.card (J → F) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply (div_eq_iff hn).mpr
  linarith only [hz]

end FiniteMask

omit [Fintype J] in
private theorem add_self_zero_vec (a : J → F) : a + a = 0 := by
  funext j
  exact add_self_zero (a j)

omit [Fintype J] in
theorem affine_residual_ne_zero (v b : J → F) (h : b ≠ v) : v + b ≠ 0 := by
  intro hh
  apply h
  calc
    b = v + (v + b) := by rw [← add_assoc, add_self_zero_vec, zero_add]
    _ = v := by rw [hh, add_zero]

variable {ι κ A B : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable [Fintype A] [Fintype B]

local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ

section Rejection
variable [Fintype F] [DecidableEq J]

open scoped Classical in
/-- Field coefficient violation costs at least half the probability in a
comparison slot, for every fixed nonzero r, h, and t. -/
theorem reject_field_le_trace {ρ : Density} (hρ : ρ.PosSemidef) (M : POVM A ι) (N : POVM B κ)
    (f : A → LeftCoeffs F I) (g : B → RightCoeffs F J) (L : Matrix J I F) (c : J → F)
    (r : F) (hr : r ≠ 0) (h : I → F) (t : F) :
    prob ρ M N (fun a b => (g b).1 ≠ L *ᵥ (f a).1 + c) ≤
      2 * ((∑ s : J → F, disagree ρ M N
        (fun a => traceBit r (s ⬝ᵥ c) ^^
          (left_trace r h t (f a) ^^ left_trace r (h + Lᵀ *ᵥ s) (t + 1) (f a)))
        (fun b => right_trace r s (g b))) / Fintype.card (J → F)) := by
  classical
  simp only [disagree, prob, sum_div, mul_sum]
  rw [sum_comm (s := (univ : Finset (J → F))) (t := (univ : Finset A))]
  refine sum_le_sum fun a _ => ?_
  rw [sum_comm (s := (univ : Finset (J → F))) (t := (univ : Finset B))]
  refine sum_le_sum fun b _ => ?_
  let mass : ℝ := ((M.effect a ⊗ₖ N.effect b) * ρ).trace.re
  have hm : 0 ≤ mass := pair_mass_nonneg hρ M N a b
  let u := L *ᵥ (f a).1 + c
  let v := (g b).1
  let d := (f a).2.1 + (g b).2
  let z (s : J → F) := if traceBit r (s ⬝ᵥ (u + v) + d) = true then (1 : ℝ) else 0
  have hv (s : J → F) : @ite ℝ
      ((traceBit r (s ⬝ᵥ c) ^^ (left_trace r h t (f a) ^^
        left_trace r (h + Lᵀ *ᵥ s) (t + 1) (f a))) ≠ right_trace r s (g b))
      (Classical.propDecidable _) mass 0 =
      z s * mass := by
    have he := endpoint_mismatch L c s r t h (f a) (g b)
    change _ ↔ traceBit r (s ⬝ᵥ (u + v) + d) = true at he
    by_cases hb' : traceBit r (s ⬝ᵥ (u + v) + d) = true
    · rw [ite_eq_left (he.mpr hb')]
      simp only [z, ite_eq_left hb', one_mul]
    · rw [ite_eq_right (fun hh => hb' (he.mp hh))]
      simp only [z, ite_eq_right hb', zero_mul]
  change @ite ℝ (v ≠ u) (Classical.propDecidable _) mass 0 ≤ _
  have hh :
      (∑ s : J → F, 2 * (@ite ℝ
        ((traceBit r (s ⬝ᵥ c) ^^ (left_trace r h t (f a) ^^
          left_trace r (h + Lᵀ *ᵥ s) (t + 1) (f a))) ≠ right_trace r s (g b))
        (Classical.propDecidable _) mass 0 / (Fintype.card (J → F) : ℝ))) =
        ∑ s : J → F, 2 * (z s * mass / (Fintype.card (J → F) : ℝ)) := by
    apply sum_congr rfl
    intro s _
    exact congrArg (fun k : ℝ => 2 * (k / (Fintype.card (J → F) : ℝ))) (hv s)
  rw [hh]
  calc
    _ ≤ 2 * (((∑ s, z s) / (Fintype.card (J → F) : ℝ)) * mass) := by
      by_cases hvu : v = u
      · rw [ite_eq_right (not_ne_iff.mpr hvu)]
        have hz (s : J → F) : 0 ≤ z s := by unfold z; split <;> norm_num
        exact mul_nonneg (by norm_num) (mul_nonneg
          (div_nonneg (sum_nonneg fun s _ => hz s) (Nat.cast_nonneg _)) hm)
      · rw [ite_eq_left hvu, show (∑ s, z s) / (Fintype.card (J → F) : ℝ) = 1 / 2 from
          uniform_trace_half r hr (u + v) (affine_residual_ne_zero u v hvu) d]
        ring_nf
        exact le_rfl
    _ = _ := by
      rw [sum_div, sum_mul, mul_sum]
      apply sum_congr rfl
      intro s _
      ring


end Rejection

/-- One binary linear readout, fixed before any question is seen. -/
theorem exists_readout : ∃ φ : F →ₗ[ZMod 2] ZMod 2, φ 1 = 1 := by
  exact Module.Projective.exists_dual_eq_one (ZMod 2) (one_ne_zero : (1 : F) ≠ 0)

omit [Fintype J] in
/-- A binary affine equation remains true after projecting its field answers
through any binary linear functional preserving one. -/
theorem binary_affine_preserved (φ : F →ₗ[ZMod 2] ZMod 2) (hφ : φ 1 = 1)
    (L : Matrix J I (ZMod 2)) (c : J → ZMod 2) (a : I → F) (b : J → F)
    (he : b = (fun i j => algebraMap (ZMod 2) F (L i j) : Matrix J I F) *ᵥ a +
      (fun j => algebraMap (ZMod 2) F (c j))) :
    (fun j => φ (b j)) = L *ᵥ (fun i => φ (a i)) + c := by
  funext j
  have hc : algebraMap (ZMod 2) F (c j) = (c j) • (1 : F) := by
    simp [Algebra.smul_def]
  change φ (b j) = (∑ i, L j i * φ (a i)) + c j
  have hb : b j = (∑ i, algebraMap (ZMod 2) F (L j i) * a i) +
      algebraMap (ZMod 2) F (c j) := by rw [he]; rfl
  rw [hb, hc, map_add, map_sum]
  simp only [← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul, hφ, mul_one]

/-- The coefficient pushforward really is projective on both original
spaces, and its binary loss is no larger than the field coefficient loss. -/
theorem grouped_coefficients [DecidableEq I] [DecidableEq J] {ρ : Density} (hρ : ρ.PosSemidef)
    (φ : F →ₗ[ZMod 2] ZMod 2) (hφ : φ 1 = 1)
    (M : POVM A ι) (N : POVM B κ) (hM : EndToEnd.IsProjPOVM M) (hN : EndToEnd.IsProjPOVM N)
    (f : A → I → F) (g : B → J → F) (L : Matrix J I (ZMod 2)) (c : J → ZMod 2) :
    let P := mapOutcome (fun a i => φ (f a i)) M
    let Q := mapOutcome (fun b j => φ (g b j)) N
    EndToEnd.IsProjPOVM P ∧ EndToEnd.IsProjPOVM Q ∧
      prob ρ P Q (fun a b => b ≠ L *ᵥ a + c) ≤
        prob ρ M N (fun a b => g b ≠
          (fun i j => algebraMap (ZMod 2) F (L i j) : Matrix J I F) *ᵥ f a +
            (fun j => algebraMap (ZMod 2) F (c j))) := by
  classical
  dsimp only
  refine ⟨mapOutcome_isProj _ M hM, mapOutcome_isProj _ N hN, ?_⟩
  rw [prob_map hρ]
  exact prob_mono hρ M N fun a b hab he =>
    hab (binary_affine_preserved φ hφ L c (f a) (g b) he)

end Papers.LowTotalDegree.BCSHalting.RecoveryReadout
