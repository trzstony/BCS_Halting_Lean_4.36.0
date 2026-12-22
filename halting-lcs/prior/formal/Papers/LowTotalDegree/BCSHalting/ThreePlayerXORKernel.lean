module

public import Papers.LowTotalDegree.BCSHalting.ThreePlayerXORFolded
public import Papers.LowTotalDegree.BCSHalting.ThreePlayerXORNative
import Mathlib.Tactic

/-! Exact rational conditional kernel for the native XOR compiler. Its
alphabet sizes, repetition count and noise bias are fixed independently of
the input. Finite rational entries admit a common positive integer
denominator, so the lookup table need not do real arithmetic. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.ThreePlayerXORKernel

open ThreePlayerXORFolded ThreePlayerXORNormalize ThreePlayerXORSampler Cslib.BitString
open Finset

variable {A B E : Type}
  [Fintype A] [Fintype B] [Fintype E] [DecidableEq A] [DecidableEq B] [DecidableEq E]

noncomputable def rationalNoiseWeight (r : ℚ) (z : A → Bool) : ℚ :=
  ∏ a, if z a then (1 - r) / 2 else (1 + r) / 2

def ratSign (b : Bool) : ℚ := if b then -1 else 1

private theorem cast_ratSign (b : Bool) : (ratSign b : ℝ) = signVal b := by
  cases b <;> simp [ratSign]

omit [DecidableEq A] in
private theorem cast_noise (r : ℚ) (z : A → Bool) :
    (rationalNoiseWeight r z : ℝ) = noiseWeight (r : ℝ) z := by
  unfold rationalNoiseWeight noiseWeight
  rw [Rat.cast_prod]
  refine prod_congr rfl fun a _ => ?_
  split <;> norm_num

/-- Raw signed conditional mass for the one-edge experiment. -/
noncomputable def conditionalMass (π : A → B) (a₀ : A) (b₀ : B) (r : ℝ)
    (q : Displayed Unit a₀ b₀) : ℝ :=
  signedMass (displayed (fun _ => π) a₀ b₀) (originalWeight (fun _ => 1) r)
    (discardedSign (fun _ => π) a₀ b₀) q

/-- Literal signed conditional mass computed with rational arithmetic. -/
noncomputable def rationalConditionalMass (π : A → B) (a₀ : A) (b₀ : B) (r : ℚ)
    (q : Displayed Unit a₀ b₀) : ℚ :=
  ∑ t : Raw Unit A B, if displayed (fun _ => π) a₀ b₀ t = q then
    (((2 : ℚ) ^ Fintype.card A)⁻¹ * (((2 : ℚ) ^ Fintype.card B)⁻¹ *
      rationalNoiseWeight r t.2.2.2)) *
    (ratSign (t.2.1 a₀) * ratSign (t.2.2.1 b₀) * ratSign (third (fun _ => π) t a₀))
    else 0

theorem rationalConditionalMass_exact (π : A → B) (a₀ : A) (b₀ : B) (r : ℚ)
    (q : Displayed Unit a₀ b₀) :
    (rationalConditionalMass π a₀ b₀ r q : ℝ) = conditionalMass π a₀ b₀ r q := by
  unfold rationalConditionalMass conditionalMass signedMass
  rw [Rat.cast_sum]
  refine sum_congr rfl fun t _ => ?_
  split_ifs <;>
    norm_num [Rat.cast_mul, Rat.cast_inv, Rat.cast_pow, cubeNorm, cast_noise, cast_ratSign,
      originalWeight, discardedSign]

/-- Isolate one repeated projection edge before normalizing the retained
absolute signed mass. This proves that the fixed lookup can be used locally
on an edge without changing the global signed question distribution. -/
theorem signedMass_edge_factor (π : E → A → B) (p : E → ℝ)
    (a₀ : A) (b₀ : B) (r : ℝ) (e : E) (f : Rep a₀) (g : Rep b₀) (h : Rep a₀) :
    signedMass (displayed π a₀ b₀) (originalWeight p r)
      (discardedSign π a₀ b₀) (e, f, g, h) =
    p e * conditionalMass (π e) a₀ b₀ r ((), f, g, h) := by
  unfold conditionalMass signedMass
  simp only [Fintype.sum_prod_type]
  rw [sum_eq_single e]
  · simp only [Fintype.sum_unique, mul_sum]
    refine sum_congr rfl fun f' _ => sum_congr rfl fun g' _ => sum_congr rfl fun z _ => ?_
    simp only [displayed, Prod.mk.injEq, true_and, third, originalWeight, discardedSign, one_mul]
    split <;> ring
  · intro e' _ he
    simp [displayed, he]
  · simp

/-- A finite table of rationals has an exact, fixed, positive common
denominator. This is a compile-time table, not a hidden numerical oracle in
the polynomial-time reduction. -/
theorem exists_integer_table {I : Type} [Finite I] (c : I → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∃ n : I → ℤ, ∀ i, (n i : ℝ) / (D : ℝ) = (c i : ℝ) := by
  classical
  let := Fintype.ofFinite I
  let D := ∏ i, (c i).den
  let R (i : I) := ∏ j ∈ univ.erase i, (c j).den
  have hD : 0 < D := Finset.prod_pos fun i _ => (c i).den_pos
  refine ⟨D, hD, fun i => (c i).num * (R i : ℤ), ?_⟩
  intro i
  have hfac : (c i).den * R i = D := Finset.mul_prod_erase univ (fun j => (c j).den) (mem_univ i)
  have hden : (0 : ℝ) < (c i).den := by exact_mod_cast (c i).den_pos
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hfacR : ((c i).den : ℝ) * (R i : ℝ) = (D : ℝ) := by exact_mod_cast hfac
  rw [Int.cast_mul, Int.cast_natCast, div_eq_iff hDR.ne', ← hfacR, ← mul_assoc]
  congr 1
  exact (div_eq_iff hden.ne').mp (Rat.cast_def (c i)).symm

/-- A single integer denominator works for every projection and displayed
folded triple over the fixed alphabets. -/
theorem conditional_kernel_integer (a₀ : A) (b₀ : B) (r : ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∃ K : (A → B) → Displayed Unit a₀ b₀ → ℤ,
      ∀ π q, (K π q : ℝ) / (D : ℝ) = conditionalMass π a₀ b₀ (r : ℝ) q := by
  classical
  obtain ⟨D, hD, K, hK⟩ := exists_integer_table
    (fun a : (A → B) × Displayed Unit a₀ b₀ => rationalConditionalMass a.1 a₀ b₀ r a.2)
  exact ⟨D, hD, fun π q => K (π, q), fun π q => (hK (π, q)).trans
    (rationalConditionalMass_exact π a₀ b₀ r q)⟩

/-- If a raw signed table has a positive common denominator, the predicate
and normalized wire weights can be derived from its exact integer entries. -/
theorem normalized_cancel_denominator {I : Type} [Fintype I] (D : ℝ) (hD : 0 < D)
    (m : I → ℤ) (i : I) :
    |(m i : ℝ) / D| / (∑ j, |(m j : ℝ) / D|) =
      |(m i : ℝ)| / (∑ j, |(m j : ℝ)|) := by
  simp only [abs_div, abs_of_pos hD, ← sum_div]
  rw [div_div_div_cancel_right₀ hD.ne']

#print axioms signedMass_edge_factor
#print axioms conditional_kernel_integer
#print axioms normalized_cancel_denominator

/-- Per-edge integer weights for the repeated game are exactly the products
used by the wire constructor. -/
theorem repeated_weight_products {X Y A B : Type}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : QuantumParallelRepetition.Game X Y A B) (w : X → Y → ℕ) (D : ℕ)
    (hw : ∀ x y, G.questionWeight x y = (w x y : ℝ) / D)
    (k : ℕ) (xs : Fin k → X) (ys : Fin k → Y) :
    (G.repeat k).questionWeight xs ys = ((∏ i, w (xs i) (ys i) : ℕ) : ℝ) / (D : ℝ) ^ k := by
  rw [QuantumParallelRepetition.Game.repeat_questionWeight]
  simp only [hw, prod_div_distrib, prod_const, card_univ, Fintype.card_fin, Nat.cast_prod]

/-- Exact interpretation of each weighted integer wire row. The single
denominator is the sum of absolute integer weights, so it is also the
denominator of the signed Bell functional. -/
theorem normalized_integer_kernel (π : E → A → B) (a₀ : A) (b₀ : B) (r : ℚ)
    (w : E → ℕ) (W : ℕ) (hW : 0 < W) :
    ∃ K : (A → B) → Displayed Unit a₀ b₀ → ℤ,
      ∀ q : Displayed E a₀ b₀,
        let entry (q : Displayed E a₀ b₀) : ℤ := (w q.1 : ℤ) * K (π q.1) ((), q.2)
        foldedWeight (displayed π a₀ b₀)
          (originalWeight (fun e => (w e : ℝ) / W) (r : ℝ)) (discardedSign π a₀ b₀) q =
          |(entry q : ℝ)| / (∑ j, |(entry j : ℝ)|) := by
  obtain ⟨D, hD, K, hK⟩ := conditional_kernel_integer a₀ b₀ r
  refine ⟨K, fun q => ?_⟩
  let entry (q : Displayed E a₀ b₀) : ℤ := (w q.1 : ℤ) * K (π q.1) ((), q.2)
  have hDR : (0 : ℝ) < (W : ℝ) * (D : ℝ) :=
    mul_pos (by exact_mod_cast hW) (by exact_mod_cast hD)
  have heq (j : Displayed E a₀ b₀) :
      signedMass (displayed π a₀ b₀) (originalWeight (fun e => (w e : ℝ) / W) (r : ℝ))
        (discardedSign π a₀ b₀) j = (entry j : ℝ) / ((W : ℝ) * (D : ℝ)) := by
    rcases j with ⟨e, f, g, h⟩
    rw [signedMass_edge_factor, ← hK (π e) ((), f, g, h)]
    simp only [entry, Int.cast_mul, Int.cast_natCast]
    exact div_mul_div_comm ..
  simp only [foldedWeight, totalAbs, heq]
  exact normalized_cancel_denominator _ hDR entry q

#print axioms normalized_integer_kernel
#print axioms repeated_weight_products


/-- The exact fixed lookup table, in the native compiler's row datatype.
Every row represents precisely its conditional signed mass; no oracle is
consulted on a variable input. -/
theorem exists_native_kernel_table {P : Type} [Finite P] (a₀ : A) (b₀ : B) (r : ℚ)
    (projection : P → A → B) (code : P → List ℕ)
    (questionCode : Displayed Unit a₀ b₀ → ℕ × ℕ × ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∃ rows : List ThreePlayerXORNative.KernelRow,
      ∀ row, row ∈ rows ↔
        ∃ p q, row.1 = code p ∧ row.2.1 = questionCode q ∧
          (row.2.2 : ℝ) / (D : ℝ) = conditionalMass (projection p) a₀ b₀ (r : ℝ) q := by
  classical
  let := Fintype.ofFinite P
  obtain ⟨D, hD, K, hK⟩ := conditional_kernel_integer a₀ b₀ r
  let encode (u : P × Displayed Unit a₀ b₀) : ThreePlayerXORNative.KernelRow :=
    (code u.1, questionCode u.2, K (projection u.1) u.2)
  refine ⟨D, hD, univ.toList.map encode, fun row => ?_⟩
  simp only [List.mem_map, mem_toList, mem_univ, true_and]
  constructor
  · rintro ⟨⟨p, q⟩, rfl⟩
    exact ⟨p, q, rfl, rfl, hK (projection p) q⟩
  · rintro ⟨p, q, hp, hq, hrow⟩
    refine ⟨(p, q), ?_⟩
    have hD0 : (D : ℝ) ≠ 0 := by positivity
    have hnR : (K (projection p) q : ℝ) = (row.2.2 : ℝ) := by
      have hquot := (hK (projection p) q).trans hrow.symm
      exact (div_left_inj₀ hD0).mp hquot
    have hn : K (projection p) q = row.2.2 := by exact_mod_cast hnR
    exact Prod.ext hp.symm (Prod.ext hq.symm hn)

#print axioms exists_native_kernel_table

end Papers.LowTotalDegree.BCSHalting.ThreePlayerXORKernel
