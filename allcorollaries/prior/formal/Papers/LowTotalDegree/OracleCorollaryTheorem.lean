module

public import Papers.LowTotalDegree.OracleCorollarySoundness
import Mathlib.Tactic

/-! Corollary "One oracle query": the exact α/(2(1+8K)) bound with the
verified revised line decoder. -/

@[expose] public section
namespace Papers.LowTotalDegree.OracleCorollary

open Matrix Finset Cslib.Quantum RevisedTensor
open scoped ComplexOrder MatrixOrder Kronecker

variable {I J C X A Msg R : Type}
  [Fintype I] [Fintype J] [Fintype C] [Fintype X] [Fintype A] [Fintype R]
  [DecidableEq I] [DecidableEq J] [DecidableEq X] [DecidableEq A]

local notation "D" => Matrix (I × J) (I × J) ℂ

omit [DecidableEq X] in
private theorem mixed_prob_nonneg {L R' : Type} [Fintype L] [Fintype R']
    {ρ : D} (hρ : ρ.PosSemidef) (P : POVM L I) (Q : POVM R' J)
    (bad : L → R' → Prop) : 0 ≤ MixedBlock.prob ρ P Q bad := by
  unfold MixedBlock.prob
  exact sum_nonneg fun a _ => sum_nonneg fun b _ => by
    split
    · exact born_nonneg hρ (P.posSemidef a).nonneg (Q.posSemidef b).nonneg
    · exact le_rfl

/-- Convert the two exact decoder guarantees into the one-query replacement
bound. The same original state is used before and after the replacement. -/
theorem decoded_replacement_bound {ρ : D} (hρ : ρ.PosSemidef)
    (w : C → ℝ) (hw : ∀ c, 0 ≤ w c) (hw1 : ∑ c, w c = 1)
    (x : C → X) (hx : UniformQuery w x)
    (P : POVM (X → A) I) (B : X → POVM A J) (Q : POVM (X → A) J)
    (ε : ℝ)
    (hPB : ∑ z, MixedBlock.prob ρ P (B z) (fun f a => f z ≠ a) / Fintype.card X ≤ ε)
    (hPQ : MixedBlock.prob ρ P Q (fun f g => f ≠ g) ≤ ε)
    (R' : C → A → Matrix I I ℂ) (hR : ∀ c a, 0 ≤ R' c a) (hR' : ∀ c a, R' c a ≤ 1) :
    √(rejection ρ w x R' (fun z => (evaluated Q z).effect)) ≤
      √(rejection ρ w x R' (fun z => (B z).effect)) + √(8 * ε) := by
  have h1 : ∑ c, w c * MixedBlock.prob ρ (evaluated P (x c)) (B (x c))
      (fun a b => a ≠ b) ≤ ε := by
    rw [uniform_query_average w x hx
      (fun z => MixedBlock.prob ρ (evaluated P z) (B z) (fun a b => a ≠ b))]
    simpa only [evaluated_bob_disagreement hρ] using hPB
  have h2 : ∑ c, w c * MixedBlock.prob ρ (evaluated P (x c)) (evaluated Q (x c))
      (fun a b => a ≠ b) ≤ ε := by
    calc
      _ ≤ ∑ c, w c * MixedBlock.prob ρ P Q (fun f g => f ≠ g) := by
        exact sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
          (evaluated_word_disagreement_le hρ P Q (x c)) (hw c)
      _ ≤ ε := by rw [← sum_mul, hw1, one_mul]; exact hPQ
  have hD := two_comparisons_bound hρ w hw x (evaluated P) B (evaluated Q) ε h1 h2
  exact (sqrt_rejection_replacement hρ w hw x R' hR hR' _ _
    (fun z a => ((B z).posSemidef a).nonneg)
    (fun z a => ((evaluated Q z).posSemidef a).nonneg)).trans (add_le_add le_rfl hD)

/-- The manuscript's final scalar Cauchy–Schwarz estimate. -/
theorem one_query_final_scalar {α u v K : ℝ}
    (hα : 0 ≤ α) (hu : 0 ≤ u) (hv : 0 ≤ v) (hK : 0 ≤ K)
    (h : √α ≤ √v + √(8 * (K * u))) :
    α / (2 * (1 + 8 * K)) ≤ (u + v) / 2 := by
  have hpos : (0 : ℝ) < 2 * (1 + 8 * K) := by positivity
  rw [div_le_iff₀ hpos]
  have hs := pow_le_pow_left₀ (Real.sqrt_nonneg α) h 2
  rw [Real.sq_sqrt hα, ← mul_assoc, Real.sqrt_mul (by positivity : 0 ≤ 8 * K)] at hs
  let a := √v
  let b := √u
  let t := √(8 * K)
  have ha : a ^ 2 = v := Real.sq_sqrt hv
  have hb : b ^ 2 = u := Real.sq_sqrt hu
  have ht : t ^ 2 = 8 * K := Real.sq_sqrt (by positivity)
  have hh : α ≤ (a + t * b)^2 := hs
  have hc : (a + t * b)^2 ≤ (1 + t ^ 2) * (a ^ 2 + b ^ 2) := by
    nlinarith [sq_nonneg (t * a - b)]
  rw [ha, hb, ht] at hc
  calc
    _ ≤ (1 + 8 * K) * (v + u) := hh.trans hc
    _ = _ := by ring

omit [DecidableEq A] in
/-- The abstract block/line decoder endpoint used in the corollary. A
transcript strategy is given by its actual prefix effects, and the original
classical verifier has the stated fixed-table guarantee. -/
theorem one_query_of_threeBounds {n : ℕ} {ρ : D} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (legal : Finset (X → A)) (μ : Finset X → ℝ) (hμ : IsPairLaw μ)
    (Line : Finset X → POVM (X → A) I) (B : X → POVM A J)
    (K : ℝ) (hK : 0 ≤ K)
    (decode : MixedBlock.ThreeBounds ρ legal μ Line B K (MixedBlock.loss ρ μ Line B))
    (w : C → ℝ) (hw : ∀ c, 0 ≤ w c) (hw1 : ∑ c, w c = 1)
    (x : C → X) (hx : UniformQuery w x) (next : C → History Msg R → Msg)
    (M : C → POVM (Fin n → R) I) (E : PrefixEffects Msg R I) (fallback : R)
    (hM : ∀ c t, (M c).effect t = E.effect (view next c (List.ofFn t)))
    (reject : C → (Fin n → R) → A → Bool) (α : ℝ) (hα : 0 ≤ α)
    (sound : FixedTableSoundness w x next reject legal α) :
    α / (2 * (1 + 8 * K)) ≤
      (MixedBlock.loss ρ μ Line B +
        ∑ c, w c * MixedBlock.prob ρ (M c) (B (x c)) (fun t a => reject c t a = true)) / 2 := by
  classical
  obtain ⟨P, Q, _, _, _, hQlegal, hPoint, hWord, _⟩ := decode
  let u := MixedBlock.loss ρ μ Line B
  let v := ∑ c, w c * MixedBlock.prob ρ (M c) (B (x c)) (fun t a => reject c t a = true)
  let R' := fun c => rejectionEffect (M c) (reject c)
  have hu : 0 ≤ u := sum_nonneg fun z _ =>
    mul_nonneg (FilterIteration.query_nonneg hμ z) (mixed_prob_nonneg hρ _ _ _)
  have hv : 0 ≤ v := sum_nonneg fun c _ => mul_nonneg (hw c) (mixed_prob_nonneg hρ _ _ _)
  have hvr : rejection ρ w x R' (fun z => (B z).effect) = v :=
    rejection_eq_transcript ρ w x M reject B
  have hrep := decoded_replacement_bound hρ w hw hw1 x hx P B Q (K * u) hPoint hWord R'
    (fun c => rejectionEffect_nonneg (M c) (reject c))
    (fun c => rejectionEffect_le_one (M c) (reject c))
  rw [hvr] at hrep
  have hsound := decoded_table_rejection_ge hρ hρ1 w x next M E fallback hM
    reject Q legal hQlegal α sound
  exact one_query_final_scalar hα hu hv hK ((Real.sqrt_le_sqrt hsound).trans hrep)

/-- The unconditional polynomial-line instantiation, using the verified
revised line theorem and its exact constant. -/
theorem one_query_absolute {F : Type} [Field F] [Fintype F] [DecidableEq F] {m d n : ℕ}
    (hm : 1 ≤ m) (hq : 3200 * (d + 1) ≤ Fintype.card F)
    {ρ : D} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (Line : Finset (Fin m → F) → POVM ((Fin m → F) → F) I)
    (B : (Fin m → F) → POVM F J)
    (hLegal : ∀ b, EndToEnd.lineLaw b ≠ 0 →
      ∀ g, ¬EndToEnd.Legal (EndToEnd.code F m d) b g → (Line b).effect g = 0)
    (w : C → ℝ) (hw : ∀ c, 0 ≤ w c) (hw1 : ∑ c, w c = 1)
    (x : C → (Fin m → F)) (hx : UniformQuery w x) (next : C → History Msg R → Msg)
    (M : C → POVM (Fin n → R) I) (E : PrefixEffects Msg R I) (fallback : R)
    (hM : ∀ c t, (M c).effect t = E.effect (view next c (List.ofFn t)))
    (reject : C → (Fin n → R) → F → Bool) (α : ℝ) (hα : 0 ≤ α)
    (sound : FixedTableSoundness w x next reject (EndToEnd.code F m d) α) :
    α / (2 * (1 + 8 * revisedConstant 100)) ≤
      (MixedBlock.loss ρ EndToEnd.lineLaw Line B +
        ∑ c, w c * MixedBlock.prob ρ (M c) (B (x c)) (fun t a => reject c t a = true)) / 2 :=
  one_query_of_threeBounds hρ hρ1 (EndToEnd.code F m d) EndToEnd.lineLaw
    (EndToEnd.lineLaw_isPairLaw hm) Line B (revisedConstant 100)
    (by norm_num [revisedConstant, tableConstant])
    (theorem11_absolute hm hq hρ hρ1 Line B hLegal) w hw hw1 x hx next M E fallback
    hM reject α hα sound

/-- Here the classical decoding hypothesis is supplied at the sharp minimum
field size of the revised theorem. -/
theorem one_query_classical {F : Type} [Field F] [Fintype F] [DecidableEq F] {m d n : ℕ}
    (hm : 1 ≤ m) (hq : 2 * d + 1 ≤ Fintype.card F) (Rdec : ℝ)
    (hcl : EndToEnd.Classical (EndToEnd.code F m d) EndToEnd.lineLaw Rdec)
    {ρ : D} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (Line : Finset (Fin m → F) → POVM ((Fin m → F) → F) I)
    (B : (Fin m → F) → POVM F J)
    (hLegal : ∀ b, EndToEnd.lineLaw b ≠ 0 →
      ∀ g, ¬EndToEnd.Legal (EndToEnd.code F m d) b g → (Line b).effect g = 0)
    (w : C → ℝ) (hw : ∀ c, 0 ≤ w c) (hw1 : ∑ c, w c = 1)
    (x : C → (Fin m → F)) (hx : UniformQuery w x) (next : C → History Msg R → Msg)
    (M : C → POVM (Fin n → R) I) (E : PrefixEffects Msg R I) (fallback : R)
    (hM : ∀ c t, (M c).effect t = E.effect (view next c (List.ofFn t)))
    (reject : C → (Fin n → R) → F → Bool) (α : ℝ) (hα : 0 ≤ α)
    (sound : FixedTableSoundness w x next reject (EndToEnd.code F m d) α) :
    α / (2 * (1 + 8 * revisedConstant (max 1 Rdec))) ≤
      (MixedBlock.loss ρ EndToEnd.lineLaw Line B +
        ∑ c, w c * MixedBlock.prob ρ (M c) (B (x c)) (fun t a => reject c t a = true)) / 2 := by
  have hmax : 0 ≤ max 1 Rdec := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  have hK : 0 ≤ revisedConstant (max 1 Rdec) := by
    unfold revisedConstant tableConstant
    positivity
  exact one_query_of_threeBounds hρ hρ1 (EndToEnd.code F m d) EndToEnd.lineLaw
    (EndToEnd.lineLaw_isPairLaw hm) Line B (revisedConstant (max 1 Rdec)) hK
    (theorem11_classical hm hq Rdec hcl hρ hρ1 Line B hLegal) w hw hw1 x hx next
    M E fallback hM reject α hα sound


end Papers.LowTotalDegree.OracleCorollary
