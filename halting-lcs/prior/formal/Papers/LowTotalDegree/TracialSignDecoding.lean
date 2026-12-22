module

public import Papers.LowTotalDegree.TracialSpectral
import Mathlib.Tactic

/-!
# From a joint sign prediction to a pointwise symbol prediction

The first estimate decodes each row of a table of signs by nearest weighted Hamming distance.
The sign comparison is performed on actual POVMs and uses the matrix Gram inequality.
-/

@[expose] public section

namespace Papers.LowTotalDegree.TracialSignDecoding

open Matrix Finset Real
open scoped MatrixOrder ComplexOrder

/-- Numeric mismatch indicator used for finite expectations. -/
noncomputable def mismatch {V : Type*} [DecidableEq V] (a b : V) : ℝ :=
  if a = b then 0 else 1

lemma mismatch_nonneg {V : Type*} [DecidableEq V] (a b : V) : 0 ≤ mismatch a b := by
  unfold mismatch
  split_ifs <;> norm_num

lemma mismatch_symm {V : Type*} [DecidableEq V] (a b : V) :
    mismatch a b = mismatch b a := by
  simp only [mismatch, eq_comm]

lemma mismatch_triangle {V : Type*} [DecidableEq V] (a b c : V) :
    mismatch a c ≤ mismatch a b + mismatch b c := by
  by_cases hab : a = b
  · subst b; simp [mismatch]
  · by_cases hbc : b = c
    · subst c; simp [mismatch]
    · simp [mismatch, hab, hbc]
      split_ifs <;> norm_num

/-- A sign encoded by a bit. -/
noncomputable def signed (b : Bool) : ℝ := if b then 1 else -1

lemma mismatch_eq_sign (a b : Bool) :
    mismatch a b = (1 - signed a * signed b) / 2 := by
  cases a <;> cases b <;> norm_num [mismatch, signed]

/-- A probability-weighted Hamming distance between two sign strings. -/
noncomputable def signDist {T : Type*} [Fintype T] (ρ : T → ℝ) (u v : T → Bool) : ℝ :=
  ∑ σ, ρ σ * mismatch (u σ) (v σ)

lemma signDist_triangle {T : Type*} [Fintype T] (ρ : T → ℝ) (hρ : ∀ σ, 0 ≤ ρ σ)
    (u v w : T → Bool) : signDist ρ u w ≤ signDist ρ u v + signDist ρ v w := by
  unfold signDist
  rw [← sum_add_distrib]
  exact sum_le_sum fun σ _ => by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (mismatch_triangle (u σ) (v σ) (w σ)) (hρ σ)

lemma signDist_symm {T : Type*} [Fintype T] (ρ : T → ℝ) (u v : T → Bool) :
    signDist ρ u v = signDist ρ v u := by
  unfold signDist
  exact sum_congr rfl fun σ _ => by rw [mismatch_symm]

lemma signDist_orthogonal {T C : Type*} [Fintype T] [DecidableEq C] (ρ : T → ℝ)
    (hρ1 : ∑ σ, ρ σ = 1) (tags : C → T → Bool)
    (hortho : ∀ c c', ∑ σ, ρ σ * (signed (tags c σ) * signed (tags c' σ)) =
      if c = c' then 1 else 0) {c c' : C} (h : c ≠ c') :
    signDist ρ (tags c) (tags c') = 1 / 2 := by
  simp only [signDist, mismatch_eq_sign]
  calc
    _ = ((∑ σ, ρ σ) - ∑ σ, ρ σ * (signed (tags c σ) * signed (tags c' σ))) / 2 := by
      rw [← sum_sub_distrib, Finset.sum_div]
      exact sum_congr rfl fun σ _ => by ring
    _ = _ := by simp [hρ1, hortho, h]

/-- A nearest symbol exists, and a wrong decoded symbol costs at least one quarter in expected
sign disagreement. -/
theorem exists_nearest_symbol {T C : Type*} [Fintype T] [Finite C] [DecidableEq C] [Nonempty C]
    (ρ : T → ℝ) (hρ : ∀ σ, 0 ≤ ρ σ) (hρ1 : ∑ σ, ρ σ = 1) (tags : C → T → Bool)
    (hortho : ∀ c c', ∑ σ, ρ σ * (signed (tags c σ) * signed (tags c' σ)) =
      if c = c' then 1 else 0) (w : T → Bool) :
    ∃ a : C, ∀ c, mismatch a c ≤ 4 * signDist ρ (tags c) w := by
  let := Fintype.ofFinite C
  obtain ⟨a, _, ha⟩ := exists_min_image univ (fun c : C => signDist ρ w (tags c)) univ_nonempty
  refine ⟨a, fun c => ?_⟩
  by_cases h : a = c
  · simp only [mismatch, h, ite_true]
    exact mul_nonneg (by norm_num) (sum_nonneg fun σ _ =>
      mul_nonneg (hρ σ) (mismatch_nonneg (tags c σ) (w σ)))
  have hag := signDist_orthogonal ρ hρ1 tags hortho (Ne.symm h)
  have htri := signDist_triangle ρ hρ (tags c) w (tags a)
  have hmin := ha c (mem_univ c)
  rw [signDist_symm ρ w (tags c)] at hmin
  simp only [mismatch, h, ite_false]
  linarith

/-- The actual operator sign error against Alice is bounded by twice the agreement errors on
the two edges through Bob's original binary observables. -/
theorem averaged_sign_transfer {n Q : Type*} [Fintype n] [DecidableEq n] [Fintype Q]
    {X : Matrix n n ℂ} (hX : X.PosSemidef) (q : Q → ℝ) (hq : ∀ i, 0 ≤ q i)
    (A H G : Q → Bool → Matrix n n ℂ)
    (hA : ∀ i, Comparison.IsPOVM (A i)) (hH : ∀ i, Comparison.IsPOVM (H i))
    (hG : ∀ i, Comparison.IsPOVM (G i)) {e b : ℝ}
    (hAH : ∑ i, q i * Comparison.dsq X (A i) (H i) ≤ e)
    (hHG : ∑ i, q i * Comparison.dsq X (H i) (G i) ≤ b / 2) :
    ∑ i, q i * Comparison.dsq X (A i) (G i) ≤ 2 * e + b := by
  have hp (i : Q) : Comparison.dsq X (A i) (G i) ≤
      2 * (Comparison.dsq X (A i) (H i) + Comparison.dsq X (H i) (G i)) := by
    have ht := Comparison.gram_lemma_triangle hX (hA i) (hH i) (hG i)
    have hsq := pow_le_pow_left₀ (sqrt_nonneg _) ht 2
    rw [sq_sqrt (Comparison.dsq_nonneg hX (hA i) (hG i))] at hsq
    nlinarith [sq_nonneg (√(Comparison.dsq X (A i) (H i)) - √(Comparison.dsq X (H i) (G i))),
      sq_sqrt (Comparison.dsq_nonneg hX (hA i) (hH i)),
      sq_sqrt (Comparison.dsq_nonneg hX (hH i) (hG i))]
  calc
    _ ≤ ∑ i, q i * (2 * (Comparison.dsq X (A i) (H i) + Comparison.dsq X (H i) (G i))) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hp i) (hq i)
    _ = 2 * ((∑ i, q i * Comparison.dsq X (A i) (H i)) +
        ∑ i, q i * Comparison.dsq X (H i) (G i)) := by
      rw [← sum_add_distrib, Finset.mul_sum]
      exact sum_congr rfl fun i _ => by ring
    _ ≤ _ := by linarith

section Correlation

variable {n Q L : Type*} [Fintype n] [DecidableEq n] [Fintype Q] [Fintype L] [Nonempty n]

/-- The signed observable associated with a binary POVM. -/
def bitObservable (M : Bool → Matrix n n ℂ) : Matrix n n ℂ := M true - M false

/-- The binary disagreement on the tracial vector is half one minus correlation. -/
lemma tracial_dsq_bits {M N : Bool → Matrix n n ℂ} (hM : Comparison.IsPOVM M)
    (hN : Comparison.IsPOVM N) :
    Comparison.dsq (1 : Matrix n n ℂ) M N / Fintype.card n =
      (1 - (bitObservable M * bitObservable N).trace.re / Fintype.card n) / 2 := by
  have hM1 := hM.2
  have hN1 := hN.2
  rw [Fintype.sum_bool] at hM1 hN1
  have hprod : (M true + M false) * (N true + N false) = 1 := by
    rw [hM1, hN1, Matrix.one_mul]
  have hId : bitObservable M * bitObservable N + 1 =
      M true * N true + M false * N false + (M true * N true + M false * N false) := by
    unfold bitObservable
    rw [← hprod]
    noncomm_ring
  have ht := congrArg (fun Z : Matrix n n ℂ => Z.trace.re) hId
  have hn : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [trace_add, trace_one, Complex.add_re, Complex.natCast_re] at ht
  simp only [Comparison.dsq, Fintype.sum_bool, Matrix.mul_one, trace_one,
    Complex.natCast_re]
  field_simp
  linarith

omit [DecidableEq n] [Fintype n] [Fintype Q] [Nonempty n] in
/-- Grouping a table POVM by its bit at a query gives the expected signed matrix sum. -/
lemma bitObservable_group (ev : Q → L → Bool) (G : L → Matrix n n ℂ) (i : Q) :
    bitObservable (Merge.group ev G i) = ∑ w, (signed (ev i w) : ℂ) • G w := by
  simp only [bitObservable, Merge.group, Finset.sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun w _ => ?_
  cases ev i w <;> simp [signed]

omit [Fintype L] [Nonempty n] in
lemma bitObservable_Pj (S : Joint.Setup n Q) (i : Q) :
    bitObservable (S.Pj i) = S.B i := by
  simp only [bitObservable, Joint.Setup.Pj, Joint.sgn, ite_true, Bool.false_eq_true, ite_false,
    Complex.ofReal_one, one_smul, Complex.ofReal_neg, neg_smul]
  module

/-- The joint table's tracial correlation. Only the relevant bit of each outcome is scored. -/
noncomputable def jointCorrelation (S : Joint.Setup n Q) (ev : Q → L → Bool)
    (G : L → Matrix n n ℂ) : ℝ :=
  ∑ i, S.ν i * ((∑ w, signed (ev i w) * (S.B i * G w).trace.re) / Fintype.card n)

/-- The joint table's sign disagreement against Bob is exactly half its correlation deficit. -/
lemma joint_dsq_eq_deficit (S : Joint.Setup n Q) (ev : Q → L → Bool)
    {G : L → Matrix n n ℂ} (hG : Comparison.IsPOVM G) :
    ∑ i, S.ν i * (Comparison.dsq (1 : Matrix n n ℂ) (S.Pj i) (Merge.group ev G i) /
      Fintype.card n) = (1 - jointCorrelation S ev G) / 2 := by
  classical
  have hP (i : Q) : Comparison.IsPOVM (S.Pj i) := ⟨S.Pj_psd i, S.sum_Pj i⟩
  have hpt (i : Q) :
      Comparison.dsq (1 : Matrix n n ℂ) (S.Pj i) (Merge.group ev G i) / Fintype.card n =
       (1 - (∑ w, signed (ev i w) * (S.B i * G w).trace.re) / Fintype.card n) / 2 := by
    rw [tracial_dsq_bits (hP i) (Merge.group_isPOVM ev hG i), bitObservable_Pj, bitObservable_group,
      Finset.mul_sum, trace_sum]
    simp only [Matrix.mul_smul, trace_smul, Complex.re_sum, smul_eq_mul, Complex.re_ofReal_mul]
  simp only [hpt, jointCorrelation, ← mul_div_assoc]
  rw [← Finset.sum_div]
  congr 1
  simp only [mul_sub, mul_one, sum_sub_distrib, S.ν_sum, mul_div_assoc]

/-- The operator bridge from joint correlation to Alice/table sign error, with the exact
coefficient `2e + b`. The only input from the joint-measurement theorem is its correlation
deficit bound `b` for the table POVM. -/
theorem joint_sign_transfer (S : Joint.Setup n Q) (ev : Q → L → Bool)
    (A : Q → Bool → Matrix n n ℂ) (hA : ∀ i, Comparison.IsPOVM (A i))
    {G : L → Matrix n n ℂ} (hG : Comparison.IsPOVM G) {e b : ℝ}
    (he : ∑ i, S.ν i * (Comparison.dsq (1 : Matrix n n ℂ) (A i) (S.Pj i) /
      Fintype.card n) ≤ e)
    (hb : 1 - jointCorrelation S ev G ≤ b) :
    ∑ i, S.ν i * (Comparison.dsq (1 : Matrix n n ℂ) (A i) (Merge.group ev G i) /
      Fintype.card n) ≤ 2 * e + b := by
  classical
  have hn : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have h1 : ∑ i, S.ν i * (Comparison.dsq (1 : Matrix n n ℂ) (S.Pj i) (Merge.group ev G i) /
      Fintype.card n) ≤ b / 2 := by rw [joint_dsq_eq_deficit S ev hG]; linarith
  simp only [← mul_div_assoc, ← Finset.sum_div] at he h1 ⊢
  have ha := (div_le_iff₀ hn).mp he
  have hc := (div_le_iff₀ hn).mp h1
  apply (div_le_iff₀ hn).mpr
  have ht := averaged_sign_transfer (Matrix.PosSemidef.one (n := n) (R := ℂ)) S.ν S.ν_nonneg
    A S.Pj (Merge.group ev G) hA (fun i => ⟨S.Pj_psd i, S.sum_Pj i⟩)
    (Merge.group_isPOVM ev hG) ha (b := b * Fintype.card n) (by linarith)
  linarith

end Correlation

section SymbolBridge

variable {n G L C Q T : Type*} [Fintype n] [DecidableEq n] [Fintype G] [Fintype L]
  [Fintype C] [DecidableEq C]

/-- Expansion of tracial disagreement for two readouts of word POVMs. This retains the joint
`(g,w)` mass explicitly, so sampling a sign later does not change the joint law. -/
lemma tracial_dsq_group_expand (A : G → Matrix n n ℂ) (B : L → Matrix n n ℂ)
    (hA : Comparison.IsPOVM A) (hB : Comparison.IsPOVM B) (g : G → C) (w : L → C) :
    Comparison.dsq (1 : Matrix n n ℂ) (Merge.group (fun (_ : Unit) => g) A ())
      (Merge.group (fun (_ : Unit) => w) B ()) =
      ∑ a, ∑ b, mismatch (g a) (w b) * (A a * B b).trace.re := by
  let p (a : G) (b : L) := (A a * B b).trace.re
  have ht : ∑ a, ∑ b, p a b = Fintype.card n := by
    simp only [p, ← Complex.re_sum, ← trace_sum, ← Finset.mul_sum, hB.2, Matrix.mul_one,
      hA.2, trace_one, Complex.natCast_re]
  have hmatch : ∑ c, ((∑ a ∈ univ.filter (fun a => g a = c), A a) *
      (∑ b ∈ univ.filter (fun b => w b = c), B b)).trace.re =
      ∑ a, ∑ b, if g a = w b then p a b else 0 := by
    simp only [Finset.sum_mul, trace_sum, Complex.re_sum]
    simp only [Finset.mul_sum, trace_sum, Complex.re_sum, p]
    calc
      _ = ∑ c, ∑ a ∈ univ.filter (fun a => g a = c),
          ∑ b, if g a = w b then (A a * B b).trace.re else 0 := by
        refine sum_congr rfl fun c _ => sum_congr rfl fun a ha => ?_
        simp only [sum_filter]
        exact sum_congr rfl fun b _ => by
          rw [(mem_filter.mp ha).2]
          exact ite_congr (propext eq_comm) (fun _ => rfl) (fun _ => rfl)
      _ = _ := sum_fiberwise _ _ _
  simp only [Comparison.dsq, Merge.group, Matrix.mul_one, trace_one, Complex.natCast_re, hmatch]
  rw [← ht, ← sum_sub_distrib]
  exact sum_congr rfl fun a _ => by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun b _ => by by_cases h : g a = w b <;> simp [mismatch, h, p]

/-- The actual word POVM can be grouped by a deterministically decoded symbol for each query.
The resulting operator error costs at most four times the sign error. -/
theorem exists_symbol_readout {K : Type*} [Nonempty C] [Fintype T]
    (ρ : T → ℝ) (hρ : ∀ σ, 0 ≤ ρ σ) (hρ1 : ∑ σ, ρ σ = 1) (tags : C → T → Bool)
    (hortho : ∀ c c', ∑ σ, ρ σ * (signed (tags c σ) * signed (tags c' σ)) =
      if c = c' then 1 else 0)
    (A : Q → G → Matrix n n ℂ) (hA : ∀ i, Comparison.IsPOVM (A i))
    (B : L → Matrix n n ℂ) (hB : Comparison.IsPOVM B)
    (a : Q → G → C) (key : Q → K) (pred : K → L → T → Bool) :
    ∃ decode : K → L → C, ∀ i,
      Comparison.dsq (1 : Matrix n n ℂ) (Merge.group a (A i) i)
        (Merge.group (fun q => decode (key q)) B i) ≤
      4 * ∑ σ, ρ σ * Comparison.dsq (1 : Matrix n n ℂ)
        (Merge.group (fun q g => tags (a q g) σ) (A i) i)
        (Merge.group (fun q w => pred (key q) w σ) B i) := by
  classical
  choose decode hd using fun (k : K) (w : L) =>
    exists_nearest_symbol ρ hρ hρ1 tags hortho (pred k w)
  refine ⟨decode, fun i => ?_⟩
  let p (g : G) (w : L) := (A i g * B w).trace.re
  have hp (g : G) (w : L) : 0 ≤ p g w :=
    Comparison.re_trace_mul_nonneg ((hA i).1 g) (hB.1 w)
  have heq₁ : Comparison.dsq (1 : Matrix n n ℂ) (Merge.group a (A i) i)
      (Merge.group (fun q => decode (key q)) B i) =
      ∑ g, ∑ w, mismatch (a i g) (decode (key i) w) * p g w :=
    tracial_dsq_group_expand (A i) B (hA i) hB (a i) (decode (key i))
  have heq₂ (σ : T) : Comparison.dsq (1 : Matrix n n ℂ)
        (Merge.group (fun q g => tags (a q g) σ) (A i) i)
        (Merge.group (fun q w => pred (key q) w σ) B i) =
      ∑ g, ∑ w, mismatch (tags (a i g) σ) (pred (key i) w σ) * p g w :=
    tracial_dsq_group_expand (A i) B (hA i) hB (fun g => tags (a i g) σ) (fun w => pred (key i) w σ)
  rw [heq₁]
  simp only [heq₂]
  calc
    _ ≤ ∑ g, ∑ w, (4 * signDist ρ (tags (a i g)) (pred (key i) w)) * p g w := by
      refine sum_le_sum fun g _ => sum_le_sum fun w _ => mul_le_mul_of_nonneg_right ?_ (hp g w)
      rw [mismatch_symm]
      exact hd (key i) w (a i g)
    _ = _ := by
      let f (g : G) (w : L) (σ : T) :=
        4 * ρ σ * (mismatch (tags (a i g) σ) (pred (key i) w σ) * p g w)
      calc
        _ = ∑ g, ∑ w, ∑ σ, f g w σ := by
          simp only [signDist, Finset.mul_sum, Finset.sum_mul, f]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
        _ = ∑ g, ∑ σ, ∑ w, f g w σ := sum_congr rfl fun _ _ => sum_comm
        _ = ∑ σ, ∑ g, ∑ w, f g w σ := sum_comm
        _ = _ := by
          simp only [Finset.mul_sum, f]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end SymbolBridge

section ClassicalRelabel

variable {X C G L P : Type*} [Fintype X] [DecidableEq X] [DecidableEq C]
  [Fintype G] [Fintype L] [Nonempty G]

/-- Relative Hamming mismatch on a block. -/
noncomputable def wordDist (S : Finset X) (u v : X → C) : ℝ :=
  ∑ x ∈ S, (1 / (S.card : ℝ)) * mismatch (u x) (v x)

omit [Fintype X] [DecidableEq X] in
lemma wordDist_triangle (S : Finset X) (u v w : X → C) :
    wordDist S u w ≤ wordDist S u v + wordDist S v w := by
  unfold wordDist
  rw [← sum_add_distrib]
  exact sum_le_sum fun x _ => by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (mismatch_triangle (u x) (v x) (w x)) (by positivity)

lemma wordDist_block_average {μ : Finset X → ℝ} (hμ : IsPairLaw μ) (u v : X → C) :
    ∑ S : Finset X, μ S * wordDist S u v = wordDist univ u v := by
  have he (S : Finset X) : μ S * wordDist S u v =
      ∑ x, μ S * ((if x ∈ S then (1 : ℝ) else 0) / S.card) * mismatch (u x) (v x) := by
    rw [← sum_subset (subset_univ S) (fun x _ hx => by simp [hx])]
    unfold wordDist
    rw [Finset.mul_sum]
    exact sum_congr rfl fun x hx => by rw [ite_eq_left hx, mul_assoc]
  simp only [he]
  unfold wordDist
  rw [Finset.sum_comm]
  exact sum_congr rfl fun x _ => by rw [← Finset.sum_mul, hμ.marginal_eq, card_univ]

/-- Word error expressed with the joint masses of Alice's answer and the table outcome. -/
noncomputable def wordError (μ : Finset X → ℝ) (m : Finset X → L → G → ℝ)
    (tag : Finset X → G → X → C) (f : L → X → C) : ℝ :=
  ∑ w, ∑ S : Finset X, μ S * ∑ g, m S w g * wordDist S (f w) (tag S g)

/-- Conditional classical decoding, without dividing by the mass of a table outcome.
The table marginal can therefore be zero. The only input beyond the pair law and the joint
mass identities is the deterministic classical decoding bound. -/
theorem classical_relabel {μ : Finset X → ℝ} (hμ : IsPairLaw μ)
    (m : Finset X → L → G → ℝ) (hm : ∀ S w g, 0 ≤ m S w g)
    (p : L → ℝ) (hp : ∀ w, 0 ≤ p w) (hmp : ∀ S w, ∑ g, m S w g = p w)
    (tag : Finset X → G → X → C) (ev : P → X → C) (f : L → X → C) {R : ℝ} (hR : 0 ≤ R)
    (hClass : ∀ (g : Finset X → G) (a : X → C),
      ∃ P₀, wordDist univ (ev P₀) a ≤ R * ∑ S : Finset X, μ S * wordDist S a (tag S (g S))) :
    ∃ relabel : L → P, wordError μ m tag (ev ∘ relabel) ≤ (1 + R) * wordError μ m tag f := by
  classical
  have hbest (w : L) (S : Finset X) : ∃ g, ∀ h, wordDist S (f w) (tag S g) ≤
      wordDist S (f w) (tag S h) := by
    obtain ⟨g, _, hg⟩ := exists_min_image univ (fun g => wordDist S (f w) (tag S g)) univ_nonempty
    exact ⟨g, fun h => hg h (mem_univ h)⟩
  choose gmin hg using hbest
  choose relabel hrel using fun w => hClass (gmin w) (f w)
  refine ⟨relabel, ?_⟩
  let r (w : L) := ∑ S : Finset X, μ S * ∑ g, m S w g * wordDist S (f w) (tag S g)
  have hmin (w : L) :
      p w * (∑ S : Finset X, μ S * wordDist S (f w) (tag S (gmin w S))) ≤ r w := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun S _ => ?_
    rw [← mul_left_comm, ← hmp S w, Finset.sum_mul]
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hg w S g) (hm S w g)) (hμ.nonneg S)
  have hglobal (w : L) : p w * wordDist univ (ev (relabel w)) (f w) ≤ R * r w := by
    calc
      _ ≤ p w * (R * ∑ S : Finset X, μ S * wordDist S (f w) (tag S (gmin w S))) :=
        mul_le_mul_of_nonneg_left (hrel w) (hp w)
      _ = R * (p w * ∑ S : Finset X, μ S * wordDist S (f w) (tag S (gmin w S))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmin w) hR
  calc
    _ ≤ ∑ w, (p w * wordDist univ (ev (relabel w)) (f w) + r w) := by
      refine sum_le_sum fun w _ => ?_
      have he (S : Finset X) : (∑ g, m S w g *
          (wordDist S (ev (relabel w)) (f w) + wordDist S (f w) (tag S g))) =
        p w * wordDist S (ev (relabel w)) (f w) + ∑ g, m S w g * wordDist S (f w) (tag S g) := by
        rw [← hmp S w]
        simp only [mul_add, sum_add_distrib, Finset.sum_mul]
      calc
        _ ≤ ∑ S : Finset X, μ S * ∑ g, m S w g *
            (wordDist S (ev (relabel w)) (f w) + wordDist S (f w) (tag S g)) := by
          refine sum_le_sum fun S _ => mul_le_mul_of_nonneg_left ?_ (hμ.nonneg S)
          exact sum_le_sum fun g _ =>
            mul_le_mul_of_nonneg_left (wordDist_triangle S _ _ _) (hm S w g)
        _ = _ := by
          have hpSum := congrArg (fun t => p w * t)
            (wordDist_block_average hμ (ev (relabel w)) (f w))
          rw [← hpSum]
          simp only [he]
          simp only [mul_add, sum_add_distrib, r, Finset.mul_sum]
          congr 1
          exact sum_congr rfl fun S _ => by ring
    _ ≤ ∑ w, (R * r w + r w) := sum_le_sum fun w _ => add_le_add_left (hglobal w) _
    _ = _ := by
      change (∑ w, (R * r w + r w)) = (1 + R) * ∑ w, r w
      rw [Finset.mul_sum]
      exact sum_congr rfl fun w _ => by ring

end ClassicalRelabel

section ActualRelabel

variable {n X C G L P : Type*} [Fintype n] [DecidableEq n] [Fintype X] [DecidableEq X]
  [Fintype C] [DecidableEq C] [Fintype G] [Fintype L]

omit [Fintype n] [DecidableEq n] [Fintype C] in
/-- Grouping outcomes twice is grouping by the composite readout. -/
lemma group_pushforward {P Q : Type*} [Fintype P] [DecidableEq P]
    (f : L → P) (ev : Q → P → C) (B : L → Matrix n n ℂ) (i : Q) :
    Merge.group ev (Merge.group (fun (_ : Unit) => f) B ()) i =
      Merge.group (fun x w => ev x (f w)) B i := by
  funext c
  simp only [Merge.group, Finset.sum_filter]
  have houter (p : P) :
      (if ev i p = c then ∑ w, if f w = p then B w else 0 else 0) =
      ∑ w, if ev i p = c ∧ f w = p then B w else 0 := by
    by_cases h : ev i p = c <;> simp [h]
  simp only [houter]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_eq_single (f w)]
  · simp
  · intro p _ hp
    have h : f w ≠ p := Ne.symm hp
    simp [h]
  · intro hw
    exact (hw (mem_univ (f w))).elim

/-- Unnormalized tracial block loss for any pointwise readout of one outcome POVM. -/
noncomputable def tracialWordLoss (μ : Finset X → ℝ) (A : Finset X → G → Matrix n n ℂ)
    (tag : Finset X → G → X → C) (B : L → Matrix n n ℂ) (f : L → X → C) : ℝ :=
  ∑ S : Finset X, μ S * ∑ x ∈ S, (1 / (S.card : ℝ)) *
    Comparison.dsq (1 : Matrix n n ℂ)
      (Merge.group (fun (q : Finset X × X) g => tag q.1 g q.2) (A S) (S, x))
      (Merge.group (fun x w => f w x) B x)

omit [DecidableEq X] in
/-- The operator block loss is the scalar word error with joint masses given by trace pairings. -/
lemma tracialWordLoss_eq_wordError (μ : Finset X → ℝ)
    (A : Finset X → G → Matrix n n ℂ) (hA : ∀ S, Comparison.IsPOVM (A S))
    (tag : Finset X → G → X → C) (B : L → Matrix n n ℂ) (hB : Comparison.IsPOVM B)
    (f : L → X → C) :
    tracialWordLoss μ A tag B f = wordError μ (fun S w g => (A S g * B w).trace.re) tag f := by
  let u (S : Finset X) (x : X) (g : G) (w : L) :=
    μ S * (1 / (S.card : ℝ)) * (mismatch (tag S g x) (f w x) * (A S g * B w).trace.re)
  have hpt (S : Finset X) (x : X) : Comparison.dsq (1 : Matrix n n ℂ)
      (Merge.group (fun (q : Finset X × X) g => tag q.1 g q.2) (A S) (S, x))
      (Merge.group (fun x w => f w x) B x) =
      ∑ g, ∑ w, mismatch (tag S g x) (f w x) * (A S g * B w).trace.re :=
    tracial_dsq_group_expand (A S) B (hA S) hB (fun g => tag S g x) (fun w => f w x)
  calc
    _ = ∑ S : Finset X, ∑ x ∈ S, ∑ g, ∑ w, u S x g w := by
      simp only [tracialWordLoss, hpt, Finset.mul_sum, u]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = ∑ S : Finset X, ∑ x ∈ S, ∑ w, ∑ g, u S x g w :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ S : Finset X, ∑ w, ∑ x ∈ S, ∑ g, u S x g w := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ w, ∑ S : Finset X, ∑ x ∈ S, ∑ g, u S x g w := sum_comm
    _ = ∑ w, ∑ S : Finset X, ∑ g, ∑ x ∈ S, u S x g w :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      simp only [wordError, wordDist, Finset.mul_sum, u]
      refine sum_congr rfl fun w _ => sum_congr rfl fun S _ => sum_congr rfl fun g _ =>
        sum_congr rfl fun x _ => ?_
      rw [mismatch_symm]
      ring

/-- The classical decoder can relabel a genuine table POVM. Its word loss increases by only
the deterministic decoding factor `1 + R`. -/
theorem relabel_POVM [Nonempty G] [Fintype P]
    {μ : Finset X → ℝ} (hμ : IsPairLaw μ)
    (A : Finset X → G → Matrix n n ℂ) (hA : ∀ S, Comparison.IsPOVM (A S))
    (tag : Finset X → G → X → C) (B : L → Matrix n n ℂ) (hB : Comparison.IsPOVM B)
    (ev : P → X → C) (f : L → X → C) {R : ℝ} (hR : 0 ≤ R)
    (hClass : ∀ (g : Finset X → G) (a : X → C),
      ∃ P₀, wordDist univ (ev P₀) a ≤ R * ∑ S : Finset X, μ S * wordDist S a (tag S (g S))) :
    ∃ F : P → Matrix n n ℂ, Comparison.IsPOVM F ∧
      tracialWordLoss μ A tag F ev ≤ (1 + R) * tracialWordLoss μ A tag B f := by
  classical
  let m (S : Finset X) (w : L) (g : G) := (A S g * B w).trace.re
  let p (w : L) := (B w).trace.re
  have hm (S : Finset X) (w : L) (g : G) : 0 ≤ m S w g :=
    Comparison.re_trace_mul_nonneg ((hA S).1 g) (hB.1 w)
  have hp (w : L) : 0 ≤ p w := (Complex.nonneg_iff.mp (hB.1 w).trace_nonneg).1
  have hmp (S : Finset X) (w : L) : ∑ g, m S w g = p w := by
    simp only [m, p, ← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, (hA S).2, Matrix.one_mul]
  obtain ⟨relabel, hrel⟩ := classical_relabel hμ m hm p hp hmp tag ev f hR hClass
  refine ⟨Merge.group (fun (_ : Unit) => relabel) B (), Merge.group_isPOVM _ hB (), ?_⟩
  have hgrp (x : X) :
      Merge.group (fun x P₀ => ev P₀ x) (Merge.group (fun (_ : Unit) => relabel) B ()) x =
      Merge.group (fun x w => (ev ∘ relabel) w x) B x :=
    group_pushforward relabel (fun x P₀ => ev P₀ x) B x
  have he : tracialWordLoss μ A tag (Merge.group (fun (_ : Unit) => relabel) B ()) ev =
      tracialWordLoss μ A tag B (ev ∘ relabel) := by
    simp only [tracialWordLoss, hgrp]
  rw [he, tracialWordLoss_eq_wordError μ A hA tag B hB,
    tracialWordLoss_eq_wordError μ A hA tag B hB]
  exact hrel

end ActualRelabel

end Papers.LowTotalDegree.TracialSignDecoding
