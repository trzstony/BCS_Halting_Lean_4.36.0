module

public import Papers.LowTotalDegree.Polynomials
public import Papers.LowTotalDegree.Sampling
public import Papers.LowTotalDegree.TensorBookkeeping
public import CslibFrontier.Computability.PCP.TwoProverGame.Quantum
import Mathlib.Tactic

/-!
# End-to-end statements: Theorems `th:block` and `th:line` of `tensor-stability`

Source: revised `tensor-stability.tex`, Sections 1–2 (Theorems `th:line`, `th:block`, the
paragraphs "Sampling" and "Specialization to lines").

The statements are made on top of cslib's two-prover games and quantum strategies:
`Cslib.PCP.TwoProverGame` and `Cslib.PCP.QuantumStrategy` (finite-dimensional tensor-product
model, POVMs `Cslib.Quantum.POVM`).

## The statements

* `IsBlockGame C μ G` — `G` is the block test of the code `C`: questions `(S, x)` with `S ∼ μ` and
  `x` uniform in `S`; Alice answers a word on `S` and Bob a symbol; they win when `g(x) = y`.
* `LegalStrategy` — Alice only gives members of `C_S` (restrictions of codewords).
* `ThreeBounds` — conclusion `(eq:three)`: projective measurements `P`, `Q` on the original local
  spaces, with outcomes in `C`, such that `Pr[P(x) ≠ y]`, `Pr[P ≠ Q]`, `Pr[g ≠ Q|_S]` are at most
  `K δ`, with `δ = 1 − ω` the loss of the strategy.
* `BlockHyp` — the hypotheses of `th:block`: the pair law of Lemma `lem:pair`, local agreement at
  most `χ(|S| − 1)` with `0 ≤ χ ≤ 1/2`, and the classical decoding bound `(eq:classical)` with
  constant `R ≥ 1`.
* `BlockTheorem K` — the statement of `th:block` with constant `K R` depending only on `R`.
* `LineTheorem K` — the statement of `th:line` for polynomials of total degree at most `d` on
  `𝔽_q^m`, uniform affine lines, `q ≥ 2d + 1` and a classical bound with constant `R`.

## What is proved here

The source's reduction "This proves Theorem `th:line` from Theorem `th:block`":

* `lineLaw_isPairLaw` — the uniform law on affine lines satisfies the pair law (each distinct
  pair lies on exactly one line; double counting gives `#lines · q(q−1) = n(n−1)`).
* `line_agree_le` — two distinct legal answers on a line agree at most `d = χ(q − 1)` times,
  `χ = d/(q−1) ≤ 1/2`.
* `lineHyp` — hence the line test meets every hypothesis of `th:block`.
* `line_of_block` — `BlockTheorem K → LineTheorem K`.
* `classical_of_friedl_sudan`, `line_of_block_FS` — with Friedl–Sudan as an explicit hypothesis
  (loss `u < 0.01` gives distance at most `4u`), `R = 100`, so the constant is `K 100`.
* `legal_iff_univariate` — on a line, "restriction of a polynomial of total degree `≤ d`" is the
  same as "a univariate polynomial of degree `≤ d` in an affine coordinate", the form of Alice's
  answers in `th:line`.

`th:block` itself is a statement here, not a theorem: its proof assembles the operator lemmas
(`Comparison`, `PGM`, `Dilation`, `Filter`, `Merge`, `Round`, `Choi`) with the bookkeeping of
`TensorBookkeeping`, and that assembly is not formalized.
-/

@[expose] public section

namespace Papers.LowTotalDegree.EndToEnd

open Finset Matrix Cslib.PCP Cslib.Quantum

/-! ### Measurements and probabilities -/

section Measurements

variable {A B ι κ : Type} [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ]

/-- A projective POVM: each effect is idempotent (hence an orthogonal projection). -/
def IsProjPOVM (M : POVM A ι) : Prop := ∀ a, M.effect a * M.effect a = M.effect a

open scoped Classical in
/-- `Pr[bad(a, b)]` when the shared state `ψ` is measured with `M ⊗ N`. -/
noncomputable def pr (ψ : EuclideanSpace ℂ (ι × κ)) (M : POVM A ι) (N : POVM B κ)
    (bad : A → B → Prop) : ℝ :=
  ∑ a, ∑ b, if bad a b then (M.kronecker N).prob ψ (a, b) else 0

end Measurements

/-! ### The block test -/

section Block

variable {X Sig : Type} [Fintype X] [DecidableEq X] [Fintype Sig] [DecidableEq Sig]

/-- `g` is legal on `S`: its restriction to `S` lies in `C_S`. -/
def Legal (C : Finset (X → Sig)) (S : Finset X) (g : X → Sig) : Prop :=
  ∃ P ∈ C, ∀ x ∈ S, g x = P x

/-- `G` is the block test: `S ∼ μ`, `x` uniform in `S`, Alice answers a word `g` on `S`, Bob a
symbol `y` on `x`, and they win when `g(x) = y`. -/
structure IsBlockGame (μ : Finset X → ℝ) (G : TwoProverGame (Finset X) X (X → Sig) Sig) :
    Prop where
  questions : ∀ S x, (G.questions (S, x)).toReal =
    μ S * (if x ∈ S then (1 : ℝ) else 0) / S.card
  accepts : ∀ S x g y, G.accepts S x g y ↔ g x = y

/-- Alice only gives legal answers on supported blocks. -/
def LegalStrategy {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (C : Finset (X → Sig)) (μ : Finset X → ℝ)
    (St : QuantumStrategy (Finset X) X (X → Sig) Sig ι κ) : Prop :=
  ∀ S, μ S ≠ 0 → ∀ g, ¬ Legal C S g → (St.alice S).effect g = 0

/-- **Conclusion `(eq:three)`**. Projective measurements `P` (Alice's space) and `Q` (Bob's space)
with outcomes in `C`, receiving no question, such that on the original state
`Pr[P(x) ≠ y] ≤ Kδ`, `Pr[P ≠ Q] ≤ Kδ` and `Pr[g ≠ Q|_S] ≤ Kδ`. -/
def ThreeBounds {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (C : Finset (X → Sig)) (μ : Finset X → ℝ)
    (St : QuantumStrategy (Finset X) X (X → Sig) Sig ι κ) (K δ : ℝ) : Prop :=
  ∃ (P : POVM (X → Sig) ι) (Q : POVM (X → Sig) κ),
    IsProjPOVM P ∧ IsProjPOVM Q ∧ (∀ w ∉ C, P.effect w = 0) ∧ (∀ w ∉ C, Q.effect w = 0) ∧
    ∑ x, pr St.state P (St.bob x) (fun w y => w x ≠ y) / Fintype.card X ≤ K * δ ∧
    pr St.state P Q (fun w w' => w ≠ w') ≤ K * δ ∧
    ∑ S, μ S * pr St.state (St.alice S) Q (fun g w => ∃ z ∈ S, g z ≠ w z) ≤ K * δ

/-- The classical decoding bound `(eq:classical)` with constant `R`. -/
def Classical (C : Finset (X → Sig)) (μ : Finset X → ℝ) (R : ℝ) : Prop :=
  ∀ g : Finset X → X → Sig, (∀ S, μ S ≠ 0 → Legal C S (g S)) → ∀ f : X → Sig,
    ∃ P ∈ C, ((univ.filter fun x => P x ≠ f x).card : ℝ) / Fintype.card X ≤
      R * ∑ S, μ S * (((S.filter fun x => g S x ≠ f x).card : ℝ) / S.card)

/-- **Hypotheses of `th:block`.** -/
structure BlockHyp (C : Finset (X → Sig)) (μ : Finset X → ℝ) (χ R : ℝ) : Prop where
  pair : IsPairLaw μ
  nonempty : C.Nonempty
  chi_nonneg : 0 ≤ χ
  chi_le : χ ≤ 1 / 2
  agree : ∀ S, μ S ≠ 0 → ∀ g h, Legal C S g → Legal C S h → (∃ x ∈ S, g x ≠ h x) →
    ((S.filter fun x => g x = h x).card : ℝ) ≤ χ * ((S.card : ℝ) - 1)
  one_le_R : 1 ≤ R
  classical : Classical C μ R

end Block

/-- **Theorem `th:block`** (classical to quantum), with constant `K R` depending only on `R`. -/
def BlockTheorem (K : ℝ → ℝ) : Prop :=
  ∀ (X Sig : Type) [Fintype X] [DecidableEq X] [Fintype Sig] [DecidableEq Sig]
    (C : Finset (X → Sig)) (μ : Finset X → ℝ) (χ R : ℝ), BlockHyp C μ χ R →
    ∀ (G : TwoProverGame (Finset X) X (X → Sig) Sig), IsBlockGame μ G →
    ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      (St : QuantumStrategy (Finset X) X (X → Sig) Sig ι κ), LegalStrategy C μ St →
      ThreeBounds C μ St (K R) (1 - G.quantumWinProb St)

/-! ### Affine lines -/

section Lines

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}

/-- The affine line `{a + t v : t ∈ 𝔽_q}`. -/
def line (a v : Fin m → F) : Finset (Fin m → F) := univ.image fun t : F => a + t • v

/-- The set of affine lines. -/
def lines : Finset (Finset (Fin m → F)) :=
  (univ.filter fun p : (Fin m → F) × (Fin m → F) => p.2 ≠ 0).image fun p => line p.1 p.2

/-- The uniform law on affine lines. -/
noncomputable def lineLaw (S : Finset (Fin m → F)) : ℝ :=
  if S ∈ (lines : Finset (Finset (Fin m → F))) then 1 / (lines (F := F) (m := m)).card else 0

/-- Polynomials of total degree at most `d`, as words on `𝔽_q^m`. -/
noncomputable def code (F : Type) [Field F] [Fintype F] [DecidableEq F] (m d : ℕ) :
    Finset ((Fin m → F) → F) := by
  classical
  exact univ.filter fun w => ∃ P : MvPolynomial (Fin m) F, P.totalDegree ≤ d ∧
    ∀ x, w x = MvPolynomial.eval x P

lemma mem_line {a v x : Fin m → F} : x ∈ line a v ↔ ∃ t : F, a + t • v = x := by
  simp [line]

lemma mem_lines {S : Finset (Fin m → F)} : S ∈ lines ↔ ∃ a v, v ≠ 0 ∧ line a v = S := by
  simp [lines]

omit [Fintype F] [DecidableEq F] in
lemma line_inj {a v : Fin m → F} (hv : v ≠ 0) : Function.Injective fun t : F => a + t • v :=
  fun _ _ h => smul_left_injective F hv (add_left_cancel h)

lemma card_line {a v : Fin m → F} (hv : v ≠ 0) : (line a v).card = Fintype.card F := by
  rw [line, card_image_of_injective _ (line_inj hv), card_univ]

/-- Two distinct points determine the line through them. -/
lemma line_eq {c v a b : Fin m → F} (hv : v ≠ 0) (hab : a ≠ b) (ha : a ∈ line c v)
    (hb : b ∈ line c v) : line c v = line a (b - a) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  refine (eq_of_subset_of_card_le ?_ (by rw [card_line hv, card_line hba])).symm
  obtain ⟨s, rfl⟩ := mem_line.mp ha
  obtain ⟨t, rfl⟩ := mem_line.mp hb
  intro x hx
  obtain ⟨r, rfl⟩ := mem_line.mp hx
  refine mem_line.mpr ⟨s + r * (t - s), ?_⟩
  simp only [add_sub_add_left_eq_sub, ← sub_smul, smul_smul, add_smul, add_assoc]

/-- Each pair of distinct points lies on exactly one line. -/
lemma lines_through {a b : Fin m → F} (hab : a ≠ b) :
    (lines.filter fun S : Finset (Fin m → F) => a ∈ S ∧ b ∈ S) = {line a (b - a)} := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  ext S
  simp only [mem_filter, mem_singleton, mem_lines]
  constructor
  · rintro ⟨⟨c, v, hv, rfl⟩, ha, hb⟩
    exact line_eq hv hab ha hb
  · rintro rfl
    refine ⟨⟨a, b - a, hba, rfl⟩, mem_line.mpr ⟨0, by simp⟩, mem_line.mpr ⟨1, by simp⟩⟩

omit [DecidableEq F] in
lemma two_le_card_F : 2 ≤ Fintype.card F := Fintype.one_lt_card

lemma lines_nonempty (hm : 1 ≤ m) : (lines : Finset (Finset (Fin m → F))).Nonempty := by
  refine ⟨line 0 (Pi.single ⟨0, hm⟩ 1), mem_lines.mpr ⟨0, _, ?_, rfl⟩⟩
  intro h
  have := congrFun h ⟨0, hm⟩
  simp at this

/-- Summing the distinct-pair law over distinct pairs gives the total mass. -/
lemma sum_pairProb {X : Type*} [Fintype X] [DecidableEq X] (μ : Finset X → ℝ)
    (h2 : ∀ S, μ S ≠ 0 → 2 ≤ S.card) :
    ∑ a, ∑ b, (if a ≠ b then pairProb μ a b else 0) = ∑ S, μ S := by
  set D : Finset X → ℝ := fun S => (S.card : ℝ) * ((S.card : ℝ) - 1) with hD
  have e1 : ∀ a b : X, (if a ≠ b then pairProb μ a b else 0) =
      ∑ S, μ S / D S * (if a ≠ b ∧ a ∈ S ∧ b ∈ S then (1 : ℝ) else 0) := fun a b => by
    rw [pairProb_def]
    by_cases hab : a = b
    · simp [hab]
    · simp only [ne_eq, hab, not_false_eq_true, ite_true, true_and]
      exact sum_congr rfl fun S _ => by split_ifs <;> simp [hD, div_eq_mul_inv]
  simp only [e1]
  calc ∑ a, ∑ b, ∑ S, μ S / D S * (if a ≠ b ∧ a ∈ S ∧ b ∈ S then (1 : ℝ) else 0)
      = ∑ a, ∑ S, ∑ b, μ S / D S * (if a ≠ b ∧ a ∈ S ∧ b ∈ S then (1 : ℝ) else 0) :=
        sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ S, ∑ a, ∑ b, μ S / D S * (if a ≠ b ∧ a ∈ S ∧ b ∈ S then (1 : ℝ) else 0) :=
        Finset.sum_comm
    _ = ∑ S, μ S := by
        refine sum_congr rfl fun S _ => ?_
        simp only [← Finset.mul_sum]
        by_cases hS : μ S = 0
        · simp [hS]
        have hc := h2 S hS
        have hcount : ∑ a, ∑ b, (if a ≠ b ∧ a ∈ S ∧ b ∈ S then (1 : ℝ) else 0) = D S := by
          have : ∑ a, ∑ b, (if a ≠ b ∧ a ∈ S ∧ b ∈ S then (1 : ℝ) else 0) =
              (S.offDiag.card : ℝ) := by
            rw [← Fintype.sum_prod_type'
              (f := fun a b => if a ≠ b ∧ a ∈ S ∧ b ∈ S then (1 : ℝ) else 0)]
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            congr 2; ext p; simp only [mem_filter, mem_univ, true_and, mem_offDiag]; tauto
          rw [this, offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]
          simp only [hD]; push_cast; ring
        have hpos : (0 : ℝ) < D S := by
          have : (2 : ℝ) ≤ S.card := by exact_mod_cast hc
          simp only [hD]; nlinarith
        rw [hcount, div_mul_cancel₀ _ hpos.ne']

/-- **The uniform law on lines satisfies the pair law of Lemma `lem:pair`.** -/
theorem lineLaw_isPairLaw (hm : 1 ≤ m) : IsPairLaw (lineLaw (F := F) (m := m)) := by
  classical
  have hq := two_le_card_F (F := F)
  have hL := lines_nonempty (F := F) hm
  have hLpos : (0 : ℝ) < (lines : Finset (Finset (Fin m → F))).card := by
    exact_mod_cast hL.card_pos
  have h2 : ∀ S, lineLaw S ≠ 0 → 2 ≤ S.card := fun S hS => by
    by_cases h : S ∈ (lines : Finset (Finset (Fin m → F)))
    · obtain ⟨a, v, hv, rfl⟩ := mem_lines.mp h
      rw [card_line hv]; exact hq
    · simp [lineLaw, h] at hS
  have hsum : ∑ S, lineLaw (F := F) (m := m) S = 1 := by
    simp only [lineLaw]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
    field_simp
  -- the pair law is constant on distinct pairs
  set c : ℝ := 1 / ((lines : Finset (Finset (Fin m → F))).card *
    ((Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 1))) with hc
  have hconst : ∀ a b : Fin m → F, a ≠ b → pairProb lineLaw a b = c := fun a b hab => by
    have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    have hmem : line a (b - a) ∈ (lines : Finset (Finset (Fin m → F))) :=
      mem_lines.mpr ⟨a, b - a, hba, rfl⟩
    rw [pairProb_def, Finset.sum_eq_single (line a (b - a))]
    · have ha : a ∈ line a (b - a) := mem_line.mpr ⟨0, by simp⟩
      have hb : b ∈ line a (b - a) := mem_line.mpr ⟨1, by simp⟩
      simp only [lineLaw, hmem, ite_true, ha, hb, and_self, card_line hba, hc]
      field_simp
    · intro S _ hS
      by_cases hSl : S ∈ (lines : Finset (Finset (Fin m → F)))
      · by_cases hab' : a ∈ S ∧ b ∈ S
        · exfalso; apply hS
          have : S ∈ (lines.filter fun S : Finset (Fin m → F) => a ∈ S ∧ b ∈ S) :=
            mem_filter.mpr ⟨hSl, hab'⟩
          rwa [lines_through hab, mem_singleton] at this
        · simp [hab']
      · simp [lineLaw, hSl]
    · intro h; exact absurd (mem_univ _) h
  have hn : 2 ≤ Fintype.card (Fin m → F) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    calc 2 ≤ Fintype.card F := hq
      _ = Fintype.card F ^ 1 := (pow_one _).symm
      _ ≤ Fintype.card F ^ m := Nat.pow_le_pow_right (by omega) hm
  refine ⟨hn, fun S => ?_, hsum, h2, fun a b hab => ?_⟩
  · unfold lineLaw; split_ifs <;> positivity
  · rw [hconst a b hab]
    have htot := sum_pairProb (lineLaw (F := F) (m := m)) h2
    rw [hsum] at htot
    have hcount : ∑ a : Fin m → F, ∑ b : Fin m → F, (if a ≠ b then pairProb lineLaw a b else 0)
        = c * ((Fintype.card (Fin m → F) : ℝ) * ((Fintype.card (Fin m → F) : ℝ) - 1)) := by
      have : ∀ a b : Fin m → F, (if a ≠ b then pairProb lineLaw a b else 0) =
          c * (if a ≠ b then (1 : ℝ) else 0) := fun a b => by
        split_ifs with h
        · rw [hconst a b h, mul_one]
        · rw [mul_zero]
      simp only [this, ← Finset.mul_sum]
      congr 1
      have : ∀ a : Fin m → F, ∑ b : Fin m → F, (if a ≠ b then (1 : ℝ) else 0) =
          (Fintype.card (Fin m → F) : ℝ) - 1 := fun a => by
        rw [← Finset.sum_filter, sum_const, nsmul_eq_mul, mul_one]
        rw [show (univ.filter fun b : Fin m → F => a ≠ b) = univ.erase a by ext; simp [eq_comm]]
        rw [card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub (by
          have := hn; omega)]
        simp
      simp only [this, sum_const, card_univ, nsmul_eq_mul]
    rw [hcount] at htot
    have hn' : (0 : ℝ) < (Fintype.card (Fin m → F) : ℝ) * ((Fintype.card (Fin m → F) : ℝ) - 1) := by
      have : (2 : ℝ) ≤ Fintype.card (Fin m → F) := by exact_mod_cast hn
      nlinarith
    rw [eq_div_iff hn'.ne']
    exact htot

/-- On a line, legal words are restrictions of univariate polynomials of degree `≤ d`. -/
lemma legal_restrict {d : ℕ} {a v : Fin m → F} {g : (Fin m → F) → F}
    (hg : Legal (code F m d) (line a v) g) :
    ∃ f : Polynomial F, f.natDegree ≤ d ∧ ∀ t : F, g (a + t • v) = f.eval t := by
  classical
  obtain ⟨w, hw, hgw⟩ := hg
  simp only [code, mem_filter, mem_univ, true_and] at hw
  obtain ⟨P, hP, hwP⟩ := hw
  refine ⟨restrictLine P a v, (natDegree_restrictLine_le P a v).trans hP, fun t => ?_⟩
  rw [hgw _ (mem_line.mpr ⟨t, rfl⟩), hwP, eval_restrictLine]
  congr 1

omit [Fintype F] [DecidableEq F] in
/-- A univariate polynomial of degree `≤ d` in an affine coordinate of a line is the restriction
of a polynomial of total degree `≤ d`. -/
lemma extend_univariate {d : ℕ} {a v : Fin m → F} (hv : v ≠ 0) {f : Polynomial F}
    (hf : f.natDegree ≤ d) : ∃ P : MvPolynomial (Fin m) F, P.totalDegree ≤ d ∧
      ∀ t : F, MvPolynomial.eval (a + t • v) P = f.eval t := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    exact hv (funext fun j => by simpa using (not_exists.mp h) j)
  set L : MvPolynomial (Fin m) F :=
    MvPolynomial.C (v i)⁻¹ * (MvPolynomial.X i - MvPolynomial.C (a i)) with hLdef
  have hL : L.totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_sub_C_le _ _).trans ?_
    rw [MvPolynomial.totalDegree_X]
  refine ⟨Polynomial.aeval L f, ?_, fun t => ?_⟩
  · rw [Polynomial.aeval_eq_sum_range]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_)
    refine (MvPolynomial.totalDegree_smul_le _ _).trans
      ((MvPolynomial.totalDegree_pow _ _).trans ?_)
    have hk : k ≤ d := (Nat.lt_succ_iff.mp (mem_range.mp hk)).trans hf
    calc k * L.totalDegree ≤ k * 1 := Nat.mul_le_mul_left _ hL
      _ ≤ d := by omega
  · have hev : MvPolynomial.eval (a + t • v) L = t := by
      simp only [hLdef, map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    have h := Polynomial.aeval_algHom_apply (MvPolynomial.aeval (a + t • v)) L f
    have e : ∀ p : MvPolynomial (Fin m) F,
        MvPolynomial.aeval (a + t • v) p = MvPolynomial.eval (a + t • v) p := fun p => by
      rw [MvPolynomial.aeval_eq_eval₂Hom, Algebra.algebraMap_self]; rfl
    rw [e, e, hev, Polynomial.coe_aeval_eq_eval] at h
    exact h.symm

/-- **Alice's answers in `th:line`.** On a line, a legal word (restriction of a polynomial of total
degree `≤ d`) is the same as a univariate polynomial of degree `≤ d` in the affine coordinate. -/
theorem legal_iff_univariate {d : ℕ} {a v : Fin m → F} (hv : v ≠ 0) (g : (Fin m → F) → F) :
    Legal (code F m d) (line a v) g ↔
      ∃ f : Polynomial F, f.natDegree ≤ d ∧ ∀ t : F, g (a + t • v) = f.eval t := by
  classical
  refine ⟨legal_restrict, fun ⟨f, hf, hgf⟩ => ?_⟩
  obtain ⟨P, hP, hPf⟩ := extend_univariate (a := a) hv hf
  refine ⟨fun x => MvPolynomial.eval x P, ?_, fun x hx => ?_⟩
  · simp only [code, mem_filter, mem_univ, true_and]
    exact ⟨P, hP, fun x => rfl⟩
  · obtain ⟨t, rfl⟩ := mem_line.mp hx
    rw [hgf, ← hPf]

/-- **Local agreement on lines.** Two legal answers that differ somewhere on a line agree at
most `d` times. -/
theorem line_agree_le {d : ℕ} {a v : Fin m → F} (hv : v ≠ 0) {g h : (Fin m → F) → F}
    (hg : Legal (code F m d) (line a v) g) (hh : Legal (code F m d) (line a v) h)
    (hne : ∃ x ∈ line a v, g x ≠ h x) :
    ((line a v).filter fun x => g x = h x).card ≤ d := by
  obtain ⟨f, hf, hgf⟩ := legal_restrict hg
  obtain ⟨f', hf', hhf⟩ := legal_restrict hh
  have hff : f ≠ f' := by
    rintro rfl
    obtain ⟨x, hx, hgh⟩ := hne
    obtain ⟨t, rfl⟩ := mem_line.mp hx
    exact hgh (by rw [hgf, hhf])
  have himg : ((line a v).filter fun x => g x = h x) =
      (univ.filter fun t => f.eval t = f'.eval t).image fun t : F => a + t • v := by
    ext x
    simp only [mem_filter, mem_image, mem_univ, true_and, mem_line]
    constructor
    · rintro ⟨⟨t, rfl⟩, hx⟩
      exact ⟨t, by rw [← hgf, ← hhf, hx], rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, rfl⟩, by rw [hgf, hhf, ht]⟩
  rw [himg, card_image_of_injective _ (line_inj hv)]
  exact card_agree_le hf hf' hff

/-- The constant `χ = d/(q − 1)` for lines. -/
noncomputable def chiLine (F : Type) [Fintype F] (d : ℕ) : ℝ :=
  (d : ℝ) / ((Fintype.card F : ℝ) - 1)

lemma code_nonempty (d : ℕ) : (code F m d).Nonempty := by
  classical
  refine ⟨fun _ => 0, ?_⟩
  simp only [code, mem_filter, mem_univ, true_and]
  exact ⟨0, by simp, fun x => by simp⟩

/-- **The line test meets every hypothesis of `th:block`.** -/
theorem lineHyp {d : ℕ} (hm : 1 ≤ m) (hq : 2 * d + 1 ≤ Fintype.card F) {R : ℝ}
    (hR : 1 ≤ R) (hcl : Classical (code F m d) lineLaw R) :
    BlockHyp (code F m d) lineLaw (chiLine F d) R := by
  have hq2 := two_le_card_F (F := F)
  have hpos : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card F := by exact_mod_cast hq2
    linarith
  refine ⟨lineLaw_isPairLaw hm, code_nonempty d, div_nonneg (Nat.cast_nonneg _) hpos.le,
    chi_le_half hq, fun S hS g h hg hh hne => ?_, hR, hcl⟩
  have hSl : S ∈ (lines : Finset (Finset (Fin m → F))) := by
    by_contra h'; simp [lineLaw, h'] at hS
  obtain ⟨a, v, hv, rfl⟩ := mem_lines.mp hSl
  have := line_agree_le hv hg hh hne
  rw [card_line hv, chiLine, div_mul_cancel₀ _ hpos.ne']
  exact_mod_cast this

end Lines

/-- **Theorem `th:line`** (linear soundness) with constant `K R`: for `q ≥ 2d + 1`, `m ≥ 1`, and a
classical decoding bound with constant `R` for the line test, every legal finite-dimensional
strategy of loss `δ` admits the three bounds `(eq:three)` with `K_R = K R`. -/
def LineTheorem (K : ℝ → ℝ) : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (m d : ℕ), 1 ≤ m →
    2 * d + 1 ≤ Fintype.card F → ∀ R : ℝ, 1 ≤ R → Classical (code F m d) lineLaw R →
    ∀ (G : TwoProverGame (Finset (Fin m → F)) (Fin m → F) ((Fin m → F) → F) F),
      IsBlockGame lineLaw G →
    ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      (St : QuantumStrategy (Finset (Fin m → F)) (Fin m → F) ((Fin m → F) → F) F ι κ),
      LegalStrategy (code F m d) lineLaw St →
      ThreeBounds (code F m d) lineLaw St (K R) (1 - G.quantumWinProb St)

/-- **`th:block` implies `th:line`** ("This proves Theorem `th:line` from Theorem `th:block`"). -/
theorem line_of_block {K : ℝ → ℝ} (hK : BlockTheorem K) : LineTheorem K := by
  intro F _ _ _ m d hm hq R hR hcl G hG ι κ _ _ _ _ St hSt
  exact hK _ _ _ _ _ _ (lineHyp hm hq hR hcl) G hG ι κ St hSt

/-! ### Friedl–Sudan gives `R = 100` -/

section FS

variable {X Sig : Type} [Fintype X] [DecidableEq X] [Fintype Sig] [DecidableEq Sig]

/-- The loss of a deterministic legal table `g` against `f`. -/
noncomputable def loss (μ : Finset X → ℝ) (g : Finset X → X → Sig) (f : X → Sig) : ℝ :=
  ∑ S, μ S * (((S.filter fun x => g S x ≠ f x).card : ℝ) / S.card)

/-- The Friedl–Sudan input: loss below `0.01` gives distance at most `4u`. -/
def FriedlSudan (C : Finset (X → Sig)) (μ : Finset X → ℝ) : Prop :=
  ∀ g : Finset X → X → Sig, (∀ S, μ S ≠ 0 → Legal C S (g S)) → ∀ f : X → Sig,
    loss μ g f < 1 / 100 →
    ∃ P ∈ C, ((univ.filter fun x => P x ≠ f x).card : ℝ) / Fintype.card X ≤ 4 * loss μ g f

omit [DecidableEq X] [Fintype Sig] in
/-- **`R = 100`** from Friedl–Sudan, for any nonempty code and nonnegative block law. -/
theorem classical_of_friedl_sudan {C : Finset (X → Sig)} {μ : Finset X → ℝ} (hC : C.Nonempty)
    (hμ : ∀ S, 0 ≤ μ S) (hFS : FriedlSudan C μ) : Classical C μ 100 := by
  intro g hg f
  have hu : 0 ≤ loss μ g f := sum_nonneg fun S _ => mul_nonneg (hμ S) (by positivity)
  by_cases h : loss μ g f < 1 / 100
  · obtain ⟨P, hP, hd⟩ := hFS g hg f h
    exact ⟨P, hP, by unfold loss at hd hu; linarith⟩
  · obtain ⟨P, hP⟩ := hC
    refine ⟨P, hP, ?_⟩
    have h1 : ((univ.filter fun x => P x ≠ f x).card : ℝ) / Fintype.card X ≤ 1 := by
      rcases (Fintype.card X).eq_zero_or_pos with h0 | hpos
      · rw [h0]; simp
      rw [div_le_one (by exact_mod_cast hpos)]
      exact_mod_cast card_filter_le _ _
    have := Tensor.R_of_friedl_sudan hu h1 (fun h' => absurd h' h)
    exact this

end FS

/-- **`th:line` with absolute constants** (Friedl–Sudan as a hypothesis): `R = 100`, so the
constant is `K 100`. -/
theorem line_of_block_FS {K : ℝ → ℝ} (hK : BlockTheorem K) (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (m d : ℕ) (hm : 1 ≤ m) (hq : 2 * d + 1 ≤ Fintype.card F)
    (hFS : FriedlSudan (code F m d) lineLaw)
    (G : TwoProverGame (Finset (Fin m → F)) (Fin m → F) ((Fin m → F) → F) F)
    (hG : IsBlockGame lineLaw G) (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ]
    (St : QuantumStrategy (Finset (Fin m → F)) (Fin m → F) ((Fin m → F) → F) F ι κ)
    (hSt : LegalStrategy (code F m d) lineLaw St) :
    ThreeBounds (code F m d) lineLaw St (K 100) (1 - G.quantumWinProb St) :=
  line_of_block hK F m d hm hq 100 (by norm_num)
    (classical_of_friedl_sudan (code_nonempty d) (lineLaw_isPairLaw hm).nonneg hFS) G hG ι κ St hSt

end Papers.LowTotalDegree.EndToEnd
