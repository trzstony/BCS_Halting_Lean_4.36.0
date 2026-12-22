module

public import Papers.LowTotalDegree.StrategyMatrix
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Polar
import Mathlib.Tactic

/-! A question-independent projective dilation, and its exact pullback on original inputs. -/

@[expose] public section

namespace Papers.LowTotalDegree.StrategyMatrix

open Matrix Finset Cslib.Quantum Cslib.PCP
open scoped MatrixOrder ComplexOrder

variable {ι κ A B Q : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable [Fintype A] [DecidableEq A]

/-- A common Naimark embedding for every question of one party. -/
theorem commonDilation (M : Q → POVM A ι) (a₀ : A) :
    ∃ (U : Matrix (ι × A) ι ℂ) (E : Q → POVM A (ι × A)),
      ∃ hU : Uᴴ * U = 1, (∀ q, EndToEnd.IsProjPOVM (E q)) ∧
        ∀ q, compressPOVM U hU (E q) = M q := by
  classical
  let V (q : Q) := Dilation.naimarkV (M q).effect
  let P := Dilation.naimarkE (n := ι) (G := A)
  have h (q : Q) := Dilation.naimark
    (n := ι) (A := (M q).effect) ⟨(M q).posSemidef, (M q).sum_effect⟩
  let j : ι → ι × A := fun i => (i,a₀)
  have hj : Function.Injective j := fun _ _ h => congrArg Prod.fst h
  let U := basisEmbed j
  have hU : Uᴴ * U = 1 := basisEmbed_isometry hj
  have hW (q : Q) : ∃ W ∈ unitaryGroup (ι × A) ℂ, ∀ k i, W k (j i) = V q k i :=
    Matrix.exists_unitary_extension (V q) (h q).1 hj
  choose W hWu hWv using hW
  have hWV (q : Q) : W q * U = V q := by
    ext k i
    rw [Matrix.mul_apply, Finset.sum_eq_single (j i)]
    · simpa [U, basisEmbed] using hWv q k i
    · intro l _ hl
      simp [U, basisEmbed, hl]
    · simp
  let E q : POVM A (ι × A) :=
    ⟨P, fun a => Round.IsProj.posSemidef ((h q).2.1 a), (h q).2.2.1⟩
  refine ⟨U, fun q => (E q).comap (W q) (hWu q), hU, ?_, ?_⟩
  · intro q a
    have hW₂ : W q * (W q)ᴴ = 1 := (mem_unitaryGroup_iff.mp (hWu q))
    change ((W q)ᴴ * P a * W q) * ((W q)ᴴ * P a * W q) = (W q)ᴴ * P a * W q
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (W q), hW₂, Matrix.one_mul, ← Matrix.mul_assoc (P a), (h q).2.1 a |>.2]
  · intro q
    apply POVM.ext
    intro a
    change Uᴴ * ((W q)ᴴ * P a * W q) * U = (M q).effect a
    calc _ = (W q * U)ᴴ * P a * (W q * U) := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = (M q).effect a := by
          rw [hWV q]
          exact (h q).2.2.2 a

/-- Zero extension of a projective measurement with one fallback outcome stays projective. -/
theorem extend_isProj {n : Type} [Fintype n] [DecidableEq n] (U : Matrix n ι ℂ)
    (hU : Uᴴ * U = 1) (M : POVM A ι) (a₀ : A) (hM : EndToEnd.IsProjPOVM M) :
    EndToEnd.IsProjPOVM (extendPOVM U hU M a₀) := by
  intro a
  let P := U * M.effect a * Uᴴ
  let R := 1 - U * Uᴴ
  have hP : P * P = P := by
    simp only [P, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul, ← Matrix.mul_assoc (M.effect a), hM a]
  have hR : R * R = R := (Round.isProj_of_isometry hU).one_sub.2
  have hPR : P * R = 0 := by
    simp only [P, R, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul, sub_self]
  have hRP : R * P = 0 := by
    simp only [P, R, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul, sub_self]
  change (P + (if a = a₀ then R else 0)) * (P + (if a = a₀ then R else 0)) =
    P + (if a = a₀ then R else 0)
  split_ifs
  · rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hPR, hRP, hP, hR,
      add_zero, zero_add]
  · simpa only [add_zero] using hP

omit [DecidableEq A] in
/-- Taking the transpose preserves idempotent effects. -/
theorem transpose_isProj (M : POVM A ι) (hM : EndToEnd.IsProjPOVM M) :
    EndToEnd.IsProjPOVM (transposePOVM M) := fun a => by
  change (M.effect a)ᵀ * (M.effect a)ᵀ = (M.effect a)ᵀ
  rw [← Matrix.transpose_mul, hM a]

section Support

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Deterministic relabeling of a POVM. -/
def regroup (M : POVM A n) (f : A → A) : POVM A n where
  effect := Merge.group (fun _ : Unit => f) M.effect ()
  posSemidef := (Merge.group_isPOVM (fun _ : Unit => f) ⟨M.posSemidef, M.sum_effect⟩ ()).1
  sum_effect := (Merge.group_isPOVM (fun _ : Unit => f) ⟨M.posSemidef, M.sum_effect⟩ ()).2

theorem regroup_isProj (M : POVM A n) (f : A → A) (hM : EndToEnd.IsProjPOVM M) :
    EndToEnd.IsProjPOVM (regroup M f) := by
  intro a
  let s := univ.filter (fun g => f g = a)
  have horth := Round.orth_of_sum_one (fun g => ⟨(M.posSemidef g).isHermitian.eq, hM g⟩)
    M.sum_effect
  change (∑ g ∈ s, M.effect g) * (∑ g ∈ s, M.effect g) = _
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [Matrix.mul_sum, Finset.sum_eq_single g]
  · exact hM g
  · intro b _ h
    exact horth g b h.symm
  · exact fun h => (h hg).elim

/-- If a POVM is already supported on fixed points of a relabeling, relabeling changes no
effects. -/
theorem regroup_eq (M : POVM A n) (f : A → A) (hf : ∀ a, f a ≠ a → M.effect a = 0) :
    regroup M f = M := by
  classical
  apply POVM.ext
  intro a
  change (∑ g ∈ univ.filter (fun g => f g = a), M.effect g) = M.effect a
  rw [Finset.sum_filter, Finset.sum_eq_single a]
  · by_cases h : f a = a <;> simp [h, hf]
  · intro g _ h
    by_cases h' : f g = a
    · simp [h', hf g (h' ▸ h.symm)]
    · simp [h']
  · simp

/-- Dilation can enforce support on any allowed outcomes, by transferring the ancillary
subspaces of zero effects to a permitted fallback outcome. -/
theorem commonDilationSupported (M : Q → POVM A ι) (a₀ : A) (ok : Q → A → Prop)
    (fallback : Q → A) (hgood : ∀ q, ok q (fallback q))
    (hzero : ∀ q a, ¬ ok q a → (M q).effect a = 0) :
    ∃ (U : Matrix (ι × A) ι ℂ) (E : Q → POVM A (ι × A)),
      ∃ hU : Uᴴ * U = 1, (∀ q, EndToEnd.IsProjPOVM (E q)) ∧
        (∀ q a, ¬ ok q a → (E q).effect a = 0) ∧
        ∀ q, compressPOVM U hU (E q) = M q := by
  classical
  obtain ⟨U, E, hU, hp, hc⟩ := commonDilation M a₀
  let f (q : Q) (a : A) := if ok q a then a else fallback q
  have hf : ∀ q a, ok q (f q a) := fun q a => by
    by_cases h : ok q a <;> simp [f, h, hgood q]
  refine ⟨U, fun q => regroup (E q) (f q), hU, fun q => regroup_isProj _ _ (hp q), ?_, ?_⟩
  · intro q a ha
    apply Finset.sum_eq_zero
    intro b hb
    exact (ha ((mem_filter.mp hb).2 ▸ hf q b)).elim
  · intro q
    have heq : compressPOVM U hU (regroup (E q) (f q)) =
        regroup (compressPOVM U hU (E q)) (f q) := by
      apply POVM.ext
      intro a
      change Uᴴ * (∑ g ∈ univ.filter (fun g => f q g = a), (E q).effect g) * U =
        ∑ g ∈ univ.filter (fun g => f q g = a), Uᴴ * (E q).effect g * U
      rw [Matrix.mul_sum, Matrix.sum_mul]
    rw [heq, hc q]
    exact regroup_eq (M q) (f q) fun a ha => hzero q a fun hg => ha (ite_eq_left hg)

end Support

variable [Fintype B] [DecidableEq B]

/-- Independent common dilations on the two factors preserve the state norm and all joint
probabilities. The right dilation uses the transposed convention before converting back to
a physical strategy. -/
theorem projectiveStrategyDilation {Y : Type} (St : QuantumStrategy Q Y A B ι κ)
    (a₀ : A) (b₀ : B) (ok : Q → A → Prop) (fallback : Q → A)
    (hgood : ∀ q, ok q (fallback q)) (hzero : ∀ q a, ¬ ok q a → (St.alice q).effect a = 0) :
    ∃ (St' : QuantumStrategy Q Y A B (ι × A) (κ × B))
      (U : Matrix (ι × A) ι ℂ) (V : Matrix (κ × B) κ ℂ)
      (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1),
      coeff St'.state = U * coeff St.state * Vᴴ ∧
      (∀ q, compressPOVM U hU (St'.alice q) = St.alice q) ∧
      (∀ y, compressPOVM V hV (transposePOVM (St'.bob y)) = transposePOVM (St.bob y)) ∧
      (∀ q, EndToEnd.IsProjPOVM (St'.alice q)) ∧
      (∀ y, EndToEnd.IsProjPOVM (St'.bob y)) ∧
      (∀ q a, ¬ ok q a → (St'.alice q).effect a = 0) ∧
      ∀ q y a b, St'.prob q y a b = St.prob q y a b := by
  classical
  obtain ⟨U, E, hU, hEp, hE0, hE⟩ := commonDilationSupported St.alice a₀ ok fallback hgood hzero
  obtain ⟨V, F, hV, hFp, hF⟩ := commonDilation (fun y => transposePOVM (St.bob y)) b₀
  let Z := U * coeff St.state * Vᴴ
  have hz₂ : ‖Dilation.hs Z‖ ^ 2 = 1 := by
    rw [show Z = U * coeff St.state * Vᴴ from rfl, hs_isometric U V hU hV,
      hs_coeff, St.norm_state, one_pow]
  have hz : ‖Dilation.hs Z‖ = 1 := by
    nlinarith [norm_nonneg (Dilation.hs Z)]
  refine ⟨⟨Dilation.hs Z, hz, E, fun y => transposePOVM (F y)⟩, U, V, hU, hV, coeff_hs Z,
    hE, ?_, hEp, fun y => transpose_isProj (F y) (hFp y), hE0, ?_⟩
  · intro y
    have hFF : transposePOVM (transposePOVM (F y)) = F y :=
      POVM.ext fun b => Matrix.transpose_transpose ((F y).effect b)
    rw [hFF, hF]
  · intro q y a b
    unfold QuantumStrategy.prob
    rw [prob_trace, prob_trace, coeff_hs]
    change (Zᴴ * ((E q).effect a * Z * ((F y).effect b)ᵀᵀ)).trace.re = _
    rw [Matrix.transpose_transpose]
    unfold Z
    rw [trace_isometric]
    have hEc := congrArg (fun M : POVM A ι => M.effect a) (hE q)
    have hFc := congrArg (fun N : POVM B κ => N.effect b) (hF y)
    change Uᴴ * (E q).effect a * U = (St.alice q).effect a at hEc
    change Vᴴ * (F y).effect b * V = ((St.bob y).effect b)ᵀ at hFc
    rw [hEc, hFc]

section Block

open EndToEnd

variable {X Sig : Type} [Fintype X] [DecidableEq X] [Fintype Sig] [DecidableEq Sig]
variable {C : Finset (X → Sig)} {μ : Finset X → ℝ} {χ R : ℝ}

/-- The original block strategy has a support-preserving projective dilation with exactly the
same block loss. Local basis embeddings are explicit so final predictions can be pulled back
before projective rounding on the original spaces. -/
theorem dilate_block (h : BlockHyp C μ χ R) (G : TwoProverGame (Finset X) X (X → Sig) Sig)
    (St : QuantumStrategy (Finset X) X (X → Sig) Sig ι κ) (hlegal : LegalStrategy C μ St) :
    ∃ (St' : QuantumStrategy (Finset X) X (X → Sig) Sig (ι × (X → Sig)) (κ × Sig))
      (U : Matrix (ι × (X → Sig)) ι ℂ) (V : Matrix (κ × Sig) κ ℂ)
      (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1),
      coeff St'.state = U * coeff St.state * Vᴴ ∧
      (∀ S, compressPOVM U hU (St'.alice S) = St.alice S) ∧
      (∀ x, compressPOVM V hV (transposePOVM (St'.bob x)) = transposePOVM (St.bob x)) ∧
      (∀ S, IsProjPOVM (St'.alice S)) ∧ (∀ x, IsProjPOVM (St'.bob x)) ∧
      LegalStrategy C μ St' ∧ G.quantumWinProb St' = G.quantumWinProb St := by
  classical
  obtain ⟨w, hw⟩ := h.nonempty
  have : Nonempty X := Fintype.card_pos_iff.mp (by have := h.pair.two_le_card; omega)
  let s := w (Classical.choice (inferInstance : Nonempty X))
  let ok (S : Finset X) (g : X → Sig) := μ S = 0 ∨ Legal C S g
  have hf : ∀ S, ok S w := fun S => Or.inr ⟨w, hw, fun _ _ => rfl⟩
  have h0 : ∀ S g, ¬ ok S g → (St.alice S).effect g = 0 := fun S g hg =>
    hlegal S (fun he => hg (Or.inl he)) g fun he => hg (Or.inr he)
  obtain ⟨St', U, V, hU, hV, hX, hA, hB, hAP, hBP, hAh, hprob⟩ :=
    projectiveStrategyDilation St w s ok (fun _ => w) hf h0
  refine ⟨St', U, V, hU, hV, hX, hA, hB, hAP, hBP, ?_, ?_⟩
  · intro S hS g hg
    exact hAh S g (fun hh => hh.elim hS hg)
  · rw [G.quantumWinProb_eq_sum, G.quantumWinProb_eq_sum]
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun x _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs
    · exact hprob S x a b
    · rfl

end Block

end Papers.LowTotalDegree.StrategyMatrix
