module

public import Papers.LowTotalDegree.BCSHalting.RecoveryPuncturedDecode

/-! Conditioning on the visible unordered block is an ordinary POVM mixture. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.RecoveryTripleDesign

open Finset Matrix Cslib.Quantum FilterIteration
open scoped Kronecker ComplexOrder

variable {J A B n m : Type} [Fintype A] [Fintype B]
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

noncomputable def uniformPOVM (s : Finset J) (hs : s.Nonempty) (M : J → POVM A n) :
    POVM A n where
  effect a := ((s.card : ℝ)⁻¹) • ∑ j ∈ s, (M j).effect a
  posSemidef a := (posSemidef_sum _ (fun j _ => (M j).posSemidef a)).smul (by positivity)
  sum_effect := by
    have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
    rw [← smul_sum, sum_comm]
    simp [POVM.sum_effect, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, hc]

theorem prob_uniformPOVM (ρ : Matrix (n × m) (n × m) ℂ)
    (s : Finset J) (hs : s.Nonempty) (M : J → POVM A n) (N : POVM B m)
    (bad : A → B → Prop) :
    MixedBlock.prob ρ (uniformPOVM s hs M) N bad =
      (s.card : ℝ)⁻¹ * ∑ j ∈ s, MixedBlock.prob ρ (M j) N bad := by
  classical
  let pr (M' : POVM A n) (a : A) (b : B) : ℝ :=
    if bad a b then (((M'.effect a ⊗ₖ N.effect b) * ρ).trace).re else 0
  have hp (a : A) (b : B) : pr (uniformPOVM s hs M) a b =
      ∑ j ∈ s, (s.card : ℝ)⁻¹ * pr (M j) a b := by
    have hk : (∑ j ∈ s, (M j).effect a) ⊗ₖ N.effect b =
        ∑ j ∈ s, (M j).effect a ⊗ₖ N.effect b := by
      ext ⟨i, k⟩ ⟨l, q⟩
      simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul]
    by_cases h : bad a b
    · simp only [pr, h, ite_true, uniformPOVM, smul_kronecker, hk, smul_mul_assoc,
        sum_mul, trace_smul, trace_sum, Complex.re_sum, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_sum]
    · simp [pr, h]
  change (∑ a, ∑ b, pr (uniformPOVM s hs M) a b) = _
  simp_rw [hp, sum_comm (s := (univ : Finset B)) (t := s)]
  rw [sum_comm]
  simp only [← mul_sum]
  rfl

variable {X : Type} [Fintype X] [DecidableEq X]

open Classical in
/-- The conditional mixture has the exact fibers of the ordered pair sampler.
Zero-mass questions use a fixed answer and never enter the loss. -/
noncomputable def conditioned (D : Design X) (M : X × X → POVM A n) (d : A)
    (S : Finset X) : POVM A n :=
  let s := (Design.pairs X).filter fun j => D.block j.1 j.2 = S
  if h : s.Nonempty then uniformPOVM s h M else POVM.const d

open Classical in
theorem conditioned_legal (D : Design X) (M : X × X → POVM A n) (d : A)
    (legal : Finset X → A → Prop)
    (hM : ∀ j ∈ Design.pairs X, ∀ a, ¬ legal (D.block j.1 j.2) a → (M j).effect a = 0)
    (S : Finset X) (hS : D.mass S ≠ 0) (a : A) (ha : ¬ legal S a) :
    (conditioned D M d S).effect a = 0 := by
  obtain ⟨x, y, hxy, he⟩ := D.exists_pair_of_mass_ne_zero hS
  have hj : (x, y) ∈ Design.pairs X := mem_offDiag.mpr ⟨mem_univ _, mem_univ _, hxy⟩
  have hf : ((Design.pairs X).filter fun j => D.block j.1 j.2 = S).Nonempty :=
    ⟨(x, y), mem_filter.mpr ⟨hj, he⟩⟩
  simp only [conditioned, dite_eq_left hf, uniformPOVM]
  rw [sum_eq_zero]
  · exact smul_zero _
  · intro j hj
    exact hM j (mem_filter.mp hj).1 a (by rwa [(mem_filter.mp hj).2])


open Classical in
theorem conditioned_loss (D : Design X) (hn : 2 ≤ Fintype.card X)
    (ρ : Matrix (n × m) (n × m) ℂ) (M : X × X → POVM (X → B) n) (d : X → B)
    (N : X → POVM B m) :
    MixedBlock.loss ρ D.mass (conditioned D M d) N =
      (∑ j ∈ Design.pairs X,
        (∑ x ∈ D.block j.1 j.2, MixedBlock.prob ρ (M j) (N x) (fun f b => f x ≠ b)) /
          (D.block j.1 j.2).card) / Design.denom X := by
  classical
  let W (j : X × X) (x : X) := MixedBlock.prob ρ (M j) (N x) (fun f b => f x ≠ b)
  let fiber (S : Finset X) := (Design.pairs X).filter fun j => D.block j.1 j.2 = S
  have he (S : Finset X) (x : X) :
      D.mass S * MixedBlock.prob ρ (conditioned D M d S) (N x) (fun f b => f x ≠ b) =
        (∑ j ∈ fiber S, W j x) / Design.denom X := by
    by_cases h : (fiber S).Nonempty
    · have hf : ((fiber S).card : ℝ) ≠ 0 := by exact_mod_cast h.card_ne_zero
      simp only [conditioned, show (Design.pairs X).filter
        (fun j => D.block j.1 j.2 = S) = fiber S from rfl, dite_eq_left h,
        prob_uniformPOVM, Design.mass, W]
      change ((fiber S).card : ℝ) / Design.denom X * _ = _
      field_simp [hf, (Design.denom_pos hn).ne']
    · have hz : fiber S = ∅ := not_nonempty_iff_eq_empty.mp h
      have h₀ : D.mass S = 0 := by change ((fiber S).card : ℝ) / Design.denom X = 0; simp [hz]
      simp [h₀, hz]
  have hnz (S : Finset X) : ∀ x : X,
      queryWeight D.mass (S, x) * MixedBlock.prob ρ (conditioned D M d S) (N x)
        (fun f b => f x ≠ b) =
      if x ∈ S then ((∑ j ∈ fiber S, W j x) / S.card) / Design.denom X else 0 := by
    intro x
    by_cases hx : x ∈ S
    · unfold queryWeight
      simp only [hx, ite_true]
      calc
        _ = (D.mass S * MixedBlock.prob ρ (conditioned D M d S) (N x)
            (fun f b => f x ≠ b)) / S.card := by ring
        _ = _ := by rw [he]; ring
    · simp [queryWeight, hx]
  unfold MixedBlock.loss
  rw [Fintype.sum_prod_type]
  simp_rw [hnz, ← sum_filter]
  simp only [filter_mem_eq_inter, univ_inter]
  simp only [← sum_div]
  congr 1
  calc
    _ = ∑ S, ∑ j ∈ fiber S, ((∑ x ∈ S, W j x) / S.card) := by
      apply sum_congr rfl
      intro S _
      simp only [sum_div]
      rw [sum_comm]
    _ = _ := by
      simp_rw [fiber, sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      simp [eq_comm, W]

end Papers.LowTotalDegree.BCSHalting.RecoveryTripleDesign
