module

public import Papers.LowTotalDegree.MeasurableScore
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# Equivalent source forms of the measurable hypotheses

Coordinatewise measurability gives matrix measurability. The iterated pair integral in the
finite-quadrature proof equals integration against the independent product law, and the
commutator energy equals the normalized sesquilinear expression in the generator.
-/

@[expose] public section

namespace Papers.LowTotalDegree.Joint.ObservableLaw

open Matrix Finset MeasureTheory
open scoped ComplexOrder Matrix.Norms.Elementwise

variable {d α : Type*} [Fintype d] [DecidableEq d] [MeasurableSpace α]
local notation "M" => Matrix d d ℂ

/-- Entrywise measurability is sufficient for the matrix-valued observable law. -/
def of_entrywise (B : α → M) (hB : ∀ i j, Measurable (fun a => B a i j))
    (hH : ∀ a, (B a).IsHermitian) (hSq : ∀ a, B a * B a = 1) :
    ObservableLaw d α :=
  ⟨B, Matrix.measurable_iff.mpr hB, fun a => ⟨hH a, hSq a⟩⟩

variable (L : ObservableLaw d α) (μ : Measure α) [IsProbabilityMeasure μ]

set_option maxHeartbeats 450000 in
-- Bochner integration over the product measure elaborates two matrix topologies.
/-- The iterated pair cost is exactly the expected cost under independent sampling. -/
theorem integral_pair_commCost_prod :
    (∫ z : α × α, commCost (L.B z.1) (L.B z.2) ∂μ.prod μ) =
      ∫ i, ∫ j, commCost (L.B i) (L.B j) ∂μ ∂μ := by
  let f (X : M × M) := commCost X.1 X.2
  have hhs : Continuous (hs (m := d) (n := d)) := by
    unfold hs
    exact continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ =>
      Complex.continuous_normSq.comp (continuous_apply_apply j k)
  have hf : Continuous f :=
    (hhs.comp ((continuous_fst.mul continuous_snd).sub
      (continuous_snd.mul continuous_fst))).div_const _
  have hcompact : IsCompact ((involutionSet (d := d)) ×ˢ involutionSet) :=
    (isCompact_involutionSet (d := d)).prod (isCompact_involutionSet (d := d))
  obtain ⟨K, hK⟩ := (hcompact.image hf).isBounded.exists_norm_le
  have hm₁ : AEStronglyMeasurable (fun z : α × α => L.B z.1) (μ.prod μ) := by
    change AEStronglyMeasurable (fun z j k => L.B z.1 j k) (μ.prod μ)
    have h : Measurable (fun z : α × α => fun j k => L.B z.1 j k) :=
      L.measurable_B.comp measurable_fst
    exact h.aestronglyMeasurable
  have hm₂ : AEStronglyMeasurable (fun z : α × α => L.B z.2) (μ.prod μ) := by
    change AEStronglyMeasurable (fun z j k => L.B z.2 j k) (μ.prod μ)
    have h : Measurable (fun z : α × α => fun j k => L.B z.2 j k) :=
      L.measurable_B.comp measurable_snd
    exact h.aestronglyMeasurable
  let g (z : α × α) : ℝ := f (L.B z.1, L.B z.2)
  have hm : AEStronglyMeasurable g (μ.prod μ) :=
    hf.comp_aestronglyMeasurable (hm₁.prodMk hm₂)
  have hb : ∀ᵐ z ∂μ.prod μ, ‖g z‖ ≤ K :=
    ae_of_all _ fun z => hK _ ⟨(L.B z.1, L.B z.2),
      ⟨L.mem_involutions z.1, L.mem_involutions z.2⟩, rfl⟩
  have hi : Integrable g (μ.prod μ) := Integrable.of_bound hm K hb
  exact integral_prod g hi

/-- The expression of energy using the averaged spectral generator agrees with the
commutator-square definition. -/
theorem energy_eq_generator {κ : Type*} [Fintype κ] (W : κ → M) :
    L.energy μ W = (∑ a, ((W a)ᴴ * L.generator μ (W a)).trace.re) / Fintype.card d := by
  obtain ⟨I, _, S, hm, _⟩ := L.exists_quadrature_setup μ (fun _ : Unit => (0 : M))
  rw [L.energy_match μ S hm, S.energy_eq]
  simp only [L.generator_match μ S hm]

/-- The source's product-law and generator-form assumptions imply the moment-based
robustness condition used by the finite-quadrature proof. -/
theorem rob_of_source {A ε ζ : ℝ}
    (hcomm : (∫ z : α × α, commCost (L.B z.1) (L.B z.2) ∂μ.prod μ) ≤ ε)
    (hlist : ∀ (k : ℕ) (W : Fin k → M), (∀ a, (W a).IsHermitian) →
      Nat.choose (k + 1) 2 ≤ Fintype.card d ^ 2 → (1 - ∑ a, W a * W a).PosSemidef →
      (∑ a, ((W a)ᴴ * L.generator μ (W a)).trace.re) / Fintype.card d ≤
        A * L.lnormL μ W + ζ) :
    L.Rob μ A ε ζ := by
  refine ⟨?_, fun k W hW hk hadm => ?_⟩
  · rw [← L.integral_pair_commCost_prod μ]
    exact hcomm
  · rw [L.energy_eq_generator μ W]
    exact hlist k W hW hk hadm

/-- The measurable-law joint-measurement theorem with the source's product-law
pair hypothesis and generator-form energy hypothesis. -/
theorem main_measurable_of_source [Nonempty d] {A ε ζ : ℝ} (hA : 1 ≤ A)
    (hcomm : (∫ z : α × α, commCost (L.B z.1) (L.B z.2) ∂μ.prod μ) ≤ ε)
    (hlist : ∀ (k : ℕ) (W : Fin k → M), (∀ a, (W a).IsHermitian) →
      Nat.choose (k + 1) 2 ≤ Fintype.card d ^ 2 → (1 - ∑ a, W a * W a).PosSemidef →
      (∑ a, ((W a)ᴴ * L.generator μ (W a)).trace.re) / Fintype.card d ≤
        A * L.lnormL μ W + ζ) :
    ∃ (t : Finset (α → Bool)) (G : t → M),
      t.card ≤ Fintype.card d ^ 2 + 1 ∧ (∀ s : t, Measurable s.val) ∧ EffectPOVM G ∧
        1 - (∑ s : t, ∫ i, sgn (s.val i) * Setup.tauR (G s * L.B i) ∂μ) ≤
          2 ^ 16 * A ^ 2 * √(ε ^ (1 / 4 : ℝ) + ζ) :=
  L.main_measurable μ hA (L.rob_of_source μ hcomm hlist)

end Papers.LowTotalDegree.Joint.ObservableLaw
