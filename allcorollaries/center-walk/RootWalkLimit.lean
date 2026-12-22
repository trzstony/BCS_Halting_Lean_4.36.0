import RootWalkPointwise
import Papers.LowTotalDegree.BCSHalting.TracialMatrixQuotient
import Papers.LowTotalDegree.BCSHalting.HaltingLCSExtendUniform

set_option autoImplicit false

namespace HaltingLCS.CenterWalk

open Papers.LowTotalDegree.BCSHalting
open CenterSignRounding CenterMarkovNormalized
open Filter Matrix Finset
open scoped BigOperators Topology Matrix.Norms.Frobenius

noncomputable section

variable {J V : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  [∀ i, Fintype (V i)] [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod 2) (V i)]
  {dim : ℕ → ℕ} [∀ i, Nonempty (Fin (dim i))]
  {P : Type} [Fintype P] [Nonempty P]
  (A : ∀ i, Atoms (J i) (Fin (dim i)))
  (T : ∀ i, P → V i →+ Additive (unitary (Matrix (Fin (dim i)) (Fin (dim i)) ℂ)))

def rootsSample (i : ℕ) (s : P × V i) :
    unitary (Matrix (Fin (dim i)) (Fin (dim i)) ℂ) :=
  (T i s.1 s.2).toMul

variable {d : ℕ → ℕ} (b : ∀ i, Module.Basis (Fin (d i)) (ZMod 2) (V i))
  (l : Filter ℕ)

include b in
/-- The actual growing-root walk has zero limiting energy exactly when
all coefficient sequences have zero limiting normalized commutator. -/
theorem all_root_sections_iff (f : ∀ i, J i → ℂ) :
    (∀ α (a : ∀ i, V i), Tendsto (fun i => rootEnergy (T i α (a i)).toMul
      (formComplex (A i) (f i))) l (𝓝 0)) ↔
    Tendsto (fun i => WeightedInvariant.dirichletSq (w (A i) (rootsSample T i)) (f i)) l (𝓝 0) := by
  let D (i : ℕ) := WeightedInvariant.dirichletSq (w (A i) (rootsSample T i)) (f i)
  let e (i : ℕ) (α : P) (a : V i) := rootEnergy (T i α a).toMul (formComplex (A i) (f i))
  constructor
  · intro h
    have hα (α : P) : Tendsto (fun i => 𝔼 z : V i, e i α z) l (𝓝 0) :=
      (all_sections_iff_mean_null l V (fun i => e i α)
        (fun _ _ => rootEnergy_nonneg _ _)
        (fun i a => rootEnergy_uniform (b i) (T i α) (formComplex (A i) (f i)) a)).1 (h α)
    have he (i : ℕ) : D i =
        (∑ α : P, 𝔼 z : V i, e i α z) / (4 * (Fintype.card P : ℝ)) := by
      rw [show D i = _ from dirichlet_complex (A i) (rootsSample T i) (f i)]
      have hh :
          (𝔼 s : P × V i, e i s.1 s.2) = 𝔼 α : P, 𝔼 z : V i, e i α z := by
        simpa only [Finset.univ_product_univ] using
          Finset.expect_product (Finset.univ : Finset P) (Finset.univ : Finset (V i)) (fun s => e i s.1 s.2)
      change (𝔼 s : P × V i, e i s.1 s.2) / 4 = _
      rw [hh, Fintype.expect_eq_sum_div_card, div_div, mul_comm (Fintype.card P : ℝ) 4]
    change Tendsto D l (𝓝 0)
    rw [show D = (fun i => (∑ α : P, 𝔼 z : V i, e i α z) /
      (4 * (Fintype.card P : ℝ))) from funext he]
    have hs := (tendsto_finsetSum (s := (Finset.univ : Finset P)) (fun α _ => hα α)).div_const
      (4 * (Fintype.card P : ℝ))
    simpa only [Finset.sum_const_zero, zero_div] using hs
  · intro h α a
    have hh := h.const_mul (8 * (Fintype.card P : ℝ))
    rw [mul_zero] at hh
    apply tendsto_const_nhds.squeeze hh (fun _ => rootEnergy_nonneg _ _)
    intro i
    exact worst_root_dirichlet (A i) (b i) (T i) (f i) α (a i)

theorem commutator_class_iff {ι : Type} {ω : Filter ι} {dim₀ : ι → ℕ}
    (X : TracialMatrixQuotient.BSeq dim₀) (U : TracialUnitaryQuotient.Seqs dim₀) :
    Commute (TracialMatrixQuotient.q dim₀ ω (TracialMatrixQuotient.unitaryMatrix dim₀ U))
      (TracialMatrixQuotient.q dim₀ ω X) ↔
    Tendsto (fun i => rootEnergy (U i) (X.val i)) ω (𝓝 0) := by
  let B := TracialMatrixQuotient.unitaryMatrix dim₀ U
  change (TracialMatrixQuotient.q dim₀ ω B * TracialMatrixQuotient.q dim₀ ω X =
    TracialMatrixQuotient.q dim₀ ω X * TracialMatrixQuotient.q dim₀ ω B) ↔ _
  rw [← (TracialMatrixQuotient.q dim₀ ω).map_mul B X,
    ← (TracialMatrixQuotient.q dim₀ ω).map_mul X B, TracialMatrixQuotient.q_eq_iff]
  have he (i : ι) :
      TracialMatrixQuotient.norm₂ dim₀ i ((B * X).val i - (X * B).val i) ^ 2 =
        rootEnergy (U i) (X.val i) := by
    rw [rootEnergy, TracialMatrixQuotient.norm₂, Fintype.card_fin]
    rfl
  constructor
  · intro h
    simpa only [he, zero_pow (by decide : (2 : ℕ) ≠ 0)] using h.pow 2
  · intro h
    exact HaltingLCSExtendUniform.tendsto_of_sq_bound
      (fun i => TracialMatrixQuotient.norm₂_nonneg dim₀ i _)
      (fun i => (he i).le) h

include b in
theorem invariant_iff_root_commutators (f : WeightedInvariant.BoundedSeq J)
    (X : TracialMatrixQuotient.BSeq dim)
    (hX : ∀ i, X.val i = formComplex (A i) (f.val i)) :
    let U := rootsSample T
    let hW := walkReversible A U
    WeightedInvariant.mkClass _ hW.mass_nonneg l f ∈
      WeightedInvariant.invariantAlgebra _ _ hW l ↔
      ∀ α (a : ∀ i, V i),
        Commute (TracialMatrixQuotient.q dim l
          (TracialMatrixQuotient.unitaryMatrix dim (fun i => (T i α (a i)).toMul)))
          (TracialMatrixQuotient.q dim l X) := by
  dsimp only
  rw [WeightedInvariant.mem_invariantAlgebra_iff]
  change Tendsto (fun i => WeightedInvariant.dirichletSq (w (A i) (rootsSample T i))
    (f.val i)) l (𝓝 0) ↔ _
  rw [← all_root_sections_iff A T b l]
  simp only [commutator_class_iff, hX]

end

end HaltingLCS.CenterWalk
