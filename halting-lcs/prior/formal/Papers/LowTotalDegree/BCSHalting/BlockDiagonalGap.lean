module
public import Papers.LowTotalDegree.BCSHalting.BlockDiagonalEnergy
public import Papers.LowTotalDegree.BCSHalting.LocalizeSuprema
import Mathlib.Tactic

/-! Exact direct-sum transport of a global commutant estimate and the
reverse near-invariance estimate to local corners. -/
@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.BlockDiagonalGap
open Matrix Finset UniformWordProjections CornerWordTransport
open BlockDiagonalContractions BlockDiagonalEnergy
open scoped BigOperators ComplexOrder Matrix.Norms.Frobenius
variable {n Y S : Type} [Fintype n] [DecidableEq n] [Fintype Y] [Fintype S]
local notation "M" => Matrix n n ℂ

theorem product_sum {q : Y → M} (hq : Partition q) (X Z : Y → M)
    (hx : ∀ y, X y * q y = X y) (hz : ∀ y, q y * Z y = Z y) :
    (∑ y, X y) * (∑ y, Z y) = ∑ y, X y * Z y := by
  classical
  rw [Matrix.sum_mul]
  apply sum_congr rfl
  intro y _
  rw [Matrix.mul_sum, sum_eq_single_of_mem y (mem_univ _)]
  intro z _ hzy
  calc
    X y * Z z = (X y * q y) * (q z * Z z) := by rw [hx, hz]
    _ = _ := by rw [← Matrix.mul_assoc _ (q z), Matrix.mul_assoc _ (q y),
      hq.orth _ _ (Ne.symm hzy), mul_zero, zero_mul]

noncomputable def dirichlet {q : Y → M} (v : (s : S) → (y : Y) → CornerUnitary (q y))
    (y : Y) (X : M) : ℝ :=
  ∑ s, ‖(v s y).val * X - X * (v s y).val‖ ^ 2

noncomputable def globalDirichlet {q : Y → M}
    (v : (s : S) → (y : Y) → CornerUnitary (q y)) (X : M) : ℝ :=
  ∑ s, ‖(∑ y, (v s y).val) * X - X * (∑ y, (v s y).val)‖ ^ 2

theorem globalDirichlet_eq {q : Y → M} (hq : Partition q)
    (v : (s : S) → (y : Y) → CornerUnitary (q y)) (X : Y → M)
    (hl : ∀ y, q y * X y = X y) (hr : ∀ y, X y * q y = X y) :
    globalDirichlet v (∑ y, X y) = ∑ y, dirichlet v y (X y) := by
  unfold globalDirichlet dirichlet
  rw [sum_comm]
  refine sum_congr rfl (fun s _ => ?_)
  rw [product_sum hq _ _ (fun y => (v s y).right) hl,
    product_sum hq _ _ hr (fun y => (v s y).left), ← sum_sub_distrib]
  apply energy_sum hq
  intro y
  rw [sub_mul, Matrix.mul_assoc (v s y).val, hr,
    Matrix.mul_assoc (X y), (v s y).right]

abbrev LocalContraction (Q : M) :=
  {X : M // Q * X = X ∧ X * Q = X ∧
    (Q - Xᴴ * X).PosSemidef ∧ (Q - X * Xᴴ).PosSemidef}

def LocalContraction.zero (Q : M) (hQ : Q.PosSemidef) : LocalContraction Q :=
  ⟨0, by simp [hQ]⟩

set_option maxHeartbeats 1200000 in
-- Elaborate the matrix-valued dependent block families.
theorem localize_two {q : Y → M} (hq : Partition q)
    (v : (s : S) → (y : Y) → CornerUnitary (q y)) (E : M →ₗ[ℂ] M)
    (hEr : ∀ y X, X * q y = X → E X * q y = E X)
    (C β₁ β₂ : ℝ)
    (hglobal₁ : ∀ X : M, (1 - Xᴴ * X).PosSemidef → (1 - X * Xᴴ).PosSemidef →
      ‖X - E X‖ ^ 2 ≤ C * globalDirichlet v X + β₁)
    (hglobal₂ : ∀ X : M, (1 - Xᴴ * X).PosSemidef → (1 - X * Xᴴ).PosSemidef →
      E X = X → globalDirichlet v X ≤ β₂) :
    ∃ ρ : Y → ℝ, (∀ y, 0 ≤ ρ y) ∧ (∑ y, ρ y) ≤ β₁ + β₂ ∧
      (∀ y (X : LocalContraction (q y)),
        ‖(X : M) - E X‖ ^ 2 ≤ C * dirichlet v y X + ρ y) ∧
      ∀ y (X : LocalContraction (q y)), E (X : M) = (X : M) → dirichlet v y X ≤ ρ y := by
  classical
  let V (y : Y) := LocalContraction (q y)
  let W (y : Y) := {X : V y // E (X : M) = (X : M)}
  let z (y : Y) : V y := LocalContraction.zero (q y) (hq.pos y)
  let zw (y : Y) : W y := ⟨z y, by change E 0 = 0; exact map_zero _⟩
  let : ∀ y, Nonempty (V y) := fun y => ⟨z y⟩
  let : ∀ y, Nonempty (W y) := fun y => ⟨zw y⟩
  let f (y : Y) (X : V y) := ‖(X : M) - E X‖ ^ 2 - C * dirichlet v y X
  let g (y : Y) (X : W y) := dirichlet v y (X.val : M)
  have hV (x : (y : Y) → V y) : (∑ y, f y (x y)) ≤ β₁ := by
    let X (y : Y) : M := x y
    obtain ⟨ha, hb⟩ := assembled_contraction hq X
      (fun y => (x y).2.1) (fun y => (x y).2.2.1)
      (fun y => (x y).2.2.2.1) (fun y => (x y).2.2.2.2)
    have h := hglobal₁ _ ha hb
    rw [globalDirichlet_eq hq v X (fun y => (x y).2.1) (fun y => (x y).2.2.1),
      map_sum, ← sum_sub_distrib] at h
    rw [energy_sum hq _] at h
    · simp only [f, sum_sub_distrib, ← Finset.mul_sum]
      exact sub_le_iff_le_add.mpr (by simpa only [add_comm] using h)
    · intro y
      rw [Matrix.sub_mul, (show X y * q y = X y from (x y).2.2.1),
        hEr y _ (x y).2.2.1]
  have hW (x : (y : Y) → W y) : (∑ y, g y (x y)) ≤ β₂ := by
    let X (y : Y) : M := (x y).val
    obtain ⟨ha, hb⟩ := assembled_contraction hq X
      (fun y => (x y).val.2.1) (fun y => (x y).val.2.2.1)
      (fun y => (x y).val.2.2.2.1) (fun y => (x y).val.2.2.2.2)
    have hf : E (∑ y, X y) = ∑ y, X y := by
      rw [map_sum]
      exact sum_congr rfl fun y _ => (x y).2
    have h := hglobal₂ _ ha hb hf
    rwa [globalDirichlet_eq hq v X (fun y => (x y).val.2.1) (fun y => (x y).val.2.2.1)] at h
  have hz₁ (y : Y) : f y (z y) = 0 := by
    change ‖(0 : M) - E 0‖ ^ 2 - C * dirichlet v y 0 = 0
    simp [dirichlet]
  have hz₂ (y : Y) : g y (zw y) = 0 := by change dirichlet v y 0 = 0; simp [dirichlet]
  have hB₁ := LocalizeSuprema.bounded_from_global V f z hz₁ β₁ hV
  have hB₂ := LocalizeSuprema.bounded_from_global W g zw hz₂ β₂ hW
  obtain ⟨ρ, hn, hs, hρ₁, hρ₂⟩ := LocalizeSuprema.simultaneous_slack V W
    (fun _ => 1) (fun _ => by norm_num) f g hB₁ hB₂
    (fun y => ⟨z y, (hz₁ y).symm.le⟩)
    (fun y => ⟨zw y, (hz₂ y).symm.le⟩) β₁ β₂
    (by simpa only [one_mul] using hV) (by simpa only [one_mul] using hW)
  refine ⟨ρ, hn, by simpa only [one_mul] using hs, ?_, ?_⟩
  · intro y X
    have hh := hρ₁ y X
    simpa only [add_comm] using sub_le_iff_le_add.mp hh
  · exact fun y X hX => hρ₂ y (⟨X, hX⟩ : W y)

end Papers.LowTotalDegree.BCSHalting.BlockDiagonalGap
