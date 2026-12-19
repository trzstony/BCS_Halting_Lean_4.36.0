module

public import Papers.LowTotalDegree.BCSHalting.BaseRestrictionGap
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic

/-! The metric ultraproduct of finite-dimensional unitary groups. The
construction works along any filter; the nontriviality conclusion
requires a proper filter. This is the unitary-group layer of §6. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialUnitaryQuotient

open Filter Topology BaseRestrictionGap SlofstraSixRows
open scoped Matrix.Norms.Frobenius

variable {ι K I G : Type} (ω : Filter ι) (dim : ι → ℕ)

abbrev Seqs := (i : ι) → U (Fin (dim i))

theorem distance_nonneg {n : Type} [Fintype n] [DecidableEq n] (a b : U n) :
    0 ≤ hsDistance a b := by unfold hsDistance; positivity

theorem distance_self {n : Type} [Fintype n] [DecidableEq n] (a : U n) :
    hsDistance a a = 0 := by simp only [hsDistance, sub_self, norm_zero, zero_div]

/-- The exact subgroup of unitary sequences at normalized HS distance
converging to zero from the identity. -/
def nullSubgroup : Subgroup (Seqs dim) where
  carrier := {A | Tendsto (fun i => hsDistance (A i) 1) ω (𝓝 0)}
  one_mem' := by
    change Tendsto (fun i => hsDistance (1 : U (Fin (dim i))) 1) ω (𝓝 0)
    simpa only [distance_self] using (tendsto_const_nhds (x := (0 : ℝ)))
  mul_mem' {A B} hA hB := by
    change Tendsto (fun i => hsDistance (A i) 1) ω (𝓝 0) at hA
    change Tendsto (fun i => hsDistance (B i) 1) ω (𝓝 0) at hB
    change Tendsto (fun i => hsDistance (A i * B i) 1) ω (𝓝 0)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using hA.add hB) (fun i => distance_nonneg _ _) ?_
    intro i
    simpa only [mul_one] using hs_mul_le (A i) (B i) 1 1
  inv_mem' {A} hA := by
    change Tendsto (fun i => hsDistance (A i) 1) ω (𝓝 0) at hA
    change Tendsto (fun i => hsDistance (A i)⁻¹ 1) ω (𝓝 0)
    simpa only [hs_inv_one] using hA

instance : (nullSubgroup ω dim).Normal where
  conj_mem A hA B := by
    change Tendsto (fun i => hsDistance (A i) 1) ω (𝓝 0) at hA
    change Tendsto (fun i => hsDistance (B i * A i * (B i)⁻¹) 1) ω (𝓝 0)
    simpa only [hs_conj_eq] using hA

abbrev GroupQuotient := Seqs dim ⧸ nullSubgroup ω dim

def q : Seqs dim →* GroupQuotient ω dim :=
  QuotientGroup.mk' (nullSubgroup ω dim)

theorem q_eq_one_iff (A : Seqs dim) :
    q ω dim A = 1 ↔ Tendsto (fun i => hsDistance (A i) 1) ω (𝓝 0) :=
  QuotientGroup.eq_one_iff A

theorem q_eq_iff (A B : Seqs dim) :
    q ω dim A = q ω dim B ↔ Tendsto (fun i => hsDistance (A i) (B i)) ω (𝓝 0) := by
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, q_eq_one_iff]
  change Tendsto (fun i => hsDistance (A i * (B i)⁻¹) 1) ω (𝓝 0) ↔ _
  have h (i : ι) : hsDistance (A i * (B i)⁻¹) 1 = hsDistance (A i) (B i) := by
    simpa only [mul_inv_cancel] using hsDistance_right (B i)⁻¹ (A i) (B i)
  simp only [h]

/-- A uniform positive lower bound makes the limiting word nontrivial. -/
theorem survives [NeBot ω] (A : Seqs dim) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ᶠ i in ω, ε ≤ hsDistance (A i) 1) : q ω dim A ≠ 1 := by
  intro e
  exact hε.not_ge (ge_of_tendsto ((q_eq_one_iff ω dim A).1 e) h)

/-- Asymptotically multiplicative representatives, including representatives
selected from growing local word lists, define an exact homomorphism. -/
def ofAsymptoticMul [Monoid G] (U : G → Seqs dim)
    (hOne : Tendsto (fun i => hsDistance (U 1 i) 1) ω (𝓝 0))
    (hMul : ∀ a b, Tendsto (fun i => hsDistance (U (a * b) i) (U a i * U b i)) ω (𝓝 0)) :
    G →* GroupQuotient ω dim where
  toFun g := q ω dim (U g)
  map_one' := (q_eq_one_iff ω dim _).2 hOne
  map_mul' a b := by
    rw [← map_mul]
    exact (q_eq_iff ω dim _ _).2 (hMul a b)

def sequenceHom [Monoid G] (φ : (i : ι) → G →* U (Fin (dim i))) : G →* Seqs dim where
  toFun g i := φ i g
  map_one' := funext fun i => map_one (φ i)
  map_mul' a b := funext fun i => map_mul (φ i) a b

/-- A family of tested free-group assignments passes to an exact representation
of the presented quotient whenever each tested relator has vanishing defect. -/
def presentedHom (r : K → FreeGroup I) (φ : (i : ι) → FreeGroup I →* U (Fin (dim i)))
    (hr : ∀ k, Tendsto (fun i => hsDistance (φ i (r k)) 1) ω (𝓝 0)) :
    PresentedGroup (Set.range r) →* GroupQuotient ω dim :=
  QuotientGroup.lift _ ((q ω dim).comp (sequenceHom dim φ)) (by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨k, rfl⟩
    exact (q_eq_one_iff ω dim _).2 (hr k))

theorem presentedHom_mk (r : K → FreeGroup I) (φ : (i : ι) → FreeGroup I →* U (Fin (dim i)))
    (hr : ∀ k, Tendsto (fun i => hsDistance (φ i (r k)) 1) ω (𝓝 0)) (w : FreeGroup I) :
    presentedHom ω dim r φ hr (PresentedGroup.mk (Set.range r) w) =
      q ω dim (fun i => φ i w) := rfl

theorem presentedHom_survives [NeBot ω] (r : K → FreeGroup I)
    (φ : (i : ι) → FreeGroup I →* U (Fin (dim i)))
    (hr : ∀ k, Tendsto (fun i => hsDistance (φ i (r k)) 1) ω (𝓝 0)) (w : FreeGroup I)
    {ε : ℝ} (hε : 0 < ε) (h : ∀ᶠ i in ω, ε ≤ hsDistance (φ i w) 1) :
    presentedHom ω dim r φ hr (PresentedGroup.mk (Set.range r) w) ≠ 1 := by
  rw [presentedHom_mk]
  exact survives ω dim _ hε h

end Papers.LowTotalDegree.BCSHalting.TracialUnitaryQuotient
