module
public import Papers.LowTotalDegree.BCSHalting.TracialLocalCommutant
public import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Tactic

/-! The variably tested conjugates normalize the exact local
commutant and therefore its center. -/
@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.LocalCenterNormalizer
variable {R S : Type} [Ring R]

theorem maps_commutant (u : S → R) (f : R ≃+* R) (x : R)
    (h : ∀ s, Commute (f.symm (u s)) x) :
    f x ∈ Subring.centralizer (Set.range u) := by
  rw [Subring.mem_centralizer_iff]
  rintro _ ⟨s, rfl⟩
  have hh := congrArg f (h s).eq
  simpa only [map_mul, RingEquiv.apply_symm_apply] using hh

def centerIn (C : Subring R) : Set R :=
  {x | x ∈ C ∧ ∀ y ∈ C, Commute x y}

theorem maps_center (C : Subring R) (f : R ≃+* R)
    (h : ∀ x ∈ C, f x ∈ C) (hi : ∀ x ∈ C, f.symm x ∈ C) :
    Set.MapsTo f (centerIn C) (centerIn C) := by
  intro x hx
  refine ⟨h x hx.1, ?_⟩
  intro y hy
  have hh := congrArg f (hx.2 (f.symm y) (hi y hy)).eq
  exact (show Commute (f x) y from by
    simpa only [Commute, SemiconjBy, map_mul, RingEquiv.apply_symm_apply] using hh)

theorem normalizes_relative_center (u : S → R) (f : R ≃+* R)
    (h : ∀ x ∈ Subring.centralizer (Set.range u), ∀ s, Commute (f.symm (u s)) x)
    (hi : ∀ x ∈ Subring.centralizer (Set.range u), ∀ s, Commute (f (u s)) x) :
    Set.MapsTo f (centerIn (Subring.centralizer (Set.range u)))
      (centerIn (Subring.centralizer (Set.range u))) ∧
    Set.MapsTo f.symm (centerIn (Subring.centralizer (Set.range u)))
      (centerIn (Subring.centralizer (Set.range u))) := by
  have hf' (x : R) (hx : x ∈ Subring.centralizer (Set.range u)) :
      f x ∈ Subring.centralizer (Set.range u) := maps_commutant u f x (h x hx)
  have hi' (x : R) (hx : x ∈ Subring.centralizer (Set.range u)) :
      f.symm x ∈ Subring.centralizer (Set.range u) := maps_commutant u f.symm x (hi x hx)
  exact ⟨maps_center _ f hf' hi', maps_center _ f.symm hi' hf'⟩

end Papers.LowTotalDegree.BCSHalting.LocalCenterNormalizer
