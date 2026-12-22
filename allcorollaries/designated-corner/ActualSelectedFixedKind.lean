import Papers.LowTotalDegree.BCSHalting.TracialUnitaryQuotient
import Mathlib.Order.Filter.Ultrafilter.Basic

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! A varying choice among the fixed generator kinds represents a single
kind in the ultraproduct. Its coefficient section may still vary freely. -/
namespace HaltingLCS.ActualSelectedBlock

open Papers.LowTotalDegree.BCSHalting
open Filter Matrix
open TracialUnitaryQuotient SlofstraSixRows
open scoped Topology

noncomputable section

variable {K : Type} [Finite K] {D : ℕ → Type}
variable (Ω : Ultrafilter ℕ) (d : ℕ → ℕ)
variable (V : ∀ i, K × D i → unitary (Matrix (Fin (d i)) (Fin (d i)) ℂ))

def varyingKind (s : ∀ i, K × D i) : GroupQuotient (Ω : Filter ℕ) d :=
  q (Ω : Filter ℕ) d (fun i => V i (s i))

def fixedKind (k : K) (a : ∀ i, D i) : GroupQuotient (Ω : Filter ℕ) d :=
  varyingKind Ω d V (fun i => (k,a i))

theorem varyingKind_eq_fixed (s : ∀ i, K × D i) :
    ∃ k, varyingKind Ω d V s = fixedKind Ω d V k (fun i => (s i).2) := by
  have he : ∀ᶠ i in (Ω : Filter ℕ), ∃ k : K, (s i).1 = k :=
    Eventually.of_forall (fun i => ⟨(s i).1,rfl⟩)
  obtain ⟨k,hk⟩ := (Ultrafilter.eventually_exists_iff (f := Ω)).mp he
  refine ⟨k,(q_eq_iff (Ω : Filter ℕ) d _ _).mpr ?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [hk] with i hi
  rw [show s i = (k, (s i).2) from Prod.ext hi rfl, distance_self]

theorem varyingKind_range :
    Set.range (varyingKind Ω d V) = Set.range (fun s : K × ((i : ℕ) → D i) =>
      fixedKind Ω d V s.1 s.2) := by
  ext x
  constructor
  · rintro ⟨s,rfl⟩
    obtain ⟨k,hk⟩ := varyingKind_eq_fixed Ω d V s
    exact ⟨(k,fun i => (s i).2),hk.symm⟩
  · rintro ⟨⟨k,a⟩,rfl⟩
    exact ⟨fun i => (k,a i),rfl⟩

end
end HaltingLCS.ActualSelectedBlock
