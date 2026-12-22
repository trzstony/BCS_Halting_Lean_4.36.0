module

public import Papers.LowTotalDegree.BCSHalting.HaltingLCSCodeViewModel
import Mathlib.Tactic

/-! Composition of ordered robust view tests with independently indexed
auxiliary strings. Inner input slots may point to the same outer bit. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSCodeView

open CVY CVY.Weighted
open scoped BigOperators

variable {R : Type} [Fintype R] {T : R → Type} [∀ r, Fintype (T r)]
  {k n N : ℕ} {a : R → ℕ}

def flatViews (W : (r : R) → Views (a r) (T r))
    (innerNames : (r : R) → Fin (a r) → Fin N) : Views N (Σ r, T r) where
  width q := (W q.1).width q.2
  positive q := (W q.1).positive q.2
  index q j := innerNames q.1 ((W q.1).index q.2 j)
  legal q := (W q.1).legal q.2

def flatLaw (p : PMF R) (q : ∀ r, PMF (T r)) : PMF (Σ r, T r) :=
  p.bind fun r => (q r).map (Sigma.mk r)

theorem expect_flatLaw (p : PMF R) (q : ∀ r, PMF (T r)) (f : (Σ r, T r) → ℝ) :
    bitRealExpect (flatLaw p q) f =
      bitRealExpect p (fun r => bitRealExpect (q r) (fun t => f ⟨r,t⟩)) := by
  simp only [flatLaw, bitRealExpect_bind, bitRealExpect_map]
  rfl

def viewUniform (V : Views k R) (r : R) : PMF (Fin (V.width r)) :=
  letI : Nonempty (Fin (V.width r)) := ⟨⟨0, V.positive r⟩⟩
  bitUniform _

omit [Fintype R] in
theorem viewDistance_eq_inputDistance (V : Views k R) (r : R) (x : Word (V.width r)) :
    viewDistance V r x = inputDistance (V.legal r) (viewUniform V r) x := by
  let _ : Nonempty (Fin (V.width r)) := ⟨⟨0, V.positive r⟩⟩
  have he (y : Word (V.width r)) :
      distPMF (viewUniform V r) x y = distView V r x y := bitRealExpect_uniform _
  apply le_antisymm
  · rw [inputDistance, he]
    exact viewDistance_le V r x _
  · rw [viewDistance, ← he]
    exact nearest_le (V.legal r) (viewUniform V r) x _

/-- Taking an outer test then its own uniform-input tester multiplies the
two robustness constants. The statement requires the exact wiring of inner
input slots, without imposing injectivity on them. -/
theorem robust_flatViews (V : Views k R) (W : (r : R) → Views (a r) (T r))
    (p : PMF R) (q : ∀ r, PMF (T r)) (C : Submodule Bit (Word n))
    (μ : PMF (Fin n)) (input : Fin n → Fin k)
    (outerNames : Fin k → Fin N) (innerNames : (r : R) → Fin (a r) → Fin N)
    (innerInput : (r : R) → Fin (V.width r) → Fin (a r))
    (wire : ∀ r j, innerNames r (innerInput r j) = outerNames (V.index r j))
    {K J : ℝ} (hK : 0 ≤ K)
    (hOuter : Robust V p C μ input K)
    (hInner : ∀ r, Robust (W r) (q r) (V.legal r) (viewUniform V r) (innerInput r) J) :
    Robust (flatViews W innerNames) (flatLaw p q) C μ (outerNames ∘ input) (K * J) := by
  intro table
  let table' := table ∘ outerNames
  let g (r : R) := bitRealExpect (q r) (fun t =>
    viewDistance (W r) t (restrict (W r) t (table ∘ innerNames r)))
  have hpoint (r : R) : viewDistance V r (restrict V r table') ≤ J * g r := by
    rw [viewDistance_eq_inputDistance]
    have eq : restrict V r table' = (table ∘ innerNames r) ∘ innerInput r := by
      funext j
      change table (outerNames (V.index r j)) = table (innerNames r (innerInput r j))
      rw [wire]
    rw [eq]
    exact hInner r (table ∘ innerNames r)
  calc
    _ ≤ K * bitRealExpect p (fun r => viewDistance V r (restrict V r table')) := hOuter table'
    _ ≤ K * bitRealExpect p (fun r => J * g r) :=
      mul_le_mul_of_nonneg_left (realExpect_mono _ hpoint) hK
    _ = _ := by
      rw [realExpect_const_mul, mul_assoc, expect_flatLaw]
      rfl

end Papers.LowTotalDegree.BCSHalting.HaltingLCSCodeView
