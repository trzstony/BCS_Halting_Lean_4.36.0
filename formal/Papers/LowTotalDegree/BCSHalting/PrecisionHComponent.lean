module

public import Papers.LowTotalDegree.BCSHalting.PrecisionHPolarBound
public import Papers.LowTotalDegree.BCSHalting.PrecisionHSelected
import Mathlib.Tactic

/-! The very same selected component carries a uniform estimate for
every available compiler token and every H generator, with precisely
the ambient SOS coefficient and a single vanishing additive slack. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionHComponent

open Turing Filter Matrix Finset MatrixMachineWitness MatrixGroupGeneration
open PrecisionFiniteCompiler PrecisionCountersequence PrecisionSelectedKills
open PrecisionKilledComponent PrecisionHLocal PrecisionHSelected PrecisionHPolarBound
open PrecisionColumnLocal PrecisionTableAction
open UniformWordMatrix CornerWordLocalEnvelope UniformWordProjections
open CenterSignRounding CornerWordTransport PrimitiveGaussianCodes
open scoped Topology BigOperators Matrix.Norms.Frobenius ComplexOrder

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
variable {n : ℕ} {h : Bounds n} {M₀ : TM0.Machine Γ Λ}
variable (a : ℕ → Counterexample n h M₀) (l : Filter ℕ)
variable {J Y : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] [∀ i, Fintype (Y i)]
variable (A : ∀ i, Atoms (J i) (Fin (N a i))) (s : (i : ℕ) → Y i → J i → Bool)

set_option maxHeartbeats 900000 in
-- Do not unfold the compiler token family when specializing the local Sobolev bound.
theorem uniform_selected_h (C : Component a l A s) (hp : ∀ i, Partition (Q a A s i))
    (hn : ∀ i y, Q a A s i y ≠ 0)
    (ρ : (i : ℕ) → Y i → ℝ) (hρ : ∀ i y, 0 ≤ ρ i y) (hRaw : RawBound a A s ρ)
    (hc : Tendsto (fun i => hCost a A s ρ i (C.y i)) l (𝓝 0)) :
    ∃ (H : ∀ i, HGen n → CornerUnitary (Q a A s i (C.y i))) (η : ℕ → ℝ),
      Tendsto η l (𝓝 0) ∧
      ∀ i (g : Token n (f a) w (k a) i) (j : HGen n) (X : Test (Q a A s i (C.y i))),
        locNorm (Q a A s i (C.y i)) ((C.polar i g).val * (H i j).val * (C.polar i g).valᴴ)
          X.val ^ 2 ≤ (ratValue h.Cₕ : ℝ) * (∑ t, locNorm (Q a A s i (C.y i))
            (H i t).val X.val ^ 2) + η i := by
  let (i : ℕ) : Nonempty (Fin (N a i)) := Fin.pos_iff_nonempty.mp (a i).dim_pos
  obtain ⟨hr, H, δ, hδ, hH⟩ := selected_h_polars a l A s C hp ρ hρ hc
  let D : ℝ := |(ratValue h.Cₕ : ℝ)| * ((hGenerators (n + 1)).length : ℝ)
  refine ⟨H, (fun i => ρ i (C.y i) + (16 * C.err i + 8 * δ i) + D * (8 * δ i)), ?_, ?_⟩
  · simpa only [mul_zero, add_zero] using (hr.add
      ((C.err_tends.const_mul (16 : ℝ)).add (hδ.const_mul (8 : ℝ)))).add
        ((hδ.const_mul (8 : ℝ)).const_mul D)
  · intro i g j X
    have ht := CornerProjectedBudget.trace_pos (Q a A s) i (C.y i) (hp i) (hn i (C.y i))
    exact bound_after_polars (a i).unitary ((hp i).pos (C.y i)).isHermitian
      ((hp i).idem (C.y i)) ht g.val j X (C.polar i g) (H i)
      (ratValue h.Cₕ) (ρ i (C.y i)) (C.err i) (δ i)
      (fun t => hRaw i (C.y i) g.val g.property t X) (C.polar_err i g) (hH i)

end Papers.LowTotalDegree.BCSHalting.PrecisionHComponent
