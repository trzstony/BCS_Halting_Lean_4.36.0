module

public import Papers.LowTotalDegree.BCSHalting.PrecisionColumnCoefficientTransfer
public import Papers.LowTotalDegree.BCSHalting.PrecisionReplayedComponent
import Mathlib.Tactic

/-! The single matrix-indexed table of the chosen component replays any
representative of a coefficient germ, including the four input relators. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionSelectedComponentAvailability

open Turing Filter Matrix MatrixMachineWitness MatrixGroupGeneration
open PrecisionFiniteCompiler PrecisionCountersequence PrecisionSelectedKills
open PrecisionKilledComponent PrecisionTableAction PrecisionCircuitAction PrecisionGermGates
open CenterSignRounding CornerBasisTransfer CornerWordTransport
open PrecisionRoundedGateReplay PrecisionColumnCoefficientTransfer
open CorrectedCodeMatrixAction FiniteMatrixSpecialization
open PrecisionCompilerGermAction PrecisionFiniteCircuitGerms MatrixMachineSubgroups
open FiniteGateActionLaws FiniteModuleExtraction
open HaltingGroupWitness (value)
open scoped Topology

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
variable {n : ℕ} {h : Bounds n} {M₀ : TM0.Machine Γ Λ}
variable (a : ℕ → Counterexample n h M₀) (Ω : Ultrafilter ℕ)
local notation "l" => (Ω : Filter ℕ)
local notation "B" => gateRing l (tiles a)
local notation "Idx" => Fin (n + 1 + 3)

theorem roots_eventually_tested (hk : Tendsto (k a) l atTop)
    {i j : Idx} (hij : i ≠ j) (b : B) (x : ℕ → MatrixMachineWitness.A)
    (hx : (x : Germ l MatrixMachineWitness.A) = b.val) :
    ∀ᶠ t in l, transvectionUnit i j hij (x t) ∈ testCarrier n (f a) w (k a) t := by
  let r : R l (n + 1) (f a) w := (⟨(i, j), hij⟩, b)
  obtain ⟨g, hg, hav⟩ := available_representatives (f a) w l (k a)
    (fun d => hk (eventually_ge_atTop d))
  have he : x =ᶠ[l] g b := Germ.coe_eq.mp (hx.trans (hg b).symm)
  filter_upwards [hav b, hk (eventually_ge_atTop 1), he]
    with k hp hk he
  rw [he, testCarrier_eq]
  have hletter (t : R l (n + 1) (f a) w × Bool) (ht : t ∈ [(r, false)]) :
      t.1 ∈ letters l (n + 1) (f a) w (PrecisionSelectedKills.k a) g k := by
    obtain rfl := List.mem_singleton.mp ht
    exact hp
  have hs := eligible l (n + 1) (f a) w (PrecisionSelectedKills.k a)
    (PrecisionLambda.lambdaWords (n + 1)) g k [(r, false)] hk hletter
  simpa only [GermWordCoverage.word, GermWordCoverage.signed, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, Bool.false_eq_true, ite_false, mul_one,
    ElementaryGermAction.generator] using hs

end Papers.LowTotalDegree.BCSHalting.PrecisionSelectedComponentAvailability
