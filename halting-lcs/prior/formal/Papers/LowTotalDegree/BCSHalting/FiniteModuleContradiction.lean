module

public import Papers.LowTotalDegree.BCSHalting.FiniteModuleExtraction
import Mathlib.Tactic

/-! Logical closure of Proposition uniform from the analytic extraction
interface. The input and the precision can vary along the bad sequence.
The analytic existence of the corrected limiting action is deliberately
not proved or hidden in this module. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.FiniteModuleContradiction

open Filter FiniteCodeClasses FiniteClassModule FiniteGateActionLaws FiniteModuleExtraction

/-- What the analytic sign correction and ring-action lemmas must supply
on a bad sequence. The fields are sequence-level assertions, not
coordinate exactness nor a numerical cutoff. -/
structure LimitWitness (l : Filter ℕ) (T : ℕ → Wang.TileSet) where
  Signs : ℕ → Type
  Code : Type
  [signsFinite : ∀ i, Finite (Signs i)]
  [signsNonempty : ∀ i, Nonempty (Signs i)]
  [codeAdd : AddCommGroup Code]
  [codeModule : Module (ZMod 2) Code]
  correction : Data l Signs Code
  addition : AddTransfer correction
  action : Transfer correction T
  kills : ∀ j, action.limitOp (gateGerm l T (equationGate T j)) = 0
  detects : action.limitOp (gateGerm l T (witnessGate T)) ≠ 0

attribute [instance] LimitWitness.signsFinite LimitWitness.signsNonempty
  LimitWitness.codeAdd LimitWitness.codeModule

theorem LimitWitness.eventually_periodic {l : Filter ℕ} [l.NeBot]
    {T : ℕ → Wang.TileSet} (W : LimitWitness l T) :
    ∀ᶠ i in l, Wang.HasDoublyPeriodicTiling (T i) :=
  eventually_periodic_of_limit W.correction T W.addition W.action W.kills W.detects

/-- A limit extraction supplied for every unbounded-precision bad
sequence yields one threshold uniform in the input. The precision is
not held equal to, or bounded independently of, the sequence index. -/
theorem uniform_threshold_from_limit_extraction {Input : Type*}
    (bad : ℕ → Input → Prop) (tiles : Input → Wang.TileSet)
    (hNo : ∀ n u, bad n u → ¬ Wang.HasDoublyPeriodicTiling (tiles u))
    (hExtract : ∀ (precision : ℕ → ℕ) (inputs : ℕ → Input),
      (∀ i, i ≤ precision i) → (∀ i, bad (precision i) (inputs i)) →
      ∃ l : Filter ℕ, l.NeBot ∧ Nonempty (LimitWitness l (tiles ∘ inputs))) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ u, ¬ bad n u := by
  classical
  by_contra! h
  choose precision hprec inputs hbad using h
  obtain ⟨l, hL, ⟨W⟩⟩ := hExtract precision inputs hprec hbad
  let _ : l.NeBot := hL
  obtain ⟨i, hi⟩ := W.eventually_periodic.exists
  exact hNo (precision i) (inputs i) (hbad i) hi

end Papers.LowTotalDegree.BCSHalting.FiniteModuleContradiction
