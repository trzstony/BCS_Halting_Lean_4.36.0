import Section8FiniteTransferDefect
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! The finite test families are precisely off-column root pairs
times the current coefficient space. Varying pair indices select one
fixed pair on an ultrafilter-large set. -/

noncomputable section
namespace HaltingLCS.SpectralRoots.Section8FiniteTransferReps

open Papers.LowTotalDegree.BCSHalting
open Filter Matrix RootSystem Section8FiniteTransferDefect TracialUnitaryQuotient

variable {I A G : Type} [Fintype I] [DecidableEq I]
variable [Ring A] [Algebra (ZMod 2) A] [Group G] [RootSystem I A G]
variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ) (φ : G →* GroupQuotient (Ω : Filter ℕ) dim)

local notation "U[" n "]" => unitary (Matrix (Fin (dim n)) (Fin (dim n)) ℂ)

abbrev Pair (i : I) := {p : I × I // p.1 ≠ p.2 ∧ p.2 ≠ i}

def pairRoot {i : I} (p : Pair i) (a : A) : G := root p.val.1 p.val.2 p.property.1 a

omit [Fintype I] [DecidableEq I] in
theorem pair_mem {i : I} (p : Pair i) (E : Submodule (ZMod 2) A) (a : E) :
    (pairRoot p a.val : G) ∈ exactTests i E :=
  ⟨p.val.1,p.val.2,p.property.1,p.property.2,a.val,a.property,rfl⟩

theorem eventually_const {X : Type} [Finite X] (f : ℕ → X) :
    ∃ x : X, ∀ᶠ n in (Ω : Filter ℕ), f n = x :=
  Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun n => ⟨f n,rfl⟩)

theorem q_eq_of_eventually (a b : Seqs dim)
    (h : ∀ᶠ n in (Ω : Filter ℕ), a n = b n) :
    TracialUnitaryQuotient.q Ω dim a = TracialUnitaryQuotient.q Ω dim b := by
  apply (TracialUnitaryQuotient.q_eq_iff _ _ _ _).2
  apply tendsto_const_nhds.congr'
  exact h.mono fun n he => by
    change (0 : ℝ) = SlofstraSixRows.hsDistance (a n) (b n)
    rw [he,TracialUnitaryQuotient.distance_self]

/-- Lift the actual fixed off-column representatives. Varying sections
need no continuity or measurable choice: the pair type is finite. -/
def fixedPairTests (i : I) (E : Submodule (ZMod 2) A) (A₀ : ℕ → Type)
    (ℓ : (∀ n, A₀ n) → E) (hSurj : Function.Surjective ℓ)
    (unitAt : ∀ n, Pair i → A₀ n → U[n])
    (hLift : ∀ (p : Pair i) (a : ∀ n, A₀ n),
      TracialUnitaryQuotient.q Ω dim (fun n => unitAt n p (a n)) =
        φ (pairRoot p (ℓ a).val)) :
    VaryingTests dim Ω φ i E (fun n => Pair i × A₀ n) := by
  classical
  let pOf (t : ∀ n, Pair i × A₀ n) := (eventually_const Ω (fun n => (t n).1)).choose
  have hP (t : ∀ n, Pair i × A₀ n) : ∀ᶠ n in (Ω : Filter ℕ), (t n).1 = pOf t :=
    (eventually_const Ω (fun n => (t n).1)).choose_spec
  refine
    { unitAt := fun n p => unitAt n p.1 p.2
      rootOf := fun t => pairRoot (pOf t) (ℓ fun n => (t n).2).val
      lift := ?_
      valid := fun t => pair_mem (pOf t) E (ℓ fun n => (t n).2)
      covers := ?_ }
  · intro t
    exact (q_eq_of_eventually dim Ω _ _ ((hP t).mono fun n hn =>
      congrArg (fun p => unitAt n p (t n).2) hn)).trans
      (hLift (pOf t) (fun n => (t n).2))
  · rintro _ ⟨j,k,hjk,hki,a,ha,rfl⟩
    obtain ⟨x,hx⟩ := hSurj ⟨a,ha⟩
    let p : Pair i := ⟨(j,k),hjk,hki⟩
    let t (n : ℕ) : Pair i × A₀ n := (p,x n)
    obtain ⟨n,hn⟩ := (hP t).exists
    change p = pOf t at hn
    refine ⟨t,?_⟩
    change pairRoot (pOf t) (ℓ x).val = _
    rw [← hn,hx]
    rfl

end HaltingLCS.SpectralRoots.Section8FiniteTransferReps
