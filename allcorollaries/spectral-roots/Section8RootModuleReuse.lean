import SteinbergRoots
import Papers.LowTotalDegree.BCSHalting.CorrectedCodeRootAction
import Papers.LowTotalDegree.BCSHalting.TracialCenterSignModule
import Mathlib.Tactic

/-! Direct reuse of the checked algebraic module construction of §8
Step 9, on the actual root-generated action. The old elementary
matrix wrapper is deliberately not used. -/

noncomputable section
namespace HaltingLCS.SpectralRoots.Section8RootModuleReuse

open RootSystem
open Papers.LowTotalDegree.BCSHalting
open EJClassTwoAngle CorrectedCodeRootAction
open TracialUnitaryQuotient TracialCenterSignModule

variable {I A G : Type} [Fintype I] [Ring A] [Group G] [RootSystem I A G]
variable {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
variable (ρ : G →* Module.End (ZMod 2) M)

open Classical in
def actionRoot (i j : I) (a : A) : Module.End (ZMod 2) M :=
  if h : i ≠ j then ρ (root i j h a) else 1

omit [Fintype I] in
theorem actionRoot_offDiagonal (i j : I) (h : i ≠ j) (a : A) :
    actionRoot ρ i j a = ρ (root i j h a) := by
  simp only [actionRoot,dite_eq_left h]

/-- An action of the actual roots supplies the older exact code-module
interface verbatim, with the same coefficient ring. -/
def roots (hI : 4 ≤ Fintype.card I) : CorrectedCodeRootAction.Roots I A M where
  act := actionRoot ρ
  fresh := fresh_of_card I hI
  zero i j hij x := by
    rw [actionRoot_offDiagonal ρ i j hij, root_zero, map_one]
    rfl
  add i j hij a b x := by
    simp only [actionRoot_offDiagonal ρ i j hij, root_add, map_mul, mul_apply_eq_comp]
  commute i j k l hij hkl hjk hli a b x := by
    simp only [actionRoot_offDiagonal ρ i j hij, actionRoot_offDiagonal ρ k l hkl]
    have hh := congrArg (fun g : G => ρ g x) (root_commute i j k l hij hkl hjk hli a b).eq
    simpa only [map_mul, mul_apply_eq_comp] using hh
  chain i j k hij hik hjk a b x := by
    simp only [actionRoot_offDiagonal ρ i j hij, actionRoot_offDiagonal ρ j k hjk,
      actionRoot_offDiagonal ρ i k hik]
    let s : G := root i j hij a
    let t : G := root j k hjk b
    let u : G := root i k hik (a*b)
    have hc : EJClassTwoAngle.commutator s t = u := root_chain i j k hij hjk hik a b
    have he : s*t = u*(t*s) := by rw [← hc]; unfold EJClassTwoAngle.commutator; group
    have hh := congrArg (fun g : G => ρ g x) he
    simpa only [s,t,u,map_mul,mul_apply_eq_comp] using hh

/-- The actual formula of Step 9, independent of the auxiliary
choice of a different column j. -/
theorem representation_evaluate (hI : 4 ≤ Fintype.card I) (a : A)
    (u : code (roots ρ hI)) {i j : I} (hij : i ≠ j) :
    evaluate (roots ρ hI) i (CorrectedCodeRootAction.representation (roots ρ hI) a u) =
      ρ (root i j hij a) (evaluate (roots ρ hI) j u) - evaluate (roots ρ hI) j u := by
  rw [CorrectedCodeRootAction.representation_evaluate _ a u hij]
  change actionRoot ρ i j a (evaluate (roots ρ hI) j u) - _ = _
  rw [actionRoot_offDiagonal ρ i j hij]

variable {N : Type} (dim : N → ℕ) (F : Filter N)
variable {J : N → Type} [∀ n, Fintype (J n)] [∀ n, DecidableEq (J n)]
variable (Z : ∀ n, CenterSignRounding.Atoms (J n) (Fin (dim n)))
variable (φ : G →* GroupQuotient F dim)
variable (hPres : ∀ g x, x ∈ signSubgroup dim F Z → φ g * x * (φ g)⁻¹ ∈ signSubgroup dim F Z)

/-- The binary group of actual tracial center signs is the original
module of the recovered coordinate representation. -/
def tracialRoots (hI : 4 ≤ Fintype.card I) : CorrectedCodeRootAction.Roots I A (SignModule dim F Z) :=
  roots (signAction dim F Z φ hPres) hI

def tracialRepresentation (hI : 4 ≤ Fintype.card I) :
    A →+* Module.End (ZMod 2) (code (tracialRoots (A := A) dim F Z φ hPres hI)) :=
  CorrectedCodeRootAction.representation (tracialRoots (A := A) dim F Z φ hPres hI)

end HaltingLCS.SpectralRoots.Section8RootModuleReuse
