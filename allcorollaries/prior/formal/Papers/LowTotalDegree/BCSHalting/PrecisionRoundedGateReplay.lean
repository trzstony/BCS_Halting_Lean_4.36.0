module

public import Papers.LowTotalDegree.BCSHalting.PrecisionFiniteCircuitGerms
public import Papers.LowTotalDegree.BCSHalting.PrecisionCompilerGermAction
public import Papers.LowTotalDegree.BCSHalting.CorrectedCodeMatrixAction
import Mathlib.Tactic

/-! Replay the compiler's tested coordinate root directly on each
gate value, even when the varying coefficient was not its chosen lift. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionRoundedGateReplay

open Filter Topology Matrix MatrixMachineWitness CorrectedCodeMatrixAction
open ElementaryMatrixGerms FiniteMatrixSpecialization
open TracialUnitaryQuotient FiniteGateActionLaws PrecisionFiniteCircuitGerms
open SlofstraSixRows

variable {I R : Type} [Fintype I] [DecidableEq I] [Ring R]

theorem elementary_eq : elementary I R = elementaryGroup I R := by
  unfold elementary elementaryGroup
  congr 1
  ext x
  constructor
  · rintro ⟨i, j, hij, a, h⟩
    exact ⟨i, j, hij, a, h.symm⟩
  · rintro ⟨i, j, hij, a, h⟩
    exact ⟨i, j, hij, a, h.symm⟩

variable (l : Filter ℕ) (dim : ℕ → ℕ)
variable (B : Subring (Germ l R))

def manuscriptAction (φ : ElementaryGermAction.EL (n := I) l B →* GroupQuotient l dim) :
    elementary I B →* GroupQuotient l dim :=
  φ.comp (Subgroup.inclusion (elementary_eq (I := I) (R := B)).le)

theorem manuscriptAction_root
    (φ : ElementaryGermAction.EL (n := I) l B →* GroupQuotient l dim)
    {i j : I} (hij : i ≠ j) (a : B) :
    manuscriptAction l dim B φ (root i j hij a) =
      φ (ElementaryGermAction.root l B (⟨(i, j), hij⟩, a)) := by
  apply congrArg φ
  exact Subtype.ext rfl

set_option maxHeartbeats 1500000 in
-- Equal algebraic germ lifts are eventually identical coordinatewise.
theorem root_lift
    (read : ∀ k, (Matrix I I R)ˣ → unitary (Matrix (Fin (dim k)) (Fin (dim k)) ℂ))
    (φ : ElementaryGermAction.EL (n := I) l B →* GroupQuotient l dim)
    (repr : B → ℕ → R) (hRepr : ∀ b, (repr b : Germ l R) = b.val)
    (hRoot : ∀ a : ElementaryGermAction.Root l B I,
      φ (ElementaryGermAction.root l B a) =
        TracialUnitaryQuotient.q l dim (fun k => read k
          (ElementaryGermAction.generator l B repr a k)))
    {i j : I} (hij : i ≠ j) (a : B) (x : ℕ → R)
    (hx : (x : Germ l R) = a.val) :
    TracialUnitaryQuotient.q l dim (fun k => read k (transvectionUnit i j hij (x k))) =
      manuscriptAction l dim B φ (root i j hij a) := by
  let r : ElementaryGermAction.Root l B I := (⟨(i, j), hij⟩, a)
  have heq := (manuscriptAction_root l dim B φ hij a).trans (hRoot r)
  refine Eq.trans ?_ heq.symm
  apply (TracialUnitaryQuotient.q_eq_iff _ _ _ _).mpr
  apply tendsto_const_nhds.congr'
  have he := Germ.coe_eq.mp (hx.trans (hRepr a).symm)
  filter_upwards [he] with k hk
  change x k = repr a k at hk
  rw [hk, ElementaryGermAction.generator, distance_self]

abbrev gateRing (T : ℕ → Wang.TileSet) :=
  PrecisionGermGates.circuitSubring
    (fun k z => FourRelatorCompiler.equations (T k) z)
    (fun _ : ℕ => FourRelatorCompiler.witness) l

local notation "B[" l "," T "]" => gateRing l T

set_option maxHeartbeats 1500000 in
-- Evaluate the precision tester at each gate value without choosing a different lift.
theorem varying_gate_root_lift (T : ℕ → Wang.TileSet)
    (read : ∀ k, (Matrix I I A)ˣ → unitary (Matrix (Fin (dim k)) (Fin (dim k)) ℂ))
    (φ : ElementaryGermAction.EL (n := I) l B[l,T] →* GroupQuotient l dim)
    (repr : B[l,T] → ℕ → A) (hRepr : ∀ b, (repr b : Germ l A) = b.val)
    (hRoot : ∀ a : ElementaryGermAction.Root l B[l,T] I,
      φ (ElementaryGermAction.root l B[l,T] a) =
        TracialUnitaryQuotient.q l dim (fun k => read k
          (ElementaryGermAction.generator l B[l,T] repr a k)))
    {i j : I} (hij : i ≠ j) (a : ∀ k, Gate (T k)) :
    TracialUnitaryQuotient.q l dim
      (fun k => read k (transvectionUnit i j hij (a k).val)) =
      manuscriptAction l dim B[l,T] φ (root i j hij (gateRingEmbedding T l (gateGerm l T a))) :=
  root_lift (I := I) (R := A) l dim B[l,T] read φ repr hRepr hRoot hij
    (gateRingEmbedding T l (gateGerm l T a)) (fun k => (a k).val)
    (gateRingEmbedding_val T l a).symm

end Papers.LowTotalDegree.BCSHalting.PrecisionRoundedGateReplay
