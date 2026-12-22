import NativeActualPairedCertificate
import NativeActualRootHonestLinear

/-! The actual registry's checked rational law at the root compiler
input indexes exactly the same physical fraction list. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 660000
namespace HaltingLCS.NativeActualPairedInputs

open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.NativeBasisParametricJoint
open HaltingLCS.NativeHaltingLCSSpecification
open HaltingLCS.NativeActualRootPackets (RawInput register register_spec tiles)
open HaltingLCS.NativeRootKernelChecks (labels compileInput)
open HaltingLCS.NativeRootMassArithmetic (Fraction value)
open HaltingLCS.NativeLiteralFiveEmission (manuscriptRank manuscriptRank_gt)
open HaltingLCS.LiteralTests (Root)

noncomputable section
attribute [local irreducible] pairedRowRegistry register

variable {nq ns : ℕ}
variable (eq : BinaryPairedPrefix.States ≃ Fin nq)
variable (es : BinaryUniversalPrefix.Tape ≃ Fin ns) (p : RawInput)
variable (q : Root manuscriptRank manuscriptRank_gt)

local notation "R₀" => pairedRowRegistry eq es p
local notation "D₀" => rowPairRegistry (pairedRowRegistry eq es p)
local notation "r₀" => (R₀).rows q

def rootInput : NativeRootKernelChecks.Input := ((register eq es p).2.length,r₀)

local notation "x₀" => rootInput eq es p q

theorem labelCount : (labels x₀).length = (r₀).length := by
  unfold labels rootInput
  simp

def labelOrd : Fin (labels x₀).length ≃ Fin ((r₀).length) := finCongr (labelCount eq es p q)

theorem labelCount_width : (labels x₀).length = (D₀).width q :=
  labelCount eq es p q

def widthOrd : Fin (labels x₀).length ≃ Fin ((D₀).width q) :=
  finCongr (labelCount_width eq es p q)

def μroot : PMF (Fin (labels x₀).length) := ((D₀).law q).map (widthOrd eq es p q).symm

def fractions (i : Fin (labels x₀).length) : Fraction :=
  ((r₀).get (labelOrd eq es p q i)).2

theorem map_symm_apply {Q I : Type} (e : I ≃ Q) (s : PMF Q) (i : I) :
    (s.map e.symm) i = s (e i) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (e i)]
  · rw [ite_eq_left (e.symm_apply_apply i).symm]
  · intro a ha
    exact ite_eq_right (fun h => ha ((e.apply_symm_apply a).symm.trans (congrArg e h.symm)))

theorem μroot_apply (i : Fin (labels x₀).length) :
    μroot eq es p q i = ((D₀).law q) (widthOrd eq es p q i) :=
  map_symm_apply (widthOrd eq es p q) ((D₀).law q) i

private theorem ofFn_get_cast {A B : Type} (r : List A) (f : A → B)
    {n : ℕ} (h : n = r.length) :
    List.ofFn (fun i : Fin n => f (r.get (i.cast h))) = r.map f := by
  subst n
  exact List.ofFn_getElem_eq_map r f

theorem fractions_exact :
    List.ofFn (fractions eq es p q) = (compileInput x₀).2 :=
  ofFn_get_cast r₀ Prod.snd (labelCount eq es p q)

theorem fractions_mass (i : Fin (labels x₀).length) :
    NativeKernelRealDrawLaw.value (fractions eq es p q i) = (μroot eq es p q i).toReal := by
  rw [μroot_apply]
  have h := rowPairRegistry_law_value R₀ q (labelOrd eq es p q i)
  change NativeKernelRealDrawLaw.value (fractions eq es p q i) =
    (((D₀).law q) (labelOrd eq es p q i)).toReal
  rw [h]
  simp only [fractions, NativeKernelRealDrawLaw.value, value, Rat.cast_div, Rat.cast_natCast]

theorem labels_pos : 0 < (labels x₀).length := by
  obtain ⟨i,_⟩ := (μroot eq es p q).support_nonempty
  exact Nat.zero_lt_of_lt i.isLt

theorem label_width (b : NativeCoefficientRows.Row) (hb : b ∈ labels x₀) :
    b.length = x₀.1 := by
  change b ∈ (r₀).map Prod.fst at hb
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
  exact ((R₀).widthExact q a ha).trans (register_spec eq es p).mark_width.symm

theorem fraction_pos (i : Fin (labels x₀).length) :
    0 < (fractions eq es p q i).1 ∧ 0 < (fractions eq es p q i).2 := by
  let j := labelOrd eq es p q i
  have hp : 0 < value (fractions eq es p q i) :=
    (R₀).positive q ((r₀).get j) (List.get_mem ..)
  constructor
  · by_contra! h
    have hz : (fractions eq es p q i).1 = 0 := by omega
    simp [value,hz] at hp
  · by_contra! h
    have hz : (fractions eq es p q i).2 = 0 := by omega
    simp [value,hz] at hp

end
end HaltingLCS.NativeActualPairedInputs

#print axioms HaltingLCS.NativeActualPairedInputs.fractions_exact
#print axioms HaltingLCS.NativeActualPairedInputs.fractions_mass
#print axioms HaltingLCS.NativeActualPairedInputs.label_width
#print axioms HaltingLCS.NativeActualPairedInputs.fraction_pos
