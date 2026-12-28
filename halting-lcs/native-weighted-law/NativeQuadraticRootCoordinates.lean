import NativeQuadraticRegistryModel
import NativeActualRootSelectedModel
import NativeActualRootHonestLinear
import NativeStableRootCodeTransport

/-! A physical root packet input and the mathematical quadratic registry
index precisely the same ordered degree-four coefficient rows and rational
weights. The stable root code installation is dimension-independent. -/
set_option autoImplicit false
set_option maxHeartbeats 660000
namespace HaltingLCS.NativeQuadraticRowRegistry
open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.NativeQuadraticAnalytic
open NativeRootKernelChecks (labels compileInput)
open NativeRootMassArithmetic (Fraction value)
open NativeActualRootHonestLinear (ambientWidth label ambientWidth_exact)
open NativeQuadraticDense (alphabetSize)
open NativeWordArrays (words)
open LiteralTests (Root)

noncomputable section
variable {T : Wang.TileSet} {r : ℕ} {hr : 4 < r}
variable (R : RowRegistry T r hr) (q : Root r hr)

local notation "D₀" => rowPairRegistry R
local notation "r₀" => R.rows q

def rootInput : NativeRootKernelChecks.Input := ((D₀).dim,r₀)
local notation "X₀" => rootInput R q

theorem labelCount : (labels X₀).length = (r₀).length := by
  unfold labels rootInput
  simp

def labelOrd : Fin (labels X₀).length ≃ Fin (r₀).length := finCongr (labelCount R q)

theorem labelCount_width : (labels X₀).length = (D₀).width q :=
  labelCount R q

def widthOrd : Fin (labels X₀).length ≃ Fin ((D₀).width q) :=
  finCongr (labelCount_width R q)

def μroot : PMF (Fin (labels X₀).length) := ((D₀).law q).map (widthOrd R q).symm

def fractions (i : Fin (labels X₀).length) : Fraction :=
  ((r₀).get (labelOrd R q i)).2

private theorem map_symm_apply {A B : Type} (e : A ≃ B) (s : PMF B) (i : A) :
    (s.map e.symm) i = s (e i) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (e i)]
  · rw [ite_eq_left (e.symm_apply_apply i).symm]
  · intro a ha
    exact ite_eq_right (fun h => ha ((e.apply_symm_apply a).symm.trans (congrArg e h.symm)))

theorem μroot_apply (i : Fin (labels X₀).length) :
    μroot R q i = ((D₀).law q) (widthOrd R q i) :=
  map_symm_apply (widthOrd R q) ((D₀).law q) i

private theorem ofFn_get_cast {A B : Type} (r : List A) (f : A → B)
    {n : ℕ} (h : n = r.length) :
    List.ofFn (fun i : Fin n => f (r.get (i.cast h))) = r.map f := by
  subst n
  exact List.ofFn_getElem_eq_map r f

theorem fractions_exact :
    List.ofFn (fractions R q) = (compileInput X₀).2 :=
  ofFn_get_cast r₀ Prod.snd (labelCount R q)

theorem fractions_mass (i : Fin (labels X₀).length) :
    NativeKernelRealDrawLaw.value (fractions R q i) = (μroot R q i).toReal := by
  rw [μroot_apply]
  have h := rowPairRegistry_law_value R q (labelOrd R q i)
  change NativeKernelRealDrawLaw.value (fractions R q i) =
    (((D₀).law q) (labelOrd R q i)).toReal
  rw [h]
  simp only [fractions, NativeKernelRealDrawLaw.value, value, Rat.cast_div, Rat.cast_natCast]

theorem labels_pos : 0 < (labels X₀).length := by
  obtain ⟨i,_⟩ := (μroot R q).support_nonempty
  exact Nat.zero_lt_of_lt i.isLt

theorem label_width (b : NativeCoefficientRows.Row) (hb : b ∈ labels X₀) :
    b.length = X₀.1 := by
  change b ∈ (r₀).map Prod.fst at hb
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
  exact R.widthExact q a ha

theorem fraction_pos (i : Fin (labels X₀).length) :
    0 < (fractions R q i).1 ∧ 0 < (fractions R q i).2 := by
  have hp := R.positive q ((r₀).get (labelOrd R q i)) (List.get_mem ..)
  change 0 < value (fractions R q i) at hp
  constructor
  · by_contra! h
    have hz : (fractions R q i).1 = 0 := by omega
    simp [value,hz] at hp
  · by_contra! h
    have hz : (fractions R q i).2 = 0 := by omega
    simp [value,hz] at hp

theorem ambient_eq : ambientWidth X₀ = (D₀).dim := ambientWidth_exact X₀

theorem labels_agree (i : Fin ((D₀).width q)) (j : Fin (D₀).dim) :
    codeVector D₀ q i j =
      label X₀ (i.cast (labelCount_width R q).symm)
        (j.cast (ambient_eq R q).symm) := by
  have hv := congrFun (rowPairRegistry_coordinates R q i) j
  refine hv.trans ?_
  simp only [label,NativeBinarySelection.rowVec,labels,rootInput,List.get_eq_getElem,List.getElem_map]
  rfl

theorem masses_agree (i : Fin ((D₀).width q)) :
    ((D₀).law q) i = μroot R q (i.cast (labelCount_width R q).symm) := by
  rw [μroot_apply]
  exact congrArg (fun k : Fin ((D₀).width q) => ((D₀).law q) k) (Fin.ext rfl)

def installation (C : NativeStableRootCode.Model (label X₀) (μroot R q)) :
    NativeStableRootCode.Installation C (codeVector D₀ q) ((D₀).law q)
      (labelCount_width R q) :=
  NativeStableRootCode.installation C (ambient_eq R q) (labelCount_width R q)
    (labels_agree R q) (masses_agree R q)

def rootModel :=
  NativeActualRootSelectedModel.model X₀ (fractions R q) (μroot R q)
    (fractions_exact R q) (fractions_mass R q) (labels_pos R q) (label_width R q)
    (fun j => (fraction_pos R q j).1) (fun j => (fraction_pos R q j).2)

def actualModels (R : RowRegistry T r hr) :
    ∀ q, NativeStableRootCode.Model (codeVector (rowPairRegistry R) q) ((rowPairRegistry R).law q) :=
  fun q => (installation R q (rootModel R q)).model

#print axioms actualModels
#print axioms installation
end
end HaltingLCS.NativeQuadraticRowRegistry
