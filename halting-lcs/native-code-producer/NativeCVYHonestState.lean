import NativeCVYHonestAnswers
import NativeCVYInventory

/-! Supply the honest evaluator with the same field, points, ordinary
lines and grid locations the actual CVY packet producer uses. The only
candidate input is the dense Boolean table. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
set_option exponentiation.threshold 2048
set_option backward.isDefEq.respectTransparency false

namespace HaltingLCS.NativeCVYHonestState

open Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting CVY Tuple
open ProjectionPCPFieldBitNativeCodec ProjectionPCPFieldBitNativePointCode
open HaltingLCS.NativeConcreteKernel HaltingLCS.NativeCVYExposureGeometry
open NativeCVYHonestAnswers NativeCVYDenseLocations
open NativeCVYLines (manuscriptBudget manuscriptBudget_polytime)
open NativeKernelPaddedInterpolation (Word Words encFieldParams)

private theorem gridSide_polytime : ComputableInPolyTime bitGridSide encUnary encUnary :=
  (unary_clog_const 2).comp (unary_max.comp ((const 16).prod id'))

abbrev GridNodes := ℕ × Geom
def encGridNodes : GridNodes ↪ List Bool := encPair encUnary encGeom

def nodeWords (p : GridNodes) : Words :=
  NativeKernelPaddedInterpolation.gridWords (fieldParams p.2,0,bitGridSide p.1,0,[],[])

theorem nodeWords_polytime :
    ComputableInPolyTime nodeWords encGridNodes NativeKernelPaddedInterpolation.encWords := by
  let n := fst encUnary encGeom
  let g := snd encUnary encGeom
  exact NativeKernelPaddedInterpolation.gridWords_polytime.comp
    (g.fst'.fst'.fst'.prod ((const 0).prod ((gridSide_polytime.comp n).prod (const (0,[],[])))))

def grid (p : GridNodes) : NativeCVYHonestGrid.Geometry :=
  ((manuscriptBudget p.1,fieldParams p.2),nodeWords p,locations p.2)

theorem grid_polytime :
    ComputableInPolyTime grid encGridNodes NativeCVYHonestGrid.encGeometry := by
  let n := fst encUnary encGeom
  let g := snd encUnary encGeom
  exact ((manuscriptBudget_polytime.comp n).prod g.fst'.fst'.fst').prod
    (nodeWords_polytime.prod g.snd'.snd'.snd')

def actualGeom (n : ℕ) := NativeCVYInventory.geometry (n,nativeLocations n)
theorem actualGeom_polytime : ComputableInPolyTime actualGeom encUnary encGeom :=
  NativeCVYInventory.geometry_polytime.comp (id'.prod nativeLocations_polytime)

def stateFromWidth (n : ℕ) : Geom × NativeCVYHonestGrid.Geometry :=
  (actualGeom n,grid (n,actualGeom n))

theorem stateFromWidth_polytime : ComputableInPolyTime stateFromWidth encUnary
    (encPair encGeom NativeCVYHonestGrid.encGeometry) :=
  actualGeom_polytime.prod (grid_polytime.comp (id'.prod actualGeom_polytime))

def forBits (bits : Word) : State := (stateFromWidth bits.length,bits)

theorem forBits_polytime : ComputableInPolyTime forBits encBits encState :=
  (stateFromWidth_polytime.comp length_bits).prod id'

theorem forBits_inputAnswer (bits : Word) (i : ℕ) :
    bobAnswer (forBits bits,.inr (.inr i)) = [bits.getD i false] := rfl

noncomputable section

attribute [local instance] NativeConcreteKernel.nativeFintype NativeConcreteKernel.nativeDecEq
local notation "Bit" => ZMod 2
variable {n : ℕ} (S : NativeCVYGeometryExact.Selected n)
local notation "k₀" => NativeCVYLines.manuscriptFieldBits n
local notation "Q" => K S.modulus
local notation "w" => wire S.modulus
local notation "side" => bitGridSide n
local notation "m" => bitOuterDim n
local notation "s" => bitInnerDim n
local instance : Fact (Irreducible (Modulus S.modulus)) := ⟨S.irreducible⟩
local instance : Fact (Modulus S.modulus).Monic := ⟨S.monic⟩
local instance : Fact ((Modulus S.modulus).natDegree = k₀) := ⟨S.degree⟩

theorem actualGeom_field : fieldParams (actualGeom n) = (k₀,residueBoolWord S.modulus) := by
  change (_, (NativeCVYLines.manuscriptFieldWord n).getD []) = _
  rw [S.emitted]
  rfl

theorem actualGeom_innerDim : innerDim (actualGeom n) = s := rfl

theorem actualGeom_locations :
    locations (actualGeom n) = List.ofFn (fun i : Fin n =>
      List.ofFn (w ∘ concreteLocations S.modulus i)) :=
  nativeLocations_exact S.modulus

theorem grid_nodes :
    nodeWords (n,actualGeom n) =
      List.ofFn (w ∘ firstLabels S.modulus (grid_room S.modulus)) := by
  unfold nodeWords NativeKernelPaddedInterpolation.gridWords
  rw [actualGeom_field S]
  change (List.range side).map (Cslib.BitString.lowBits k₀) = _
  apply List.ext_getElem (by simp)
  intro j h₁ h₂
  simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn,Function.comp_apply]
  exact (firstLabels_wire S.modulus (grid_room S.modulus) ⟨j,by simpa using h₁⟩).symm

theorem actualGeom_grid (bits : Word) (x : Fin m → Q) :
    (grid (n,actualGeom n),bits,List.ofFn (w ∘ x)) =
      NativeCVYHonestGrid.fromActual S.modulus (firstLabels S.modulus (grid_room S.modulus))
        (concreteGridLabels n) (manuscriptBudget n) bits x := by
  rw [grid,actualGeom_field S,actualGeom_locations S,grid_nodes S]
  rfl

end
end HaltingLCS.NativeCVYHonestState

#print axioms HaltingLCS.NativeCVYHonestState.forBits_polytime
#print axioms HaltingLCS.NativeCVYHonestState.actualGeom_grid
