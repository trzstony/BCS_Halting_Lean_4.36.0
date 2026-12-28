import NativeQuadraticAnalyticSelectedSpec
import Section8FiniteTransferTiling

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500

namespace HaltingLCS.QuadraticSelected
open HaltingLCS.LiteralTests
open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.DesignatedCorner HaltingLCS.DetectingSupport HaltingLCS.LiteralTests
open HaltingLCS.SpectralRoots.Section8FiniteTransferTiling

noncomputable section
variable (T : Spec)

abbrev toWord := FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ZMod 2)
  (X := T.A)

/-- The actual degree-two space, in the finite-model API's free
algebra coordinates. Change of coordinates is an algebra isomorphism. -/
def gateSpace : Submodule (ZMod 2) (Free (T.A)) :=
  (V1 T).comap (toWord T).toLinearMap

def gateSpaceEquiv : gateSpace T ≃ₗ[ZMod 2] V1 T where
  toFun x := ⟨toWord T x.val,x.property⟩
  invFun x := ⟨(toWord T).symm x.val, by
    change toWord T ((toWord T).symm x.val) ∈ V1 T
    rw [AlgEquiv.apply_symm_apply]
    exact x.property⟩
  left_inv x := Subtype.ext ((toWord T).symm_apply_apply x.val)
  right_inv x := Subtype.ext ((toWord T).apply_symm_apply x.val)
  map_add' x y := Subtype.ext (map_add (toWord T) x.val y.val)
  map_smul' c x := Subtype.ext ((toWord T).toLinearMap.map_smul c x.val)

theorem gateSpace_one : (1 : Free (T.A)) ∈ gateSpace T := by
  change toWord T 1 ∈ V1 T
  rw [map_one]
  exact (firstUnit T).property

abbrev gateSpaceOne : One (gateSpace T) := labelOne (gateSpace T) (gateSpace_one T)

theorem gateSpaceEquiv_one :
    gateSpaceEquiv T ⟨1,gateSpace_one T⟩ = firstUnit T := by
  apply Subtype.ext
  exact map_one (toWord T)

theorem gateSpace_mem_of_degree (p : RelatorExpr (T.A)) (h : degree p ≤ 2) :
    p.polynomial ∈ gateSpace T := by
  change toWord T p.polynomial ∈ V1 T
  rw [polynomial_wordEval]
  exact coefficients_mono h (wordEval_mem p)

theorem gateSpace_support_of_degree (p : RelatorExpr (T.A)) :
    degree p ≤ 2 → GateSupported (gateSpace T) p := by
  induction p with
  | one => intro _; trivial
  | var a =>
    intro h
    exact gateSpace_mem_of_degree T (.var a) h
  | add a b ha hb =>
    intro h
    exact ⟨ha ((Nat.le_max_left _ _).trans h), hb ((Nat.le_max_right _ _).trans h)⟩
  | sub a b ha hb =>
    intro h
    exact ⟨ha ((Nat.le_max_left _ _).trans h), hb ((Nat.le_max_right _ _).trans h)⟩
  | mul a b ha hb =>
    intro h
    exact ⟨ha ((Nat.le_add_right _ _).trans h), hb ((Nat.le_add_left _ _).trans h),
      gateSpace_mem_of_degree T (.mul a b) h⟩

theorem gateSpace_support_rel (p : RelatorExpr (T.A))
    (hp : p ∈ T.rels) : GateSupported (gateSpace T) p :=
  gateSpace_support_of_degree T p (T.hrel p hp)

theorem gateSpace_support_marker (mark : Mark T) :
    GateSupported (gateSpace T) (mark.val) :=
  gateSpace_support_of_degree T _ mark.property

theorem gateSpace_product (g : ProductGate (gateSpace T)) :
    coefficientProduct 2 2 (gateSpaceEquiv T (left (gateSpace T) g)) (gateSpaceEquiv T (right (gateSpace T) g)) =
      firstInclude T (gateSpaceEquiv T (output (gateSpace T) g)) := by
  apply Subtype.ext
  change toWord T g.val.1.val * toWord T g.val.2.val = toWord T (g.val.1.val * g.val.2.val)
  exact (map_mul (toWord T) _ _).symm

theorem gateSpace_rel_label (p : {p // p ∈ T.rels}) :
    gateSpaceEquiv T (label (gateSpace T) p.val.polynomial) = literalRelatorVector T p := by
  rw [label_mem _ ((gateSpace_support_rel T p.val p.property).mem (gateSpace_one T))]
  apply Subtype.ext
  exact polynomial_wordEval p.val

theorem gateSpace_mark_label (mark : Mark T) :
    gateSpaceEquiv T (label (gateSpace T) (mark.val).polynomial) = literalMarker mark := by
  rw [label_mem _ ((gateSpace_support_marker T mark).mem (gateSpace_one T))]
  apply Subtype.ext
  exact polynomial_wordEval _

end
end HaltingLCS.QuadraticSelected

#print axioms HaltingLCS.QuadraticSelected.gateSpace_support_of_degree
#print axioms HaltingLCS.QuadraticSelected.gateSpace_product
#print axioms HaltingLCS.QuadraticSelected.gateSpace_rel_label
#print axioms HaltingLCS.QuadraticSelected.gateSpace_mark_label
