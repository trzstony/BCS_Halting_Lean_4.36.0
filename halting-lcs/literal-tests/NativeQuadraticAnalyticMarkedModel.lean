import NativeQuadraticAnalyticFiniteTransfer
import NativeQuadraticFiniteModel

set_option autoImplicit false
noncomputable section
namespace HaltingLCS.NativeQuadraticAnalytic
open Papers.LowTotalDegree.BCSHalting HaltingLCS.DesignatedCorner

/-- Connect the generic extraction endpoint to the very quadratic
marker and relation list proved equivalent to designated tiling. -/
theorem periodic_of_quadratic_model (T : Wang.TileSet) (mark : Finset (Fin T.length))
    (h : FiniteMarkedModel (NativeQuadratic.relators T) (NativeQuadratic.markerExpr mark.toList)) :
    HasDesignatedPeriodicTiling T mark :=
  (NativeQuadratic.finite_model T mark).2 h

theorem quadratic_model_of_periodic (T : Wang.TileSet) (mark : Finset (Fin T.length))
    (h : HasDesignatedPeriodicTiling T mark) :
    FiniteMarkedModel (NativeQuadratic.relators T) (NativeQuadratic.markerExpr mark.toList) :=
  (NativeQuadratic.finite_model T mark).1 h

end HaltingLCS.NativeQuadraticAnalytic
#print axioms HaltingLCS.NativeQuadraticAnalytic.periodic_of_quadratic_model
#print axioms HaltingLCS.NativeQuadraticAnalytic.quadratic_model_of_periodic
