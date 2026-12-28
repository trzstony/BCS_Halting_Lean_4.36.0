import NativeQuadraticAnalyticFive
import NativeQuadraticAnalyticFiniteTransfer
import NativeQuadraticSyntax
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace HaltingLCS.NativeQuadraticAnalytic
open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.DetectingSupport
open HaltingLCS.SpectralRoots.Section8FiniteTransferTiling

variable (G : Type)
abbrev toWord := FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ZMod 2) (X := G)
def gateSpace : Submodule (ZMod 2) (Free G) := (V1 G).comap (toWord G).toLinearMap
def gateSpaceEquiv : gateSpace G ≃ₗ[ZMod 2] V1 G where
  toFun x := ⟨toWord G x.val,x.property⟩
  invFun x := ⟨(toWord G).symm x.val, by
    change toWord G ((toWord G).symm x.val) ∈ V1 G
    rw [AlgEquiv.apply_symm_apply]
    exact x.property⟩
  left_inv x := Subtype.ext ((toWord G).symm_apply_apply x.val)
  right_inv x := Subtype.ext ((toWord G).apply_symm_apply x.val)
  map_add' x y := Subtype.ext (map_add (toWord G) x.val y.val)
  map_smul' c x := Subtype.ext ((toWord G).toLinearMap.map_smul c x.val)

theorem gateSpace_one : (1 : Free G) ∈ gateSpace G := by
  change toWord G 1 ∈ V1 G
  rw [map_one]
  exact (coefficientWord 2 ([] : List G) (by simp)).property

theorem gateSpace_mem_of_degree (p : RelatorExpr G) (h : degree p ≤ 2) :
    p.polynomial ∈ gateSpace G := by
  change toWord G p.polynomial ∈ V1 G
  rw [polynomial_wordEval]
  exact coefficients_mono h (wordEval_mem p)

theorem gateSpace_support_of_degree (p : RelatorExpr G) : degree p ≤ 2 → GateSupported (gateSpace G) p := by
  induction p with
  | one => intro _; trivial
  | var a => intro h; exact gateSpace_mem_of_degree G (.var a) h
  | add a b ha hb =>
    intro h
    exact ⟨ha ((Nat.le_max_left _ _).trans h), hb ((Nat.le_max_right _ _).trans h)⟩
  | sub a b ha hb =>
    intro h
    exact ⟨ha ((Nat.le_max_left _ _).trans h), hb ((Nat.le_max_right _ _).trans h)⟩
  | mul a b ha hb =>
    intro h
    exact ⟨ha ((Nat.le_add_right _ _).trans h), hb ((Nat.le_add_left _ _).trans h),
      gateSpace_mem_of_degree G (.mul a b) h⟩

variable (T : Wang.TileSet)
abbrev A := HaltingLCS.NativeQuadratic.Letter (Fin T.length)
def relatorVector (p : {p // p ∈ NativeQuadratic.relators T}) : V1 (A T) :=
  ⟨wordEval p.val, coefficients_mono (NativeQuadratic.relators_degree T p.val p.property) (wordEval_mem p.val)⟩

def actualRel : Rel (A T) :=
  Submodule.span (ZMod 2) (Set.range (relatorVector T))
def actualMark (m : Finset (Fin T.length)) : V1 (A T) :=
  ⟨wordEval (NativeQuadratic.markerExpr m.toList),
    coefficients_mono ((NativeQuadratic.marker_degree m.toList).trans (by decide)) (wordEval_mem _)⟩

theorem gateSpace_support_rel (p : RelatorExpr (A T)) (hp : p ∈ NativeQuadratic.relators T) :
    GateSupported (gateSpace (A T)) p :=
  gateSpace_support_of_degree _ p (NativeQuadratic.relators_degree T p hp)

theorem gateSpace_support_marker (m : Finset (Fin T.length)) :
    GateSupported (gateSpace (A T)) (NativeQuadratic.markerExpr m.toList) :=
  gateSpace_support_of_degree _ _ ((NativeQuadratic.marker_degree m.toList).trans (by decide))

theorem gateSpace_rel_label (p : {p // p ∈ NativeQuadratic.relators T}) :
    gateSpaceEquiv (A T) (label (gateSpace (A T)) p.val.polynomial) = relatorVector T p := by
  rw [label_mem _ ((gateSpace_support_rel T p.val p.property).mem (gateSpace_one _))]
  apply Subtype.ext
  exact polynomial_wordEval p.val

theorem gateSpace_mark_label (m : Finset (Fin T.length)) :
    gateSpaceEquiv (A T) (label (gateSpace (A T)) (NativeQuadratic.markerExpr m.toList).polynomial) =
      actualMark T m := by
  rw [label_mem _ ((gateSpace_support_marker T m).mem (gateSpace_one _))]
  apply Subtype.ext
  exact polynomial_wordEval _

open HaltingGroupWitness HaltingLCSExtendSplits HaltingLCS.LiteralTests HaltingLCSRootWords in
/-- On an actual finite marked quadratic model, the exact five-family
law using the specified bases (the emitter's bases may be chosen here)
has a finite witness and a separated marker. -/
theorem actual_five_family_positive (m : Finset (Fin T.length))
    (B : Bases (A T) (actualRel T)) (r : ℕ) (hr : 4 < r) (q : Root r hr)
    (h : FiniteMarkedModel (NativeQuadratic.relators T) (NativeQuadratic.markerExpr m.toList)) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (f : RawName (A := A T) r hr → G),
      (∀ s : Trial B r hr, value f (word B r hr s) = 1) ∧
      value f (relWord q.val.1 q.val.2 q.property (actualMark T m).val) ≠ 1 := by
  obtain ⟨Q,hQ,hA,hF,φ,hmark,hrel⟩ := h
  let ψ : BinaryAlgebra (A T) →ₐ[ZMod 2] Q := φ.comp (toWord (A T)).symm.toAlgHom
  have hψ (p : RelatorExpr (A T)) : ψ (wordEval p) = φ p.polynomial := by
    change φ ((toWord (A T)).symm (wordEval p)) = _
    rw [← polynomial_wordEval, AlgEquiv.symm_apply_apply]
  have hKill (a : actualRel T) : ψ a.val.val = 0 := by
    have hspan : actualRel T ≤ LinearMap.ker (ψ.toLinearMap.comp (V1 (A T)).subtype) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨p,rfl⟩
      change ψ (wordEval p.val) = 0
      rw [hψ]
      exact hrel p.val p.property
    exact hspan a.property
  apply five_family_positive B r hr ψ.toRingHom hKill q (actualMark T m)
  change ψ (wordEval (NativeQuadratic.markerExpr m.toList)) ≠ 0
  rwa [hψ]

end HaltingLCS.NativeQuadraticAnalytic
#print axioms HaltingLCS.NativeQuadraticAnalytic.gateSpace_support_of_degree
#print axioms HaltingLCS.NativeQuadraticAnalytic.gateSpace_rel_label
#print axioms HaltingLCS.NativeQuadraticAnalytic.gateSpace_mark_label

#print axioms HaltingLCS.NativeQuadraticAnalytic.actual_five_family_positive
