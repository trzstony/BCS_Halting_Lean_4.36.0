import Section8FiniteTransferTiling

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace HaltingLCS.NativeQuadraticAnalytic
open Papers.LowTotalDegree.BCSHalting Filter FiniteCodeClasses FiniteClassModule FiniteModuleExtraction
open HaltingLCSFiniteActionTransfer HaltingLCSMarkedGateTransfer HaltingLCS.DesignatedCorner
open HaltingLCS.SpectralRoots.Section8FiniteTransferTiling

/-- Finite unital marked algebra model, for the actual indexed list
rather than an independently selected presentation. -/
def FiniteMarkedModel {G : Type} (rels : List (RelatorExpr G)) (mark : RelatorExpr G) : Prop :=
  ∃ (Q : Type) (_ : Ring Q) (_ : Algebra (ZMod 2) Q) (_ : Finite Q)
    (φ : Free G →ₐ[ZMod 2] Q),
    φ mark.polynomial ≠ 0 ∧ ∀ p ∈ rels, φ p.polynomial = 0

/-- Once a finite-coordinate additive code obeys exactly the products
that stay in its coefficient space, it gives a finite algebra model
of the very relators and marker that were transferred. No degree-eight
or old tiling-generators condition remains. -/
theorem coordinate_model {G X : Type} [Finite X]
    (rels : List (RelatorExpr G)) (mark : RelatorExpr G) (W : Submodule (ZMod 2) (Free G))
    (hOne : (1 : Free G) ∈ W)
    (hRel : ∀ p ∈ rels, GateSupported W p)
    (hMark : GateSupported W mark)
    (add : X → X → X) (zero : X) (hLaws : BinaryAddLaws add zero)
    (op : W → X → X)
    (hZero : ∀ x, op 0 x = zero) (hId : ∀ x, op ⟨1,hOne⟩ x = x)
    (hLin0 : ∀ a, op a zero = zero)
    (hLinAdd : ∀ a x y, op a (add x y) = add (op a x) (op a y))
    (hAdd : ∀ a b x, op (a+b) x = add (op a x) (op b x))
    (hMul : ∀ g : ProductGate W, ∀ x, op (output W g) x = op (left W g) (op (right W g) x))
    (hKill : ∀ p ∈ rels, ∀ x, op (label W p.polynomial) x = zero)
    (hDetect : ∃ x, op (label W mark.polynomial) x ≠ zero) :
    FiniteMarkedModel rels mark := by
  let _ : AddCommGroup X := hLaws.addCommGroup
  let _ : Module (ZMod 2) X := hLaws.binaryModule
  let E (a : W) : Module.End (ZMod 2) X :=
    ({ toFun := op a, map_zero' := hLin0 a, map_add' := hLinAdd a } : X →+ X).toZModLinearMap 2
  let f : W →+ Module.End (ZMod 2) X :=
    { toFun := E
      map_zero' := LinearMap.ext hZero
      map_add' := fun a b => LinearMap.ext (hAdd a b) }
  have hCons := gate_consistent_of_label_laws hOne f (LinearMap.ext hId)
    (fun g => LinearMap.ext (hMul g))
  obtain ⟨φ,hF,hW,hR⟩ := finite_model_from_gates
    (fun a => f (label W a)) rels mark
    (fun p hp => hCons p (by
      rcases List.mem_cons.mp hp with he | he
      · subst p
        exact hMark
      · exact hRel p he))
    (fun p hp => LinearMap.ext (hKill p hp))
    (by
      obtain ⟨x,hx⟩ := hDetect
      intro he
      apply hx
      exact DFunLike.congr_fun he x)
  exact ⟨Module.End (ZMod 2) X, inferInstance, inferInstance, hF, φ, hW, hR⟩

section Families
variable {ι G : Type} {l : Filter ι} [l.NeBot] {S : ι → Type} {C : Type}
variable [AddCommGroup C] [Module (ZMod 2) C]
variable [∀ n, Finite (S n)] [∀ n, Nonempty (S n)]
variable (D : Data l S C) (K : AddTransfer D)
variable (A : ι → Type)
variable (rels : ∀ n, List (RelatorExpr (A n))) (marks : ∀ n, RelatorExpr (A n))
variable (W : ∀ n, Submodule (ZMod 2) (Free (A n)))
variable (hOne : ∀ n, (1 : Free (A n)) ∈ W n)
variable [∀ n, One (W n)]
variable (U : OpTransfer D (fun n => W n))

def relLabel' (p : ∀ n, Option {p // p ∈ rels n}) (n : ι) : W n :=
  (p n).elim 0 (fun a => label (W n) a.val.polynomial)
def markedLabel' (n : ι) : W n := label (W n) (marks n).polynomial

include K in
theorem eventually_finite_model
    (hOnes : ∀ n, (1 : W n) = ⟨1,hOne n⟩)
    (hRel : ∀ n p, p ∈ rels n → GateSupported (W n) p)
    (hMark : ∀ n, GateSupported (W n) (marks n))
    (hMul : ∀ g : ∀ n, Option (ProductGate (W n)),
        U.limit (fun n => (g n).elim 0 (output (W n))) =
          U.limit (fun n => (g n).elim 0 (left (W n))) *
          U.limit (fun n => (g n).elim 0 (right (W n))))
    (hKill : ∀ p : ∀ n, Option {p // p ∈ rels n},
      U.limit (relLabel' A rels W p) = 0)
    (hDetect : U.limit (markedLabel' A marks W) ≠ 0) :
    ∀ᶠ n in l, FiniteMarkedModel (rels n) (marks n) := by
  have h01 := HaltingLCSFiniteActionTransfer.eventual_zero_one U K
  have hM := HaltingLCSFiniteActionTransfer.eventually_mul_gates U K (fun n => ProductGate (W n))
    (fun n => left (W n)) (fun n => right (W n)) (fun n => output (W n)) hMul
  let _ (n : ι) : Nonempty (D.Class n) := ⟨K.zero n⟩
  have hKopt : ∀ᶠ n in l, ∀ p : Option {p // p ∈ rels n} × D.Class n,
      U.coord n (p.1.elim 0 (fun v => label (W n) v.val.polynomial)) p.2 = K.zero n := by
    apply eventually_all_of_sections
    intro p
    apply (eventually_eq_iff_read_eq D _ _).2
    change (read D (fun n => U.coord n (relLabel' A rels W (fun n => (p n).1) n) (p n).2)) = _
    rw [U.read_coord, hKill, LinearMap.zero_apply, K.read_zero]
  have hK : ∀ᶠ n in l, ∀ p ∈ rels n, ∀ x,
      U.coord n (label (W n) p.polynomial) x = K.zero n :=
    hKopt.mono fun n hn p hp x => hn (some ⟨p,hp⟩, x)
  have hW : ∀ᶠ n in l, ∃ x, U.coord n (markedLabel' A marks W n) x ≠ K.zero n := by
    obtain ⟨c,hc⟩ : ∃ c, U.limit (markedLabel' A marks W) c ≠ 0 := by
      by_contra! h
      exact hDetect (LinearMap.ext h)
    obtain ⟨x,hx⟩ := read_surjective D c
    have hn : read D (fun n => U.coord n (markedLabel' A marks W n) (x n)) ≠ read D K.zero := by
      rwa [U.read_coord,hx,K.read_zero]
    exact (eventually_ne_of_read_ne D _ _ hn).mono fun n hn => ⟨x n, hn⟩
  filter_upwards [K.eventually_binary_laws, h01, HaltingLCSFiniteActionTransfer.eventual_preserves_zero U K,
    HaltingLCSFiniteActionTransfer.eventual_add_outputs U K, HaltingLCSFiniteActionTransfer.eventual_add_coefficients U K,hM,hK,hW] with n hL h01 h0 ha hb hm hk hw
  exact coordinate_model (rels n) (marks n) (W n) (hOne n) (hRel n) (hMark n)
    (K.add n) (K.zero n) hL (U.coord n) (fun x => (h01 x).1) (fun x => (hOnes n) ▸ (h01 x).2)
    h0 ha hb hm hk hw
end Families
end HaltingLCS.NativeQuadraticAnalytic
#print axioms HaltingLCS.NativeQuadraticAnalytic.coordinate_model
#print axioms HaltingLCS.NativeQuadraticAnalytic.eventually_finite_model
