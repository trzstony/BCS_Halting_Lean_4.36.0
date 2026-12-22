import Papers.LowTotalDegree.BCSHalting.HaltingLCSFiniteActionTransfer
import Papers.LowTotalDegree.BCSHalting.FiniteModuleExtraction
import Papers.LowTotalDegree.BCSHalting.HaltingLCSMarkedGateTransfer
import DesignatedCorner

/-! Simultaneous transfer of the actual varying marked tiling circuits.
No bound on their size, and no a priori finite module or finite algebra,
is part of the input. -/

noncomputable section
namespace HaltingLCS.SpectralRoots.Section8FiniteTransferTiling

open Papers.LowTotalDegree.BCSHalting
open Filter FiniteCodeClasses FiniteClassModule FiniteModuleExtraction
open HaltingLCSFiniteActionTransfer HaltingLCSMarkedGateTransfer HaltingLCS.DesignatedCorner

abbrev Free (G : Type) := FreeAlgebra (ZMod 2) G

def GateSupported {G : Type} (W : Submodule (ZMod 2) (Free G)) : RelatorExpr G → Prop
  | .one => True
  | .var g => FreeAlgebra.ι (ZMod 2) g ∈ W
  | .add a b => GateSupported W a ∧ GateSupported W b
  | .sub a b => GateSupported W a ∧ GateSupported W b
  | .mul a b => GateSupported W a ∧ GateSupported W b ∧ a.polynomial * b.polynomial ∈ W

theorem GateSupported.mem {G : Type} {W : Submodule (ZMod 2) (Free G)}
    (hOne : 1 ∈ W) {p : RelatorExpr G} (hp : GateSupported W p) : p.polynomial ∈ W := by
  induction p with
  | one => exact hOne
  | var => exact hp
  | add a b ha hb => exact W.add_mem (ha hp.1) (hb hp.2)
  | sub a b ha hb => exact W.sub_mem (ha hp.1) (hb hp.2)
  | mul => exact hp.2.2

variable {G : Type} {W : Submodule (ZMod 2) (Free G)}

open Classical in
def label (W : Submodule (ZMod 2) (Free G)) (p : Free G) : W :=
  if h : p ∈ W then ⟨p,h⟩ else 0

theorem label_mem (p : Free G) (hp : p ∈ W) : label W p = ⟨p,hp⟩ := by
  rw [label,dite_eq_left hp]

abbrev labelOne (W : Submodule (ZMod 2) (Free G)) (hOne : 1 ∈ W) : One W := ⟨⟨1,hOne⟩⟩

abbrev ProductGate (W : Submodule (ZMod 2) (Free G)) :=
  {p : W × W // p.1.val * p.2.val ∈ W}

def left (W : Submodule (ZMod 2) (Free G)) (g : ProductGate W) : W := g.val.1
def right (W : Submodule (ZMod 2) (Free G)) (g : ProductGate W) : W := g.val.2
def output (W : Submodule (ZMod 2) (Free G)) (g : ProductGate W) : W :=
  ⟨g.val.1.val * g.val.2.val, g.property⟩

theorem gate_consistent_of_label_laws {Q : Type} [Ring Q]
    (hOne : (1 : Free G) ∈ W) (f : W →+ Q) (hf1 : f ⟨1,hOne⟩ = 1)
    (hfM : ∀ g : ProductGate W, f (output W g) = f (left W g) * f (right W g)) :
    ∀ p, GateSupported W p → GateConsistent (fun a => f (label W a)) p := by
  intro p hp
  induction p with
  | one =>
    change f (label W 1) = 1
    rwa [label_mem 1 hOne]
  | var => trivial
  | add a b ha hb =>
    refine ⟨ha hp.1, hb hp.2,?_⟩
    have ha' := hp.1.mem hOne
    have hb' := hp.2.mem hOne
    change f (label W (a.polynomial + b.polynomial)) =
      f (label W a.polynomial) + f (label W b.polynomial)
    rw [label_mem _ (W.add_mem ha' hb'), label_mem _ ha', label_mem _ hb']
    exact f.map_add ⟨_,ha'⟩ ⟨_,hb'⟩
  | sub a b ha hb =>
    refine ⟨ha hp.1, hb hp.2,?_⟩
    have ha' := hp.1.mem hOne
    have hb' := hp.2.mem hOne
    change f (label W (a.polynomial - b.polynomial)) =
      f (label W a.polynomial) - f (label W b.polynomial)
    rw [label_mem _ (W.sub_mem ha' hb'), label_mem _ ha', label_mem _ hb']
    exact f.map_sub ⟨_,ha'⟩ ⟨_,hb'⟩
  | mul a b ha hb =>
    refine ⟨ha hp.1, hb hp.2.1,?_⟩
    have ha' := hp.1.mem hOne
    have hb' := hp.2.1.mem hOne
    change f (label W (a.polynomial * b.polynomial)) =
      f (label W a.polynomial) * f (label W b.polynomial)
    rw [label_mem _ hp.2.2, label_mem _ ha', label_mem _ hb']
    exact hfM ⟨(⟨_,ha'⟩,⟨_,hb'⟩),hp.2.2⟩

set_option maxHeartbeats 1700000 in
theorem coordinate_periodic {X : Type} [Finite X]
    (T : Wang.TileSet) (mark : Finset (Fin T.length)) (W : Submodule (ZMod 2) (Free (TilingGenerator T.length)))
    (hOne : (1 : Free (TilingGenerator T.length)) ∈ W)
    (hRel : ∀ p ∈ tilingRelators T, GateSupported W p)
    (hMark : GateSupported W (markExpression mark))
    (add : X → X → X) (zero : X) (hLaws : BinaryAddLaws add zero)
    (op : W → X → X)
    (hZero : ∀ x, op 0 x = zero) (hId : ∀ x, op ⟨1,hOne⟩ x = x)
    (hLin0 : ∀ a, op a zero = zero)
    (hLinAdd : ∀ a x y, op a (add x y) = add (op a x) (op a y))
    (hAdd : ∀ a b x, op (a+b) x = add (op a x) (op b x))
    (hMul : ∀ g : ProductGate W, ∀ x, op (output W g) x = op (left W g) (op (right W g) x))
    (hKill : ∀ p ∈ tilingRelators T, ∀ x, op (label W p.polynomial) x = zero)
    (hDetect : ∃ x, op (label W (markExpression mark).polynomial) x ≠ zero) :
    HasDesignatedPeriodicTiling T mark := by
  let _ : AddCommGroup X := hLaws.addCommGroup
  let _ : Module (ZMod 2) X := hLaws.binaryModule
  let E (a : W) : Module.End (ZMod 2) X :=
    ({ toFun := op a, map_zero' := hLin0 a, map_add' := hLinAdd a } : X →+ X).toZModLinearMap 2
  let f : W →+ Module.End (ZMod 2) X :=
    { toFun := E
      map_zero' := LinearMap.ext hZero
      map_add' := fun a b => LinearMap.ext (hAdd a b) }
  let w := markExpression mark
  have hCons := gate_consistent_of_label_laws hOne f (LinearMap.ext hId)
    (fun g => LinearMap.ext (hMul g))
  obtain ⟨φ,hF,hW,hR⟩ := finite_model_from_gates
    (fun a => f (label W a)) (tilingRelators T) w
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
  exact (designated_periodic_iff_finite_relator_model T mark).2
    ⟨Module.End (ZMod 2) X, inferInstance, inferInstance, hF, φ, hW, hR⟩

section Families

variable {ι : Type} {l : Filter ι} [l.NeBot] {S : ι → Type} {C : Type}
variable [AddCommGroup C] [Module (ZMod 2) C]
variable [∀ n, Finite (S n)] [∀ n, Nonempty (S n)]
variable (D : Data l S C) (K : AddTransfer D)
variable (T : ι → Wang.TileSet)
variable (W : ∀ n, Submodule (ZMod 2) (Free (TilingGenerator (T n).length)))
variable (hOne : ∀ n, (1 : Free (TilingGenerator (T n).length)) ∈ W n)

variable [∀ n, One (W n)]
variable (U : OpTransfer D (fun n => W n))

def relLabel (p : ∀ n, Option {p // p ∈ tilingRelators (T n)}) (n : ι) : W n :=
  (p n).elim 0 (fun a => label (W n) a.val.polynomial)

def markedLabel (mark : ∀ n, Finset (Fin (T n).length)) (n : ι) : W n :=
  label (W n) (markExpression (mark n)).polynomial

include K in
set_option maxHeartbeats 2000000 in
theorem eventually_periodic
    (mark : ∀ n, Finset (Fin (T n).length))
    (hOnes : ∀ n, (1 : W n) = ⟨1,hOne n⟩)
    (hRel : ∀ n p, p ∈ tilingRelators (T n) → GateSupported (W n) p)
    (hMark : ∀ n, GateSupported (W n) (markExpression (mark n)))
    (hMul : ∀ g : ∀ n, Option (ProductGate (W n)),
        U.limit (fun n => (g n).elim 0 (output (W n))) =
          U.limit (fun n => (g n).elim 0 (left (W n))) *
          U.limit (fun n => (g n).elim 0 (right (W n))))
    (hKill : ∀ p : ∀ n, Option {p // p ∈ tilingRelators (T n)},
      U.limit (relLabel T W p) = 0)
    (hDetect : U.limit (markedLabel T W mark) ≠ 0) :
    ∀ᶠ n in l, HasDesignatedPeriodicTiling (T n) (mark n) := by
  have h01 := HaltingLCSFiniteActionTransfer.eventual_zero_one U K
  have hM := HaltingLCSFiniteActionTransfer.eventually_mul_gates U K (fun n => ProductGate (W n))
    (fun n => left (W n)) (fun n => right (W n)) (fun n => output (W n)) hMul
  let _ (n : ι) : Nonempty (D.Class n) := ⟨K.zero n⟩
  have hKopt : ∀ᶠ n in l, ∀ p : Option {p // p ∈ tilingRelators (T n)} × D.Class n,
      U.coord n (p.1.elim 0 (fun v => label (W n) v.val.polynomial)) p.2 = K.zero n := by
    apply eventually_all_of_sections
    intro p
    apply (eventually_eq_iff_read_eq D _ _).2
    change (read D (fun n => U.coord n (relLabel T W (fun n => (p n).1) n) (p n).2)) = _
    rw [U.read_coord, hKill, LinearMap.zero_apply, K.read_zero]
  have hK : ∀ᶠ n in l, ∀ p ∈ tilingRelators (T n), ∀ x,
      U.coord n (label (W n) p.polynomial) x = K.zero n :=
    hKopt.mono fun n hn p hp x => hn (some ⟨p,hp⟩, x)
  have hW : ∀ᶠ n in l, ∃ x, U.coord n (markedLabel T W mark n) x ≠ K.zero n := by
    obtain ⟨c,hc⟩ : ∃ c, U.limit (markedLabel T W mark) c ≠ 0 := by
      by_contra! h
      exact hDetect (LinearMap.ext h)
    obtain ⟨x,hx⟩ := read_surjective D c
    have hn : read D (fun n => U.coord n (markedLabel T W mark n) (x n)) ≠ read D K.zero := by
      rwa [U.read_coord,hx,K.read_zero]
    exact (eventually_ne_of_read_ne D _ _ hn).mono fun n hn => ⟨x n, hn⟩
  filter_upwards [K.eventually_binary_laws, h01, HaltingLCSFiniteActionTransfer.eventual_preserves_zero U K,
    HaltingLCSFiniteActionTransfer.eventual_add_outputs U K, HaltingLCSFiniteActionTransfer.eventual_add_coefficients U K,hM,hK,hW] with n hL h01 h0 ha hb hm hk hw
  exact coordinate_periodic (T n) (mark n) (W n) (hOne n) (hRel n) (hMark n)
    (K.add n) (K.zero n) hL (U.coord n) (fun x => (h01 x).1) (fun x => (hOnes n) ▸ (h01 x).2)
    h0 ha hb hm hk hw

end Families
end HaltingLCS.SpectralRoots.Section8FiniteTransferTiling
