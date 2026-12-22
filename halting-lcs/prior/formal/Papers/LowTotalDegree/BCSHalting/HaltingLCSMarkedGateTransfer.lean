module

public import Papers.LowTotalDegree.BCSHalting.TilingRelators
public import Papers.LowTotalDegree.BCSHalting.FiniteClassModule
import Mathlib.Tactic

/-! The varying literal marked-tile circuits, without the old assumption
of a fixed list of four aggregate relations. At a single sufficiently
good index we extend the given gate values by the universal property. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSMarkedGateTransfer

open Filter FiniteCodeClasses FiniteClassModule

variable {G : Type} {A : Type} [Ring A]

def GateConsistent (ρ : FreeAlgebra (ZMod 2) G → A) : RelatorExpr G → Prop
  | .one => ρ 1 = 1
  | .var _ => True
  | .add a b => GateConsistent ρ a ∧ GateConsistent ρ b ∧
      ρ (a.polynomial + b.polynomial) = ρ a.polynomial + ρ b.polynomial
  | .sub a b => GateConsistent ρ a ∧ GateConsistent ρ b ∧
      ρ (a.polynomial - b.polynomial) = ρ a.polynomial - ρ b.polynomial
  | .mul a b => GateConsistent ρ a ∧ GateConsistent ρ b ∧
      ρ (a.polynomial * b.polynomial) = ρ a.polynomial * ρ b.polynomial

theorem gate_eval (ρ : FreeAlgebra (ZMod 2) G → A) (p : RelatorExpr G)
    (hp : GateConsistent ρ p) :
    ρ p.polynomial = p.eval (fun x => ρ (FreeAlgebra.ι (ZMod 2) x)) := by
  induction p with
  | one => exact hp
  | var => rfl
  | add a b ha hb =>
    exact hp.2.2.trans (congrArg₂ (· + ·) (ha hp.1) (hb hp.2.1))
  | sub a b ha hb =>
    exact hp.2.2.trans (congrArg₂ (· - ·) (ha hp.1) (hb hp.2.1))
  | mul a b ha hb =>
    exact hp.2.2.trans (congrArg₂ (· * ·) (ha hp.1) (hb hp.2.1))

/-- Use only the actual gates of every input identity and the marked
polynomial. The number of such gates is unrestricted. -/
theorem finite_model_from_gates {V : Type} [Finite V] [AddCommGroup V] [Module (ZMod 2) V]
    (f : FreeAlgebra (ZMod 2) G → Module.End (ZMod 2) V)
    (R : List (RelatorExpr G)) (w : RelatorExpr G)
    (hc : ∀ p ∈ w :: R, GateConsistent f p)
    (hR : ∀ p ∈ R, f p.polynomial = 0) (hW : f w.polynomial ≠ 0) :
    ∃ (φ : FreeAlgebra (ZMod 2) G →ₐ[ZMod 2] Module.End (ZMod 2) V)
      (_ : Finite (Module.End (ZMod 2) V)),
      φ w.polynomial ≠ 0 ∧ ∀ p ∈ R, φ p.polynomial = 0 := by
  let gen (x : G) := f (FreeAlgebra.ι (ZMod 2) x)
  let φ := FreeAlgebra.lift (ZMod 2) gen
  have he (p : RelatorExpr G) (hp : p ∈ w :: R) : φ p.polynomial = f p.polynomial :=
    (RelatorExpr.lift_polynomial gen p).trans (gate_eval f p (hc p hp)).symm
  have hf : Finite (Module.End (ZMod 2) V) :=
    Finite.of_injective (fun t : Module.End (ZMod 2) V => (t : V → V)) DFunLike.coe_injective
  refine ⟨φ, hf, ?_, fun p hp => (he p (List.mem_cons_of_mem w hp)).trans (hR p hp)⟩
  rw [he w List.mem_cons_self]
  exact hW

/-- Transfer relation killing on every listed varying relator from the
limiting class readout, using an option to handle even empty lists. -/
theorem eventually_kills {ι : Type} {l : Filter ι} [l.NeBot] {S : ι → Type} {C : Type*}
    [AddCommGroup C] [∀ i, Finite (S i)] [∀ i, Nonempty (S i)]
    (D : Data l S C) (K : AddTransfer D) (G : ι → Type)
    (R : ∀ i, List (RelatorExpr (G i)))
    (op : ∀ i, FreeAlgebra (ZMod 2) (G i) → D.Class i → D.Class i)
    (hKill : ∀ p : ∀ i, Option {p // p ∈ R i}, ∀ a : ∀ i, D.Class i,
      read D (fun i => match p i with
        | none => K.zero i
        | some v => op i v.val.polynomial (a i)) = 0) :
    ∀ᶠ i in l, ∀ p ∈ R i, ∀ a, op i p.polynomial a = K.zero i := by
  let _ (i : ι) : Nonempty (D.Class i) := ⟨K.zero i⟩
  have h : ∀ᶠ i in l, ∀ p : Option {p // p ∈ R i}, ∀ a : D.Class i,
      (match p with
        | none => K.zero i
        | some v => op i v.val.polynomial a) = K.zero i := by
    have hh : ∀ᶠ i in l, ∀ pa : Option {p // p ∈ R i} × D.Class i,
        (match pa.1 with
          | none => K.zero i
          | some v => op i v.val.polynomial pa.2) = K.zero i := by
      apply eventually_all_of_sections
      intro pa
      apply (eventually_eq_iff_read_eq D _ _).2
      rw [hKill (fun i => (pa i).1) (fun i => (pa i).2), K.read_zero]
    exact hh.mono fun i hi p a => hi (p,a)
  exact h.mono fun i hi p hp a => hi (some ⟨p,hp⟩) a

end Papers.LowTotalDegree.BCSHalting.HaltingLCSMarkedGateTransfer
