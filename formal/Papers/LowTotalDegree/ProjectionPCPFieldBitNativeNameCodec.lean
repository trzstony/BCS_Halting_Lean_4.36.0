module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitNoisePacking
public import Papers.LowTotalDegree.ProjectionPCPFieldBitNamePacking
public import Papers.LowTotalDegree.ProjectionPCPNativeTicketTable
import Mathlib.Tactic

/-! Compact visible names shared by the native sampler and semantic
game. A curve name includes its recoverable noise only, not a hidden
check label or a second copy of the interpolation parameters. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitNativeNameCodec

open Turing.MultiTapeTM Polynomial BCSHalting LocalVerifierSampler CanonicalVerifierLines
open ProjectionPCPFieldSampler ProjectionPCPFieldBitDraw ProjectionPCPFieldBitLinePacking
open ProjectionPCPFieldBitNoisePacking ProjectionPCPNativeTicketTable

abbrev Word := List Bool
abbrev PointWire := List Word
abbrev LineWire := ℕ × ℕ
abbrev JobWire := LineWire ⊕ (ℕ × PointWire)
abbrev AWire := (JobWire × LineWire) ⊕ (JobWire × Word × PointWire)
abbrev BWire := (JobWire × PointWire) ⊕ PointWire
abbrev NameWire := AWire ⊕ BWire

def pointWireEncoding : PointWire ↪ List Bool := encList encBits
def lineWireEncoding : LineWire ↪ List Bool := encPair encNat encNat
def jobWireEncoding : JobWire ↪ List Bool :=
  encSum lineWireEncoding (encPair encNat pointWireEncoding)
def aWireEncoding : AWire ↪ List Bool :=
  encSum (encPair jobWireEncoding lineWireEncoding)
    (encPair jobWireEncoding (encPair encBits pointWireEncoding))
def bWireEncoding : BWire ↪ List Bool :=
  encSum (encPair jobWireEncoding pointWireEncoding) pointWireEncoding
def nameWireEncoding : NameWire ↪ List Bool := encSum aWireEncoding bWireEncoding

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {m ℓ q s : ℕ} (e : F ≃ Fin q) (word : F ↪ List Bool)

def pointWire {d : ℕ} (v : Fin d → F) : PointWire := List.ofFn (fun i => word (v i))

omit [Field F] [Fintype F] [DecidableEq F] in
theorem pointWire_injective {d : ℕ} :
    Function.Injective (pointWire (d := d) word) := by
  intro a b h
  funext i
  exact word.injective (congrFun (List.ofFn_injective h) i)

def lineWire {d : ℕ} (l : Line F d) : LineWire :=
  ((first e l).val, (second e l).val)

theorem lineWire_injective {d : ℕ} : Function.Injective (lineWire (d := d) e) := by
  intro a b h
  apply lineCode_injective e
  exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

def jobWire : Job F m ℓ → JobWire
  | .inl l => .inl (lineWire e l)
  | .inr (j, a) => .inr (j.val, pointWire word a)

theorem jobWire_injective : Function.Injective (jobWire (m := m) (ℓ := ℓ) e word) := by
  intro a b h
  rcases a with a | ⟨j, a⟩ <;> rcases b with b | ⟨j', b⟩
  · exact congrArg Sum.inl (lineWire_injective e (Sum.inl.inj h))
  · simp [jobWire] at h
  · simp [jobWire] at h
  · have he := Sum.inr.inj h
    exact congrArg Sum.inr (Prod.ext (Fin.ext (congrArg Prod.fst he))
      (pointWire_injective word (congrArg Prod.snd he)))

def nameWire : Name F m ℓ s → NameWire
  | .inl (.inl (j, l)) => .inl (.inl (jobWire e word j, lineWire e l))
  | .inl (.inr (j, t, r)) =>
    .inl (.inr (jobWire e word j, word t, pointWire word (fun i => (r i).coeff (innerCount j))))
  | .inr (.inl (j, a)) => .inr (.inl (jobWire e word j, pointWire word a))
  | .inr (.inr a) => .inr (.inr (pointWire word a))

variable (C : Config F m ℓ q)

def validName : Name F m ℓ s → Prop
  | .inl (.inr (j, t, r)) => IsSampled C (j, t, r)
  | _ => True

theorem left_valid (r : Draw F m ℓ s) : validName C (left C r) := by
  cases r <;> first | trivial | exact ⟨_, rfl⟩

theorem right_valid (r : Draw F m ℓ s) : validName C (right C r) := by
  cases r <;> trivial

theorem nameWire_injective_on :
    Set.InjOn (nameWire e word) {i : Name F m ℓ s | validName C i} := by
  intro a ha b hb h
  rcases a with (⟨ja, la⟩ | ⟨ja, ta, ra⟩) | (⟨ja, pa⟩ | pa) <;>
    rcases b with (⟨jb, lb⟩ | ⟨jb, tb, rb⟩) | (⟨jb, pb⟩ | pb) <;>
    simp only [nameWire, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr,
      Sum.inr_ne_inl, Prod.mk.injEq] at h ⊢
  · exact ⟨jobWire_injective e word h.1, lineWire_injective e h.2⟩
  · obtain ⟨hj, ht, hr⟩ := h
    have hj' := jobWire_injective e word hj
    have ht' := word.injective ht
    subst jb tb
    have hr' := pointWire_injective word hr
    have hk : IsSampled C (ja, ta, ra) := ha
    have hk' : IsSampled C (ja, ta, rb) := hb
    have he : noiseCode (ja, ta, ra) = noiseCode (ja, ta, rb) := by
      change (ja, ta, fun i => (ra i).coeff (innerCount ja)) =
        (ja, ta, fun i => (rb i).coeff (innerCount ja))
      rw [hr']
    exact ⟨rfl, rfl, congrArg (fun x => x.2.2) (noiseCode_injective_on C hk hk' he)⟩
  · exact ⟨jobWire_injective e word h.1, pointWire_injective word h.2⟩
  · exact pointWire_injective word h

def nameKey (i : Name F m ℓ s) : Key := nameWireEncoding (nameWire e word i)

theorem nameKey_injective_on :
    Set.InjOn (nameKey e word) {i : Name F m ℓ s | validName C i} :=
  fun _ ha _ hb h => nameWire_injective_on e word C ha hb (nameWireEncoding.injective h)

end Papers.LowTotalDegree.ProjectionPCPFieldBitNativeNameCodec
