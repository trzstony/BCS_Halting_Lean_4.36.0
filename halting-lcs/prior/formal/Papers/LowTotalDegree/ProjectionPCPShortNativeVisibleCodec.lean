module

public import Papers.LowTotalDegree.ProjectionPCPShortNativeRowCodec
import Mathlib.Tactic

/-! The exact independent question encodings for the short projection
game. The row descriptor contains neither a sampled slot nor private coins. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPShortNativeVisibleCodec

open BCSHalting.RecoveryPuncturedDesign Papers.LowTotalDegree.Tuple
open ProjectionPCPShortVerifier ProjectionPCPShortNativeRowCodec ProjectionPCPShortNativeRead
open ProjectionPCPFieldBitNativeFieldLabel

variable {Name : Type} {I : Name → Type}

def branch : AliceQuestion I → Fin 3
  | .uniform _ _ => 0
  | .repair _ _ => 1
  | .tested _ => 2

def rowWire (coordKey : Coordinate I → CoordinateWire) (q : AliceQuestion I) : RowWire :=
  (branch q, kindWire q, List.ofFn (fun i => coordKey (q.position i)))

theorem triplePositions_injective {i j : Name}
    {p : OrderedPair (I i) (ZMod 2)} {u : OrderedPair (I j) (ZMod 2)}
    (h : ∀ a : Fin 3, (⟨i, entry p a⟩ : Coordinate I) = ⟨j, entry u a⟩) :
    (⟨i, p⟩ : Σ v, OrderedPair (I v) (ZMod 2)) = ⟨j, u⟩ := by
  have hij : i = j := congrArg Sigma.fst (h 0)
  subst j
  have h0 : p.val.1 = u.val.1 := by
    have e := (Sigma.mk.inj_iff.mp (h 0)).2
    exact eq_of_heq e
  have h1 : p.val.2 = u.val.2 := by
    have e := (Sigma.mk.inj_iff.mp (h 1)).2
    exact eq_of_heq e
  have hp : p = u := Subtype.ext (Prod.ext h0 h1)
  subst u
  rfl

theorem testedKind_injective {c d : Constraint I}
    (h : kindWire (.tested c) = kindWire (.tested d)) : c.kind = d.kind := by
  obtain ⟨ck, _⟩ := c
  obtain ⟨dk, _⟩ := d
  have hbit (a b : ZMod 2) : nativeFieldBit a = nativeFieldBit b ↔ a = b :=
    binaryBit.injective.eq_iff
  cases ck <;> cases dk <;> simp_all [kindWire]

theorem rowWire_injOn (good : Coordinate I → Prop) (coordKey : Coordinate I → CoordinateWire)
    (hc : Set.InjOn coordKey {c | good c}) :
    Set.InjOn (rowWire coordKey) {q : AliceQuestion I | ∀ i, good (q.position i)} := by
  intro q hq r hr h
  have hb := congrArg Prod.fst h
  have hk := congrArg (fun p => p.2.1) h
  have hp := congrArg (fun p => p.2.2) h
  change branch q = branch r at hb
  change kindWire q = kindWire r at hk
  change List.ofFn (fun i => coordKey (q.position i)) =
    List.ofFn (fun i => coordKey (r.position i)) at hp
  cases q <;> cases r <;> simp [branch] at hb
  case uniform.uniform i p j u =>
    have hs := triplePositions_injective (fun a =>
      hc (hq a) (hr a) (congrFun (List.ofFn_inj.mp hp) a))
    exact congrArg (fun t : Σ v, OrderedPair (I v) (ZMod 2) => AliceQuestion.uniform t.1 t.2) hs
  case repair.repair i p j u =>
    have hs := triplePositions_injective (fun a =>
      hc (hq a) (hr a) (congrFun (List.ofFn_inj.mp hp) a))
    exact congrArg (fun t : Σ v, OrderedPair (I v) (ZMod 2) => AliceQuestion.repair t.1 t.2) hs
  case tested.tested c d =>
    have he := testedKind_injective hk
    obtain ⟨ck, cp⟩ := c
    obtain ⟨dk, dp⟩ := d
    change ck = dk at he
    subst dk
    have he' : cp = dp := Function.Embedding.ext fun i =>
      hc (hq i) (hr i) (congrFun (List.ofFn_inj.mp hp) i)
    subst dp
    rfl

theorem rowWire_injective (coordKey : Coordinate I ↪ CoordinateWire) :
    Function.Injective (rowWire coordKey) :=
  fun q r h => rowWire_injOn (fun _ => True) coordKey
    (fun _ _ _ _ he => coordKey.injective he) (x₁ := q) (x₂ := r)
    (fun _ => trivial) (fun _ => trivial) h

def validAliceEncoding (good : Coordinate I → Prop) (coordKey : Coordinate I → CoordinateWire)
    (hc : Set.InjOn coordKey {c | good c}) :
    {q : AliceQuestion I // ∀ i, good (q.position i)} ↪ List Bool :=
  ⟨fun q => rowWireEncoding (rowWire coordKey q.val),
    fun q r h => Subtype.ext (rowWire_injOn good coordKey hc q.property r.property
      (rowWireEncoding.injective h))⟩

def validBobEncoding (good : Coordinate I → Prop) (coordKey : Coordinate I → CoordinateWire)
    (hc : Set.InjOn coordKey {c | good c}) : {b : Coordinate I // good b} ↪ List Bool :=
  ⟨fun b => coordEncoding (coordKey b.val),
    fun b c h => Subtype.ext (hc b.property c.property (coordEncoding.injective h))⟩

def aliceEncoding (coordKey : Coordinate I ↪ CoordinateWire) : AliceQuestion I ↪ List Bool :=
  ⟨fun q => rowWireEncoding (rowWire coordKey q),
    fun _ _ h => rowWire_injective coordKey (rowWireEncoding.injective h)⟩

def bobEncoding (coordKey : Coordinate I ↪ CoordinateWire) : Coordinate I ↪ List Bool :=
  ⟨fun b => coordEncoding (coordKey b), fun _ _ h => coordKey.injective (coordEncoding.injective h)⟩

end Papers.LowTotalDegree.ProjectionPCPShortNativeVisibleCodec
