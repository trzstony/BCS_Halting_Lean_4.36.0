module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeScalarFolds
public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeLagrangeFactor
public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeFieldLabel
import Mathlib.Tactic

/-! A uniform relation between native field packets and quotient values,
closed under the exact arithmetic used in the sampled curve evaluations. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitNativeScalarRelation

open Papers.LowTotalDegree.Tuple Polynomial
open ProjectionPCPFieldBitNativeScalarFolds ProjectionPCPFieldBitNativeLagrangeFactor
open ProjectionPCPFieldBitNativeCodec

local notation "Bit" => ZMod 2

variable {k : ℕ} (m : Vector Bit (k + 1))
local notation "FQ" => AdjoinRoot (Modulus m)

def Represents (w : List Bool) (x : FQ) : Prop :=
  ∃ v : Vector Bit k, w = residueBoolWord v ∧ residueDecode m v = x

theorem represents_decode (v : Vector Bit k) :
    Represents m (residueBoolWord v) (residueDecode m v) := ⟨v, rfl, rfl⟩

theorem represents_encode (hm : (Modulus m).Monic) (hd : (Modulus m).natDegree = k)
    (x : FQ) :
    Represents m
      (residueBoolWord (ProjectionPCPFieldBitNativeFieldLabel.residueEncode m hm hd x)) x :=
  ⟨_, rfl, ProjectionPCPFieldBitNativeFieldLabel.residueDecode_encode m hm hd x⟩

theorem field_add {a b : List Bool} {x y : FQ}
    (ha : Represents m a x) (hb : Represents m b y) :
    Represents m (nativeResidueAddition (a, b)) (x + y) := by
  obtain ⟨a, rfl, rfl⟩ := ha
  obtain ⟨b, rfl, rfl⟩ := hb
  exact ⟨_, nativeResidueAddition_exact a b, residueAdd_decode m a b⟩

theorem field_mul {a b : List Bool} {x y : FQ}
    (hLead : m.get (Fin.last k) = 1) (hm : (Modulus m).Monic)
    (hd : (Modulus m).degree = k)
    (ha : Represents m a x) (hb : Represents m b y) :
    Represents m (nativeBinaryFieldMul (residueBoolWord m, a, b)) (x * y) := by
  obtain ⟨a, rfl, rfl⟩ := ha
  obtain ⟨b, rfl, rfl⟩ := hb
  exact ⟨_, nativeBinaryFieldMul_exact m a b, residueMul_decode m a b hLead hm hd⟩

theorem field_one (hk : 0 < k) :
    Represents m (nativeBinaryOne k) 1 :=
  ⟨_, nativeBinaryOne_eq_residueBoolWord _, residueOne_decode m hk⟩

theorem field_sub {a b : List Bool} {x y : FQ}
    (ha : Represents m a x) (hb : Represents m b y) :
    Represents m (nativeResidueAddition (a, b)) (x - y) := by
  obtain ⟨a, rfl, rfl⟩ := ha
  obtain ⟨b, rfl, rfl⟩ := hb
  have hn : residueNeg b = b := by
    apply Vector.ext
    intro j hj
    simp [residueNeg, ZMod.neg_eq_self_mod_two]
    rfl
  refine ⟨_, nativeResidueAddition_exact a b, ?_⟩
  rw [residueAdd_decode, sub_eq_add_neg, ← residueNeg_decode, hn]

theorem factor_represents [Fact (Irreducible (Modulus m))] {h : ℕ}
    (hk : 0 < k) (he : 2 ^ k ≤ nativeLayoutFieldBudget h)
    (hLead : m.get (Fin.last k) = 1) (hm : (Modulus m).Monic)
    (hd : (Modulus m).degree = k)
    {w a b : List Bool} {u x y : FQ}
    (hw : Represents m w u) (ha : Represents m a x) (hb : Represents m b y) :
    Represents m (nativeFactor ((h, residueBoolWord m), w, a, b)) ((u - y) / (x - y)) := by
  obtain ⟨w, rfl, rfl⟩ := hw
  obtain ⟨a, rfl, rfl⟩ := ha
  obtain ⟨b, rfl, rfl⟩ := hb
  exact ⟨_, nativeFactor_exact he m w a b, residueFactor_decode m w a b hk hLead hm hd⟩

private theorem represents_list {raw : List (List Bool)} {ys : List FQ}
    (h : List.Forall₂ (Represents m) raw ys) :
    ∃ vs : List (Vector Bit k), raw = vs.map residueBoolWord ∧ ys = vs.map (residueDecode m) := by
  induction h with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons h₁ _ ih =>
    obtain ⟨v, rfl, rfl⟩ := h₁
    obtain ⟨vs, rfl, rfl⟩ := ih
    exact ⟨v :: vs, rfl, rfl⟩

theorem scalar_sum {raw : List (List Bool)} {ys : List FQ}
    (h : List.Forall₂ (Represents m) raw ys) :
    Represents m (nativeFieldFold ((false, k, residueBoolWord m), raw)) ys.sum := by
  obtain ⟨vs, rfl, rfl⟩ := represents_list m h
  exact ⟨_, nativeAddWords_exact m vs, addWords_decode m vs⟩

theorem scalar_product {raw : List (List Bool)} {ys : List FQ}
    (hk : 0 < k) (hLead : m.get (Fin.last k) = 1) (hm : (Modulus m).Monic)
    (hd : (Modulus m).degree = k) (h : List.Forall₂ (Represents m) raw ys) :
    Represents m (nativeFieldFold ((true, k, residueBoolWord m), raw)) ys.prod := by
  obtain ⟨vs, rfl, rfl⟩ := represents_list m h
  exact ⟨_, nativeMulWords_exact m vs, mulWords_decode m hk hLead hm hd vs⟩

end Papers.LowTotalDegree.ProjectionPCPFieldBitNativeScalarRelation
