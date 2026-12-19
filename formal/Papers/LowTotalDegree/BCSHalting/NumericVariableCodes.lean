module

public import Papers.LowTotalDegree.BCSHalting.NumericFieldLabels
public import Papers.LowTotalDegree.BCSHalting.SerializedRevisedVerifier
public import Papers.LowTotalDegree.BCSHalting.BaseLayoutNumericCodes

/-! Numeric names for the four actual wire-variable constructors. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.NumericVariableCodes

open Primrec Encodable NumericFieldLabels NumericRepeatedLayout
open ThreeVariableVerifierCore

def leftCode (x mask ctx trace : ℕ) : ℕ :=
  BaseLayoutNumericCodes.left (Nat.pair x (Nat.pair mask (Nat.pair ctx trace)))

def rightCode (y mask trace : ℕ) : ℕ :=
  BaseLayoutNumericCodes.right (BaseLayoutNumericCodes.left (Nat.pair y (Nat.pair mask trace)))

def leftSlopeCode (x line trace : ℕ) : ℕ :=
  BaseLayoutNumericCodes.right (BaseLayoutNumericCodes.right
    (BaseLayoutNumericCodes.left (Nat.pair x (Nat.pair line trace))))

def rightSlopeCode (y line trace : ℕ) : ℕ :=
  BaseLayoutNumericCodes.right (BaseLayoutNumericCodes.right
    (BaseLayoutNumericCodes.right (Nat.pair y (Nat.pair line trace))))

open BaseLayoutNumericCodes (left_rec right_rec)

theorem leftCode_rec : Primrec (fun p : ℕ × ℕ × ℕ × ℕ => leftCode p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  left_rec.comp (Primrec₂.natPair.comp fst (Primrec₂.natPair.comp (fst.comp snd)
    (Primrec₂.natPair.comp
    (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd)))))

theorem rightCode_rec : Primrec (fun p : ℕ × ℕ × ℕ => rightCode p.1 p.2.1 p.2.2) :=
  (right_rec.comp left_rec).comp (Primrec₂.natPair.comp fst (Primrec₂.natPair.comp
    (fst.comp snd) (snd.comp snd)))

theorem leftSlopeCode_rec : Primrec (fun p : ℕ × ℕ × ℕ => leftSlopeCode p.1 p.2.1 p.2.2) :=
  (right_rec.comp (right_rec.comp left_rec)).comp
    (Primrec₂.natPair.comp fst (Primrec₂.natPair.comp (fst.comp snd) (snd.comp snd)))

theorem rightSlopeCode_rec : Primrec (fun p : ℕ × ℕ × ℕ => rightSlopeCode p.1 p.2.1 p.2.2) :=
  (right_rec.comp (right_rec.comp right_rec)).comp
    (Primrec₂.natPair.comp fst (Primrec₂.natPair.comp (fst.comp snd) (snd.comp snd)))

section Typed

variable {F X Y : Type} [Field F] [DecidableEq F] [Fintype X] [Fintype Y]
    [Encodable X] [Encodable Y] [Encodable F] {k : ℕ}

set_option synthInstance.maxSize 850 in
theorem leftCode_exact (D : AffineGameReuse.Data X Y k) (x : X)
    (h : Fin (D.width x) → F) (t : F) (r : TraceIndex F) :
    leftCode (encode x) (encode h) (encode t) (encode r) =
      encode (ThreeVariableVerifierCore.left D x h t r) := rfl

set_option synthInstance.maxSize 850 in
theorem rightCode_exact (D : AffineGameReuse.Data X Y k) (y : Y)
    (s : Fin k → F) (r : TraceIndex F) :
    rightCode (encode y) (encode s) (encode r) =
      encode (ThreeVariableVerifierCore.right D y s r) := rfl

set_option synthInstance.maxSize 850 in
theorem leftSlopeCode_exact (D : AffineGameReuse.Data X Y k) (x : X)
    (l : Finset (Fin (D.width x + 1) → F)) (r : TraceIndex F) :
    leftSlopeCode (encode x) (encode l) (encode r) =
      encode (ThreeVariableVerifierCore.leftSlope D x l r) := rfl

set_option synthInstance.maxSize 850 in
theorem rightSlopeCode_exact (D : AffineGameReuse.Data X Y k) (y : Y)
    (l : Finset (Fin k → F)) (r : TraceIndex F) :
    rightSlopeCode (encode y) (encode l) (encode r) =
      encode (ThreeVariableVerifierCore.rightSlope D y l r) := rfl

end Typed

def prefixCode (n c : ℕ) : ℕ := tupleCode ((tupleEntries c).take n)

theorem prefixCode_rec : Primrec₂ prefixCode :=
  (tupleCode_rec.comp (list_take.comp fst (tupleEntries_rec.comp snd))).to₂

private theorem take_ofFn_nat {m n : ℕ} (hb : m ≤ n) (f : Fin n → ℕ) :
    (List.ofFn f).take m = List.ofFn (UniformMaskPrefix.restrict hb f) := by
  apply List.ext_getElem
  · simp [min_eq_left hb]
  · intro i h₁ h₂
    simp only [List.getElem_take, List.getElem_ofFn, UniformMaskPrefix.restrict]
    rfl

variable {F : Type} [Field F] {q : ℕ}

omit [Field F] in
theorem prefixCode_exact (e : F ≃ Fin q) {m b : ℕ} (hb : m ≤ b) (h : Fin b → F) :
    letI : Encodable F := Encodable.ofEquiv (Fin q) e
    prefixCode m (encode h) = encode (UniformMaskPrefix.restrict hb h) := by
  let : Encodable F := Encodable.ofEquiv (Fin q) e
  unfold prefixCode
  rw [entries_exact e, take_ofFn_nat hb]
  exact tupleCode_exact e (UniformMaskPrefix.restrict hb h)

end Papers.LowTotalDegree.BCSHalting.NumericVariableCodes
