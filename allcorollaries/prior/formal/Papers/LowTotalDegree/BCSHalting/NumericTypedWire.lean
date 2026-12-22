module

public import Papers.LowTotalDegree.BCSHalting.NumericVerifierIndices
public import Papers.LowTotalDegree.BCSHalting.ExecutableVerifierRows

/-! Generic typed eliminators hide the dependent encoder dictionary from
concrete machine specializations. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.NumericTypedWire

open Encodable ThreeVariableVerifierCore RationalComparisonRows RationalLocalRows
open BaseLayoutNumericCodes (left right)
open VerifierWireFormat

variable {F X Y : Type} [Field F] [Fintype F] [DecidableEq F]
  [Fintype X] [Fintype Y] [Encodable X] [Encodable Y] {q b r : ℕ}

set_option synthInstance.maxSize 550 in
def index (e : F ≃ Fin q) (D : AffineGameReuse.Data X Y r)
    (j : SerializedRevisedVerifier.Index (F := F) (b := b) D) : ℕ :=
  letI : Encodable F := Encodable.ofEquiv (Fin q) e
  encode j

set_option synthInstance.maxSize 550 in
theorem index_comp (e : F ≃ Fin q) (D : AffineGameReuse.Data X Y r)
    (j : RowIndex X Y F b r) :
    letI : Encodable F := Encodable.ofEquiv (Fin q) e
    index e D (.inl j) = left (encode j) := rfl

set_option synthInstance.maxSize 550 in
theorem index_left (e : F ≃ Fin q) (D : AffineGameReuse.Data X Y r) (j : LeftRow (F := F) D) :
    letI : Encodable F := Encodable.ofEquiv (Fin q) e
    index (b := b) e D (.inr (.inl j)) = right (left (encode j)) := rfl

set_option synthInstance.maxSize 550 in
theorem index_right (e : F ≃ Fin q) (D : AffineGameReuse.Data X Y r) (j : RightRow Y F r) :
    letI : Encodable F := Encodable.ofEquiv (Fin q) e
    index (b := b) e D (.inr (.inr j)) = right (right (encode j)) := rfl

variable [Algebra (ZMod 2) F] [CharP F 2]

set_option synthInstance.maxSize 650 in
def label (e : F ≃ Fin q) (T : TraceTable F) (D : AffineGameReuse.Data X Y r)
    (hb : ∀ x, D.width x ≤ b) (hr : 0 < r)
    (j : SerializedRevisedVerifier.Index (F := F) (b := b) D) (s : Fin 3) : ℕ :=
  letI : Encodable F := Encodable.ofEquiv (Fin q) e
  encode (((SerializedRevisedVerifier.code e T D hb hr).row j).1 s)

set_option synthInstance.maxSize 650 in
def wireRow (e : F ≃ Fin q) (T : TraceTable F) (D : AffineGameReuse.Data X Y r)
    (hb : ∀ x, D.width x ≤ b) (hr : 0 < r)
    (j : SerializedRevisedVerifier.Index (F := F) (b := b) D) : WireRow :=
  letI : Encodable F := Encodable.ofEquiv (Fin q) e
  encodeRow (SerializedRevisedVerifier.code e T D hb hr) j

set_option synthInstance.maxSize 650 in
theorem wireRow_values (e : F ≃ Fin q) (T : TraceTable F) (D : AffineGameReuse.Data X Y r)
    (hb : ∀ x, D.width x ≤ b) (hr : 0 < r)
    (j : SerializedRevisedVerifier.Index (F := F) (b := b) D) :
    wireRow e T D hb hr j = ⟨label e T D hb hr j 0, label e T D hb hr j 1,
      label e T D hb hr j 2, ((SerializedRevisedVerifier.code e T D hb hr).row j).2,
      (SerializedRevisedVerifier.code e T D hb hr).mass j⟩ := rfl

set_option synthInstance.maxSize 650 in
theorem serialize_eq (e : F ≃ Fin q) (T : TraceTable F) (D : AffineGameReuse.Data X Y r)
    (hb : ∀ x, D.width x ≤ b) (hr : 0 < r) (f : ℕ → WireRow)
    (h : ∀ j, f (index e D j) = wireRow e T D hb hr j) :
    (NumericVerifierIndices.typedIndexCodes e D b).map f =
      ExecutableVerifierRows.serialize e T D hb hr := by
  let : Encodable F := Encodable.ofEquiv (Fin q) e
  unfold NumericVerifierIndices.typedIndexCodes BaseCodeRecognition.finiteCodes
    ExecutableVerifierRows.serialize VerifierWireFormat.serialize
  rw [List.map_map]
  exact List.map_congr_left (fun j _ => h j)

end Papers.LowTotalDegree.BCSHalting.NumericTypedWire
