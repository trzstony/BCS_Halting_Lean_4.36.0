module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeLineCandidates
public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeScalarRelation
import Mathlib.Tactic

/-! The raw ambient pair loop reaches exactly the canonical codes of
all actual affine lines. Multiplicity is removed afterward. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitNativeLineCandidateExact

open Papers.LowTotalDegree.Tuple
open BCSHalting LocalVerifierSampler CanonicalVerifierLines
open ProjectionPCPFieldBitChosenField ProjectionPCPFieldBitNativeCodec
open ProjectionPCPFieldBitNativeFieldLabel ProjectionPCPFieldBitNativeScalarRelation
open ProjectionPCPFieldBitNativeAmbient ProjectionPCPFieldBitNativeAmbientSupport
open ProjectionPCPFieldBitNativeLineExact ProjectionPCPFieldBitNativeLineCandidates
open ProjectionPCPFieldBitNativePointCode

local notation "Bit" => ZMod 2

variable {k d : ℕ} (m : Vector Bit (k + 1))
variable (hm : (Modulus m).Monic) (hd : (Modulus m).natDegree = k)

def encodePoint (a : Fin d → AdjoinRoot (Modulus m)) : PointWords :=
  List.ofFn (fun i => residueBoolWord (residueEncode m hm hd (a i)))

theorem encodePoint_injective : Function.Injective (encodePoint (d := d) m hm hd) := by
  intro a b h
  funext i
  have hc := congrFun (List.ofFn_injective h) i
  have ht := residueBoolWord_injective k hc
  simpa only [residueDecode_encode] using congrArg (residueDecode m) ht

theorem represents_encode_exact {w : List Bool} {x : AdjoinRoot (Modulus m)}
    (h : Represents m w x) :
    w = residueBoolWord (residueEncode m hm hd x) := by
  obtain ⟨v, rfl, rfl⟩ := h
  rw [residueEncode_decode]

theorem pointDifference_exact (a b : Fin d → AdjoinRoot (Modulus m)) :
    pairDifference (encodePoint m hm hd a, encodePoint m hm hd b) =
      encodePoint m hm hd (a - b) := by
  apply List.ext_getElem (by simp [pairDifference, encodePoint])
  intro j hj hj'
  simp only [pairDifference, encodePoint, List.getElem_map, List.getElem_zip, List.getElem_ofFn]
  exact represents_encode_exact m hm hd
    (field_sub m (represents_encode m hm hd _) (represents_encode m hm hd _))

theorem ambient_mem_of_point {n : ℕ} (hn : 2 < n) (b : Bool)
    (m : Vector Bit (fieldBits n + 1)) (hm : (Modulus m).Monic)
    (hd : (Modulus m).natDegree = fieldBits n)
    (a : Fin (ambientDim (n, b)) → AdjoinRoot (Modulus m)) :
    encodePoint m hm hd a ∈ ambientPoints (n, b) :=
  ambient_mem (n, b) hn _ (fun _ => by simp [residueBoolWord])

theorem ambient_point_of_mem {n : ℕ} (hn : 2 < n) (b : Bool)
    (m : Vector Bit (fieldBits n + 1)) (hm : (Modulus m).Monic)
    (hd : (Modulus m).natDegree = fieldBits n)
    {w : PointWords} (hw : w ∈ ambientPoints (n, b)) :
    ∃ a : Fin (ambientDim (n, b)) → AdjoinRoot (Modulus m), w = encodePoint m hm hd a := by
  obtain ⟨v, rfl⟩ := ambient_repr (n, b) hn hw
  exact ⟨fun i => residueDecode m (v i), by simp only [encodePoint, residueEncode_decode]⟩

section Lines

variable [Fact (Irreducible (Modulus m))]
  [Fintype (AdjoinRoot (Modulus m))] [DecidableEq (AdjoinRoot (Modulus m))]

def lineOfPair (a b : Fin d → AdjoinRoot (Modulus m)) (hab : a ≠ b) :
    Line (AdjoinRoot (Modulus m)) d :=
  ⟨EndToEnd.line a (b - a), EndToEnd.mem_lines.mpr ⟨a, b - a, sub_ne_zero.mpr hab.symm, rfl⟩⟩

def canonicalPair (l : Line (AdjoinRoot (Modulus m)) d) : NumPair :=
  ((first (fieldLabel m hm hd) l).val, (second (fieldLabel m hm hd) l).val)

end Lines

section Actual

variable {n : ℕ} (hn : 2 < n) (flag : Bool) (M : Vector Bit (fieldBits n + 1))
variable [Fact (Irreducible (Modulus M))]
  [Fintype (AdjoinRoot (Modulus M))] [DecidableEq (AdjoinRoot (Modulus M))]

variable (hM : (Modulus M).Monic) (hD : (Modulus M).natDegree = fieldBits n)
  (hLead : M.get (Fin.last (fieldBits n)) = 1)

include hn hLead in
theorem candidate_of_pair (a b : Fin (ambientDim (n, flag)) → AdjoinRoot (Modulus M))
    (hab : a ≠ b) :
    candidate ((((n, flag), residueBoolWord M), encodePoint M hM hD a), encodePoint M hM hD b) =
      some (canonicalPair M hM hD (lineOfPair M a b hab)) := by
  have hn' : encodePoint M hM hD a ≠ encodePoint M hM hD b :=
    fun heq => hab (encodePoint_injective M hM hD heq)
  simp only [candidate, candidateLine, Function.comp_apply, candidateData,
    beq_eq_false_iff_ne.mpr hn', Bool.false_eq_true, ↓reduceIte, pointDifference_exact]
  exact chosenLineCode_exact hn M hM hD hLead a (b - a) (lineOfPair M a b hab) rfl

include hn hLead in
theorem candidates_mem_exact (c : NumPair) :
    c ∈ candidates ((n, flag), residueBoolWord M) ↔
      ∃ l : Line (AdjoinRoot (Modulus M)) (ambientDim (n, flag)), canonicalPair M hM hD l = c := by
  simp only [candidates, candidatesAt, oneCandidate, Function.comp_apply, List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, b, hb, hc⟩
    obtain ⟨a, rfl⟩ := ambient_point_of_mem hn flag M hM hD ha
    obtain ⟨b, rfl⟩ := ambient_point_of_mem hn flag M hM hD hb
    by_cases hab : a = b
    · subst b
      simp [candidate] at hc
    · rw [candidate_of_pair hn flag M hM hD hLead a b hab] at hc
      change c ∈ [canonicalPair M hM hD (lineOfPair M a b hab)] at hc
      exact ⟨lineOfPair M a b hab, (List.mem_singleton.mp hc).symm⟩
  · rintro ⟨l, rfl⟩
    let a := LocalVerifierSampler.base l
    let v := direction l
    have hnV : v ≠ 0 := direction_ne_zero l
    have hAB : a ≠ a + v := by
      intro he
      exact hnV (add_left_cancel (show a + v = a + 0 by simpa using he.symm))
    have hLine : lineOfPair M a (a + v) hAB = l := by
      apply Subtype.ext
      change EndToEnd.line a ((a + v) - a) = l.val
      rw [add_sub_cancel_left]
      exact LocalVerifierSampler.line_eq l
    refine ⟨encodePoint M hM hD a, ambient_mem_of_point hn flag M hM hD a,
      encodePoint M hM hD (a + v), ambient_mem_of_point hn flag M hM hD (a + v), ?_⟩
    rw [candidate_of_pair hn flag M hM hD hLead a (a + v) hAB, hLine]
    simp

end Actual

end Papers.LowTotalDegree.ProjectionPCPFieldBitNativeLineCandidateExact
