module

public import Papers.LowTotalDegree.TupleNativeFactoredIdentity
import Mathlib.Tactic

/-! Exact serialization of the existing typed circuit and sample, plus
correspondence of both native identity sides to their original counted outputs. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing.MultiTapeTM

variable {m : Fin 5 → ℕ} {s n : ℕ}

local notation "h" => wireCount m s
local notation "E" => fieldExponent (wireCount m s) s
local notation "Bits" => BinaryVerifierSymbol (wireCount m s) s
local notation "L" => canonicalFiveLayout m s

def nativeTypedIdentityGate (G : CircuitCheck (Fin h) n) (j : Fin n) : NativeIdentityGate :=
  (List.ofFn (fun k => (G.wire j k).val),nativeGateAcceptanceRows G j)

def nativeTypedIdentityCircuit (G : CircuitCheck (Fin h) n) : NativeIdentityCircuit :=
  ((G.output.val,List.ofFn (fun i => ((L).literal i).val)),
    List.ofFn (nativeTypedIdentityGate (m := m) (s := s) G))

def nativeTypedIdentityInput (modulus : Vector (ZMod 2) (E + 1)) (G : CircuitCheck (Fin h) n)
    (z : Fin h → Bits) (b : AnswerIndex h → Bits) : NativeIdentityInput :=
  ((E,residueBoolWord modulus),nativeTypedIdentityCircuit (m := m) (s := s) G,
    List.ofFn (fun j => residueBoolWord (z j)),nativeTypedBobRows (m := m) (s := s) b)

private theorem nativeMapRange_ofFn {α : Type} {k : ℕ} (f : ℕ → α) (g : Fin k → α)
    (he : ∀ i : Fin k, f i.val = g i) :
    (List.range k).map f = List.ofFn g := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  have hlt : i < k := by simpa using hi
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  exact he ⟨i,hlt⟩

theorem nativeIdentityGateInput_typed (modulus : Vector (ZMod 2) (E + 1))
    (G : CircuitCheck (Fin h) n) (z : Fin h → Bits) (b : AnswerIndex h → Bits) (j : Fin n) :
    nativeIdentityGateInput (nativeTypedIdentityInput (m := m) (s := s) modulus G z b)
      (nativeTypedIdentityGate (m := m) (s := s) G j) =
      ((E,residueBoolWord modulus),nativeGateAcceptanceRows G j,
        List.ofFn (fun k => residueBoolWord (z (G.wire j k)))) := by
  unfold nativeIdentityGateInput nativeTypedIdentityInput nativeTypedIdentityGate
  dsimp only
  congr 2
  apply nativeMapRange_ofFn
  intro i
  rw [nativeListOfFn_getD (fun k => (G.wire j k).val) i,
    nativeListOfFn_getD _ (G.wire j i)]

theorem nativeIdentityGateProduct_counted (modulus : Vector (ZMod 2) (E + 1))
    (hm : searchBinaryModulus E = some modulus)
    (G : CircuitCheck (Fin h) n) (z : Fin h → Bits) (b : AnswerIndex h → Bits) :
    let _ := searchedExecutableBinaryField h s modulus hm
    nativeIdentityGateProduct (nativeTypedIdentityInput (m := m) (s := s) modulus G z b) =
      residueBoolWord (chargedFieldExpr modulus (.mulFin n (executableGateExpr G z))).1 := by
  let _ := searchedExecutableBinaryField h s modulus hm
  let p := nativeTypedIdentityInput (m := m) (s := s) modulus G z b
  have hg (j : Fin n) :
      nativeGateIdentity
        (nativeIdentityGateInput p (nativeTypedIdentityGate (m := m) (s := s) G j)) =
        residueBoolWord (chargedFieldExpr modulus (executableGateExpr G z j)).1 := by
    unfold p
    rw [nativeIdentityGateInput_typed, nativeGateIdentity_counted modulus hm G z j]
  change nativeIdentityGateProduct p = _
  unfold nativeIdentityGateProduct
  change nativeFieldFold ((true,E,residueBoolWord modulus),
    (List.ofFn (nativeTypedIdentityGate (m := m) (s := s) G)).map
      (fun g => nativeGateIdentity (nativeIdentityGateInput p g))) = _
  simp only [List.map_ofFn, Function.comp_def, hg]
  exact nativeFieldFold_mul_counted modulus hm (executableGateExpr G z)

theorem nativeIdentityLiteralProduct_counted (modulus : Vector (ZMod 2) (E + 1))
    (hm : searchBinaryModulus E = some modulus)
    (G : CircuitCheck (Fin h) n) (z : Fin h → Bits) (b : AnswerIndex h → Bits) :
    let _ := searchedExecutableBinaryField h s modulus hm
    nativeIdentityLiteralProduct (nativeTypedIdentityInput (m := m) (s := s) modulus G z b) =
      residueBoolWord (chargedFieldExpr modulus
        (.mulFin 5 (fun i => .sub (.input (b (Sum.inl i))) (.input (z ((L).literal i)))))).1 := by
  let _ := searchedExecutableBinaryField h s modulus hm
  let p := nativeTypedIdentityInput (m := m) (s := s) modulus G z b
  let f (i : Fin 5) : FieldCheckExpr Bits :=
    .sub (.input (b (Sum.inl i))) (.input (z ((L).literal i)))
  have hs : (List.range 5).map (nativeIdentityLiteralTerm p) =
      List.ofFn (fun i => residueBoolWord (chargedFieldExpr modulus (f i)).1) := by
    apply nativeMapRange_ofFn
    intro i
    have hi : (finSumFinEquiv (Sum.inl i : AnswerIndex h)).val = i.val := rfl
    unfold nativeIdentityLiteralTerm p nativeTypedIdentityInput nativeTypedIdentityCircuit
    dsimp only
    rw [nativeListOfFn_getD (fun i => ((L).literal i).val) i,
      nativeListOfFn_getD _ ((L).literal i)]
    have hb := nativeLineBob_getD (m := m) (s := s) b (Sum.inl i)
    rw [hi] at hb
    rw [hb]
    exact nativeResidueSub_word modulus (b (Sum.inl i)) (z ((L).literal i))
  change nativeFieldFold ((true,E,residueBoolWord modulus),
    (List.range 5).map (nativeIdentityLiteralTerm p)) = _
  rw [hs]
  exact nativeFieldFold_mul_counted modulus hm f

theorem nativeIdentityLeft_counted (modulus : Vector (ZMod 2) (E + 1))
    (hm : searchBinaryModulus E = some modulus)
    (G : CircuitCheck (Fin h) n) (z : Fin h → Bits) (b : AnswerIndex h → Bits) :
    let _ := searchedExecutableBinaryField h s modulus hm
    nativeIdentityLeft (nativeTypedIdentityInput (m := m) (s := s) modulus G z b) =
      residueBoolWord (chargedFieldExpr modulus (executableIdentityLeftExpr L G z b)).1 := by
  let _ := searchedExecutableBinaryField h s modulus hm
  unfold nativeIdentityLeft
  rw [nativeIdentityGateProduct_counted modulus hm, nativeIdentityLiteralProduct_counted modulus hm]
  change nativeBinaryFieldMul (residueBoolWord modulus,
    nativeBinaryFieldMul (residueBoolWord modulus,
      (List.ofFn (fun j => residueBoolWord (z j))).getD G.output.val [],_),_) = _
  rw [nativeListOfFn_getD _ G.output, nativeBinaryFieldMul_counted, nativeBinaryFieldMul_counted]
  rfl

theorem nativeIdentityRight_counted (modulus : Vector (ZMod 2) (E + 1))
    (hm : searchBinaryModulus E = some modulus)
    (G : CircuitCheck (Fin h) n) (z : Fin h → Bits) (b : AnswerIndex h → Bits) :
    let _ := searchedExecutableBinaryField h s modulus hm
    nativeIdentityRight (nativeTypedIdentityInput (m := m) (s := s) modulus G z b) =
      residueBoolWord (chargedFieldExpr modulus (identityRightExpr z b)).1 := by
  let _ := searchedExecutableBinaryField h s modulus hm
  let p := nativeTypedIdentityInput (m := m) (s := s) modulus G z b
  let f (j : Fin h) : FieldCheckExpr Bits :=
    .mul (.mul (.input (b (Sum.inr j))) (.input (z j))) (.sub (.input 1) (.input (z j)))
  have hr : (List.range h).map (nativeIdentityRightTerm p) =
      List.ofFn (fun i => residueBoolWord (chargedFieldExpr modulus (f i)).1) := by
    apply nativeMapRange_ofFn
    intro i
    have hi : (finSumFinEquiv (Sum.inr i : AnswerIndex h)).val = 5 + i.val := rfl
    unfold nativeIdentityRightTerm p nativeTypedIdentityInput
    dsimp only
    have hb := nativeLineBob_getD (m := m) (s := s) b (Sum.inr i)
    rw [hi] at hb
    rw [hb, nativeListOfFn_getD _ i, nativeBinaryOne_eq_residueBoolWord,
      nativeResidueSub_word modulus, nativeBinaryFieldMul_counted, nativeBinaryFieldMul_counted]
    rfl
  have hrows : p.2.2.1.length = h := by simp [p, nativeTypedIdentityInput]
  change nativeIdentityRight p = _
  unfold nativeIdentityRight
  rw [hrows, hr]
  exact nativeFieldFold_add_counted modulus hm f

theorem nativeIdentityCheck_counted (modulus : Vector (ZMod 2) (E + 1))
    (hm : searchBinaryModulus E = some modulus)
    (G : CircuitCheck (Fin h) n) (z : Fin h → Bits) (b : AnswerIndex h → Bits) :
    let _ := searchedExecutableBinaryField h s modulus hm
    nativeIdentityCheck (nativeTypedIdentityInput (m := m) (s := s) modulus G z b) =
      (chargedIdentityCheck (chargedFieldExpr modulus) E L G z b).1 := by
  let _ := searchedExecutableBinaryField h s modulus hm
  unfold nativeIdentityCheck chargedIdentityCheck
  rw [nativeIdentityLeft_counted modulus hm, nativeIdentityRight_counted modulus hm]
  simp only [beq_eq_decide, (residueBoolWord_injective E).eq_iff]

end Papers.LowTotalDegree.Tuple
