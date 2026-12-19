module

public import Papers.LowTotalDegree.BCSHalting.NumericRepeatedMass
public import Papers.LowTotalDegree.BCSHalting.NumericVerifierIndices

/-! Exact probability of each of the three ordered wire row kinds. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.NumericVerifierMass

open Primrec Encodable Turing
open NumericRepeatedMass NumericBaseMass NumericRepeatedLayout NumericRepetitionCount
open PrimitiveGaussianCodes PrimitiveGaussianRecursion FiniteWireCodes BaseCodeRecognition
open ThreeVariableVerifierCore RationalComparisonRows RationalLocalRows
open MatrixMachineVerifier
open PrecisionMachineChecks (checks)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {q : ℕ}

def localCoin (e : F ≃ Fin q) (d : ℕ) : RatCode :=
  inverseNat (canonicalCodes (NumericLocalIndices.drawCodes e d)).length

omit [Fintype F] [DecidableEq F] in
theorem localCoin_rec (e : F ≃ Fin q) : Primrec (localCoin e) :=
  inverseNat_rec.comp (list_length.comp (canonicalCodes_rec.comp
    (NumericLocalIndices.drawCodes_rec e)))

theorem localCoin_value {d : ℕ} (e : F ≃ Fin q) (a : DrawRow F d) :
    ratValue (localCoin e d) = RationalLocalRows.drawMass a := by
  let : Encodable F := Encodable.ofEquiv (Fin q) e
  unfold localCoin
  rw [canonicalCodes_exact (NumericLocalIndices.drawCodes_cover e d), finiteCodes,
    List.length_map, length_sortedUniv]
  exact inverseNat_value (Fintype.card_pos_iff.mpr ⟨a⟩)

def compareCode (traceCount fieldCount b r : ℕ) (p : RatCode) : RatCode :=
  mulCode (199, 0, 199) (mulCode
    (mulCode (inverseNat traceCount) (inverseNat fieldCount))
    (mulCode (mulCode p (inverseNat (fieldCount ^ b))) (inverseNat (fieldCount ^ r))))

def localCode (p c : RatCode) : RatCode := mulCode (1, 0, 399) (mulCode p c)

theorem compareCode_rec (traceCount fieldCount : ℕ) :
    Primrec (fun p : ℕ × ℕ × RatCode => compareCode traceCount fieldCount p.1 p.2.1 p.2.2) := by
  have hp : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact mulCode_rec.comp (const (199, 0, 199))
    (mulCode_rec.comp (const _)
      (mulCode_rec.comp
        (mulCode_rec.comp (snd.comp snd) (inverseNat_rec.comp (hp.comp (const fieldCount) fst)))
        (inverseNat_rec.comp (hp.comp (const fieldCount) (fst.comp snd)))))

theorem localCode_rec : Primrec₂ localCode :=
  (mulCode_rec.comp (const (1, 0, 399)) (mulCode_rec.comp fst snd)).to₂

theorem compareCode_value {t q : ℕ} (ht : 0 < t) (hq : 0 < q) (b r : ℕ) (p : RatCode) :
    ratValue (compareCode t q b r p) = (199 / 200) * ((t : ℚ)⁻¹ * (q : ℚ)⁻¹ *
      (ratValue p * ((q ^ b : ℕ) : ℚ)⁻¹ * ((q ^ r : ℕ) : ℚ)⁻¹)) := by
  simp only [compareCode, ratValue_mul, inverseNat_value ht, inverseNat_value hq,
    inverseNat_value (pow_pos hq _)]
  norm_num [ratValue, denominator]

theorem localCode_value (p c : RatCode) :
    ratValue (localCode p c) = (1 / 400) * (ratValue p * ratValue c) := by
  simp only [localCode, ratValue_mul]
  norm_num [ratValue, denominator]

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Primcodable Γ] [Primcodable Λ] [Fintype Γ] [Fintype Λ]

def cmpMass (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (C : RatCode)
    (t f : ℕ) (p : List Γ × ℕ) : RatCode :=
  let r := copies n k hk M C p.1
  let xy := p.2.unpair.2.unpair.1.unpair
  compareCode t f (r * numericVarCount n k hk M p.1) r (joint n k hk M (p.1, xy))

def leftMassCode (e : F ≃ Fin q) (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (C : RatCode)
    (p : List Γ × ℕ) : RatCode :=
  let x := p.2.unpair.1
  localCode (leftMarg n k hk M (p.1, copies n k hk M C p.1, x))
    (localCoin e (tupleWidth n k hk M (p.1, x) + 1))

def rightMassCode (e : F ≃ Fin q) (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (C : RatCode)
    (p : List Γ × ℕ) : RatCode :=
  let r := copies n k hk M C p.1
  localCode (rightMarg n k hk M (p.1, r, p.2.unpair.1)) (localCoin e r)

private theorem compareCode_comp {A : Type} [Primcodable A] (t f : ℕ)
    {b r : A → ℕ} {mass : A → RatCode} (hb : Computable b) (hr : Computable r)
    (hm : Computable mass) : Computable (fun p => compareCode t f (b p) (r p) (mass p)) := by
  have hp : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hB := inverseNat_rec.to_comp.comp (hp.to_comp.comp (Computable.const f) hb)
  have hR := inverseNat_rec.to_comp.comp (hp.to_comp.comp (Computable.const f) hr)
  exact mulCode_rec.to_comp.comp (Computable.const (199, 0, 199))
    (mulCode_rec.to_comp.comp (Computable.const (mulCode (inverseNat t) (inverseNat f)))
      (mulCode_rec.to_comp.comp (mulCode_rec.to_comp.comp hm hB) hR))

theorem cmpMass_computable (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (C : RatCode)
    (t f : ℕ) : Computable (cmpMass n k hk M C t f) := by
  change Computable (fun p : List Γ × ℕ => compareCode t f
    (copies n k hk M C p.1 * numericVarCount n k hk M p.1) (copies n k hk M C p.1)
    (joint n k hk M (p.1, p.2.unpair.2.unpair.1.unpair)))
  have hu : Computable (fun p : List Γ × ℕ => p.1) := Computable.fst
  have hr := (copies_computable n k hk M C).comp hu
  have hb : Computable (fun p : List Γ × ℕ => copies n k hk M C p.1 * numericVarCount n
    k hk M p.1) :=
    nat_mul.to_comp.comp hr ((numericVarCount_computable n k hk M).comp hu)
  have hxy : Primrec (fun j : ℕ => j.unpair.2.unpair.1.unpair) :=
    unpair.comp (fst.comp (unpair.comp (snd.comp unpair)))
  have hm : Computable (fun p : List Γ × ℕ => joint n k hk M (p.1, p.2.unpair.2.unpair.1.unpair)) :=
    (joint_computable n k hk M).comp (hu.pair (hxy.to_comp.comp Computable.snd))
  exact compareCode_comp t f hb hr hm

omit [Fintype F] [DecidableEq F] in
theorem leftMassCode_computable (e : F ≃ Fin q) (n k : ℕ) (hk : 0 < k)
    (M : TM0.Machine Γ Λ) (C : RatCode) : Computable (leftMassCode e n k hk M C) := by
  have hu : Computable (fun p : List Γ × ℕ => p.1) := Computable.fst
  have hx := (fst.comp unpair).to_comp.comp (Computable.snd : Computable (fun p : List
    Γ × ℕ => p.2))
  have hr := (copies_computable n k hk M C).comp hu
  exact localCode_rec.to_comp.comp ((leftMarg_computable n k hk M).comp (hu.pair (hr.pair hx)))
    ((localCoin_rec e).to_comp.comp
      (Primrec.succ.to_comp.comp ((tupleWidth_computable n k hk M).comp (hu.pair hx))))

omit [Fintype F] [DecidableEq F] in
theorem rightMassCode_computable (e : F ≃ Fin q) (n k : ℕ) (hk : 0 < k)
    (M : TM0.Machine Γ Λ) (C : RatCode) : Computable (rightMassCode e n k hk M C) := by
  have hu : Computable (fun p : List Γ × ℕ => p.1) := Computable.fst
  have hy := (fst.comp unpair).to_comp.comp (Computable.snd : Computable (fun p : List
    Γ × ℕ => p.2))
  have hr := (copies_computable n k hk M C).comp hu
  exact localCode_rec.to_comp.comp ((rightMarg_computable n k hk M).comp (hu.pair (hr.pair hy)))
    ((localCoin_rec e).to_comp.comp hr)

section Mix

def choose {A B : Type} (l r : A → ℕ → B) (p : A × ℕ) : B :=
  bif p.2.bodd then r p.1 p.2.div2 else l p.1 p.2.div2

theorem choose_computable {A B : Type} [Primcodable A] [Primcodable B] {l r : A → ℕ → B}
    (hl : Computable₂ l) (hr : Computable₂ r) : Computable (choose l r) := by
  have hl' := hl.comp Computable.fst (nat_div2.to_comp.comp Computable.snd)
  have hr' := hr.comp Computable.fst (nat_div2.to_comp.comp Computable.snd)
  have hCond : Primrec (fun z : Bool × B × B => bif z.1 then z.2.1 else z.2.2) :=
    Primrec.cond fst (fst.comp snd) (snd.comp snd)
  exact hCond.to_comp.comp ((nat_bodd.to_comp.comp Computable.snd).pair (hr'.pair hl'))

@[simp] theorem choose_left {A B : Type} (l r : A → ℕ → B) (u : A) (i : ℕ) :
    choose l r (u, BaseLayoutNumericCodes.left i) = l u i := by
  change (bif (Nat.bit false i).bodd then r u (Nat.bit false i).div2 else
    l u (Nat.bit false i).div2) = _
  simp

@[simp] theorem choose_right {A B : Type} (l r : A → ℕ → B) (u : A) (i : ℕ) :
    choose l r (u, BaseLayoutNumericCodes.right i) = r u i := by
  change (bif (Nat.bit true i).bodd then r u (Nat.bit true i).div2 else
    l u (Nat.bit true i).div2) = _
  simp

end Mix

def tapeMass (e : F ≃ Fin q) (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (C : RatCode) :
    List Γ × ℕ → RatCode :=
  choose (fun u j => cmpMass n k hk M C (Fintype.card (TraceIndex F)) q (u, j))
    (fun u j => choose (fun u j => leftMassCode e n k hk M C (u, j))
      (fun u j => rightMassCode e n k hk M C (u, j)) (u, j))

theorem tapeMass_computable (e : F ≃ Fin q) (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ)
    (C : RatCode) : Computable (tapeMass e n k hk M C) :=
  choose_computable (cmpMass_computable n k hk M C _ _).to₂
    (choose_computable (leftMassCode_computable e n k hk M C).to₂
      (rightMassCode_computable e n k hk M C).to₂).to₂


abbrev MachineX (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (u : List Γ) :=
  MatrixMachineBase.Row (n + 1) (MatrixMachineBase.signedRelators (n + 1)
    (checks n k hk (EJPrecisionBounds.bounds n) M u) M u)

abbrev MachineY (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (u : List Γ) :=
  MatrixMachineBase.Variable (n + 1) (MatrixMachineBase.signedRelators (n + 1)
    (checks n k hk (EJPrecisionBounds.bounds n) M u) M u)

set_option maxSynthPendingDepth 45 in
set_option synthInstance.maxSize 850 in
abbrev packed (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (u : List Γ) (r : ℕ) :
    AffineGameReuse.Data (Fin r → MachineX n k hk M u) (Fin r → MachineY n k hk M u) r :=
  let c := checks n k hk (EJPrecisionBounds.bounds n) M u
  letI := variableOrder (n + 1) c M u
  RepeatedAffineData.data (BaseAffineData.data (MatrixMachineBase.layout (n + 1) c M u)) r

omit [Fintype F] in
set_option synthInstance.maxSize 700 in
private theorem cmp_decode {X Y : Type} [Encodable X] [Encodable Y] [Encodable F]
    {b r : ℕ} (a : RowIndex X Y F b r) :
    (encode a).unpair.2.unpair.1.unpair = (encode a.2.1.1, encode a.2.1.2) := by
  rcases a with ⟨o, ⟨⟨x, y⟩, masks⟩⟩
  simp only [encode_prod_val, Nat.unpair_pair]

set_option synthInstance.maxSize 850 in
set_option maxSynthPendingDepth 50 in
theorem cmpMass_exact (e : F ≃ Fin q) (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (C : RatCode)
    (u : List Γ) (a : let r := copies n k hk M C u
      let Y := MachineY n k hk M u
      RowIndex (Fin r → MachineX n k hk M u) (Fin r → Y) F (r * Fintype.card Y) r) :
    letI : Encodable F := Encodable.ofEquiv (Fin q) e
    ratValue (cmpMass n k hk M C (Fintype.card (TraceIndex F)) q (u, encode a)) =
      (199 / 200) * RationalComparisonRows.rowMass (packed n k hk M u (copies n k hk M C u)) a := by
  let : Encodable F := Encodable.ofEquiv (Fin q) e
  let r := copies n k hk M C u
  let X := MachineX n k hk M u
  let Y := MachineY n k hk M u
  let D := packed n k hk M u r
  have ht : 0 < Fintype.card (TraceIndex F) := Fintype.card_pos_iff.mpr ⟨a.1.1⟩
  have hqCard : Fintype.card F = q := (Fintype.card_congr e).trans (Fintype.card_fin q)
  have hq : 0 < q := hqCard ▸ Fintype.card_pos_iff.mpr ⟨a.1.2⟩
  have hNat : numericVarCount n k hk M u = Fintype.card Y := numericVarCount_exact n k hk M u
  have hDecode : (encode a).unpair.2.unpair.1.unpair =
      (encode a.2.1.1, encode a.2.1.2) :=
    cmp_decode (X := Fin r → X) (Y := Fin r → Y) (b := r * Fintype.card Y) (r := r) a
  change ratValue (compareCode (Fintype.card (TraceIndex F)) q (r * numericVarCount n k hk M u)
    r (joint n k hk M (u, (encode a).unpair.2.unpair.1.unpair))) = 199 / 200 * _
  rw [hDecode, hNat, compareCode_value ht hq]
  rw [joint_exact n k hk M u r a.2.1.1 a.2.1.2]
  simp only [RationalComparisonRows.rowMass, Fintype.card_fun, Fintype.card_fin, hqCard]
  rfl

set_option synthInstance.maxSize 850 in
set_option maxSynthPendingDepth 50 in
theorem leftMassCode_exact (e : F ≃ Fin q) (n k : ℕ) (hk : 0 < k)
    (M : TM0.Machine Γ Λ) (C : RatCode) (u : List Γ)
    (a : LeftRow (F := F) (packed n k hk M u (copies n k hk M C u))) :
    letI : Encodable F := Encodable.ofEquiv (Fin q) e
    ratValue (leftMassCode e n k hk M C (u, encode a)) =
      (1 / 400) * RationalLocalRows.leftMass (packed n k hk M u (copies n k hk M C u)) a := by
  let : Encodable F := Encodable.ofEquiv (Fin q) e
  let r := copies n k hk M C u
  let D := packed n k hk M u r
  have ha : (encode a).unpair.1 = encode a.1 := by
    rcases a with ⟨x, d⟩
    simp only [encode_sigma_val, Nat.unpair_pair]
  change ratValue (localCode (leftMarg n k hk M (u, r, (encode a).unpair.1))
    (localCoin e (tupleWidth n k hk M (u, (encode a).unpair.1) + 1))) = (1 / 400) * _
  rw [ha, localCode_value, tupleWidth_exact n k hk M u r a.1, leftMarg_exact n k hk M u r a.1]
  rw [localCoin_value e a.2]
  rfl

set_option synthInstance.maxSize 850 in
set_option maxSynthPendingDepth 50 in
theorem rightMassCode_exact (e : F ≃ Fin q) (n k : ℕ) (hk : 0 < k)
    (M : TM0.Machine Γ Λ) (C : RatCode) (u : List Γ)
    (a : RightRow (Fin (copies n k hk M C u) → MachineY n k hk M u) F (copies n k hk M C u)) :
    letI : Encodable F := Encodable.ofEquiv (Fin q) e
    ratValue (rightMassCode e n k hk M C (u, encode a)) =
      (1 / 400) * RationalLocalRows.rightMass (X := Fin (copies n k hk M C u) → MachineX n k hk M u)
        (packed n k hk M u (copies n k hk M C u)) a := by
  let : Encodable F := Encodable.ofEquiv (Fin q) e
  let r := copies n k hk M C u
  have ha : (encode a).unpair.1 = encode a.1 := by
    rcases a with ⟨y, d⟩
    simp only [encode_prod_val, Nat.unpair_pair]
  change ratValue (localCode (rightMarg n k hk M (u, r, (encode a).unpair.1))
    (localCoin e r)) = (1 / 400) * _
  rw [ha, localCode_value, rightMarg_exact n k hk M u r a.1, localCoin_value e a.2]
  rfl


set_option synthInstance.maxSize 1400 in
set_option maxSynthPendingDepth 50 in
set_option maxHeartbeats 1000000 in
-- Elaborate the concrete repeated row type and its encoded mass at once.
theorem tapeMass_exact [Algebra (ZMod 2) F] [CharP F 2]
    (e : F ≃ Fin q) (T : TraceTable F) (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (C : RatCode)
    (u : List Γ) (hr : 0 < copies n k hk M C u)
    (hb : let r := copies n k hk M C u
      ∀ x, (packed n k hk M u r).width x ≤ r * Fintype.card (MachineY n k hk M u))
    (i : let r := copies n k hk M C u
      SerializedRevisedVerifier.Index (F := F) (b := r * Fintype.card (MachineY n k hk M u))
        (packed n k hk M u r)) :
    letI : Encodable F := Encodable.ofEquiv (Fin q) e
    ratValue (tapeMass e n k hk M C (u, encode i)) =
      (SerializedRevisedVerifier.code e T (packed n k hk M u (copies n k hk M C u))
        hb hr).mass i := by
  let : Encodable F := Encodable.ofEquiv (Fin q) e
  rcases i with (a | a | a)
  · change ratValue (tapeMass e n k hk M C (u, BaseLayoutNumericCodes.left (encode a))) =
      (199 / 200) * _
    simpa only [tapeMass, choose_left, RationalComparisonRows.code] using
      cmpMass_exact e n k hk M C u a
  · change ratValue (tapeMass e n k hk M C
      (u, BaseLayoutNumericCodes.right (BaseLayoutNumericCodes.left (encode a)))) = (1 / 400) * _
    simpa only [tapeMass, choose_right, choose_left, RationalLocalRows.leftCode]
      using leftMassCode_exact e n k hk M C u a
  · change ratValue (tapeMass e n k hk M C
      (u, BaseLayoutNumericCodes.right (BaseLayoutNumericCodes.right (encode a)))) = (1 / 400) * _
    simpa only [tapeMass, choose_right, RationalLocalRows.rightCode] using
      rightMassCode_exact e n k hk M C u a

end Papers.LowTotalDegree.BCSHalting.NumericVerifierMass
