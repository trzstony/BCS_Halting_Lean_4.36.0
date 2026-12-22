module

public import Papers.LowTotalDegree.BCSHalting.NumericLineRanks
public import Papers.LowTotalDegree.BCSHalting.NumericVariableCodes
public import Papers.LowTotalDegree.BCSHalting.RationalLocalRows

/-! Exact point and private-slope addresses for the two local row branches. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.NumericLocalAddresses

open Primrec Encodable NumericFieldLabels NumericVariableCodes NumericLineRanks
open LocalVerifierSampler ThreeVariableVerifierCore

variable {F : Type} [Field F] {q : ℕ}

def pointDigits (e : F ≃ Fin q) (d l z : ℕ) : List ℕ :=
  alongDigits e d (rankFirst q d l) (rankSecond q d l) z


def addressCode (e : F ≃ Fin q) (d l a : ℕ) : (List ℕ × ℕ) ⊕ ℕ :=
  let p := a.unpair
  bif p.1 == (e 0).val then .inr p.2 else
    .inl (pointDigits e d l (labelOp e (· / ·) p.2 p.1), p.1)


def leftAddr (e : F ≃ Fin q) (w x l a : ℕ) : ℕ :=
  match addressCode e (w+1) l a with
  | .inl (p,t) => leftCode x (tupleCode (p.take w)) (p.getD w (e 0).val) t
  | .inr t => leftSlopeCode x l t

def rightAddr (e : F ≃ Fin q) (r y l a : ℕ) : ℕ :=
  match addressCode e r l a with
  | .inl (p,t) => rightCode y (tupleCode p) t
  | .inr t => rightSlopeCode y l t



section Exact

variable [Fintype F] [DecidableEq F]

theorem addressCode_exact (e : F ≃ Fin q) {n : ℕ} (l : Line F n) (a : Index F) :
    letI : Encodable F := Encodable.ofEquiv (Fin q) e
    addressCode e n (encode l.val) (encode a) =
      match CanonicalVerifierLines.address e l a with
      | .inl (p,t) => .inl (List.ofFn (fun i => (e (p i)).val), (e t.val).val)
      | .inr t => .inr (e t.val).val := by
  let : Encodable F := Encodable.ofEquiv (Fin q) e
  have hA : (encode a).unpair = ((e a.val.1).val, (e a.val.2).val) := by
    change (Nat.pair (e a.val.1).val (e a.val.2).val).unpair = _
    rw [Nat.unpair_pair]
  unfold addressCode
  rw [hA]
  by_cases h : a.val.1 = 0
  · simp [h, CanonicalVerifierLines.address]
  · have hn : ((e a.val.1).val == (e 0).val) = false :=
      beq_eq_false_iff_ne.mpr (fun hh => h (e.injective (Fin.ext hh)))
    simp only [hn, Bool.cond_false, CanonicalVerifierLines.address, dite_eq_right h, labelOp_exact]
    exact congrArg (fun p => Sum.inl (p, (e a.val.1).val)) (canonicalPointDigits_exact e l _)

variable {X Y : Type} [Fintype X] [Fintype Y] [Encodable X] [Encodable Y] {k : ℕ}

set_option synthInstance.maxSize 1100 in
theorem leftAddr_exact (e : F ≃ Fin q) (D : AffineGameReuse.Data X Y k) (x : X)
    (l : Line F (D.width x + 1)) (a : Index F) :
    letI : Encodable F := Encodable.ofEquiv (Fin q) e
    leftAddr e (D.width x) (encode x) (encode l.val) (encode a) =
      encode (LocalVerifierSampler.leftAddress D x l.val
        (CanonicalVerifierLines.address e l a)) := by
  let : Encodable F := Encodable.ofEquiv (Fin q) e
  unfold leftAddr
  rw [addressCode_exact e l a]
  cases hh : CanonicalVerifierLines.address e l a with
  | inr t =>
    exact leftSlopeCode_exact D x l.val t
  | inl p =>
    rcases p with ⟨p,t⟩
    have hs := prefixCode_exact e (Nat.le_succ (D.width x)) p
    unfold prefixCode at hs
    rw [entries_exact e] at hs
    have hctx : (List.ofFn fun i => (e (p i)).val).getD (D.width x) (e 0).val =
        (e (p (Fin.last (D.width x)))).val := by
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
      rfl
    change leftCode (encode x) (tupleCode ((List.ofFn fun i => (e (p i)).val).take (D.width x)))
      ((List.ofFn fun i => (e (p i)).val).getD (D.width x) (e 0).val) (e t.val).val = _
    rw [hs, hctx]
    exact leftCode_exact D x (Fin.init p) (p (Fin.last _)) t

set_option synthInstance.maxSize 1100 in
theorem rightAddr_exact (e : F ≃ Fin q) (D : AffineGameReuse.Data X Y k) (y : Y)
    (l : Line F k) (a : Index F) :
    letI : Encodable F := Encodable.ofEquiv (Fin q) e
    rightAddr e k (encode y) (encode l.val) (encode a) =
      encode (LocalVerifierSampler.rightAddress D y l.val
        (CanonicalVerifierLines.address e l a)) := by
  let : Encodable F := Encodable.ofEquiv (Fin q) e
  unfold rightAddr
  rw [addressCode_exact e l a]
  cases hh : CanonicalVerifierLines.address e l a with
  | inr t =>
    exact rightSlopeCode_exact D y l.val t
  | inl p =>
    rcases p with ⟨p,t⟩
    change rightCode (encode y) (tupleCode (List.ofFn fun i => (e (p i)).val)) (e t.val).val = _
    rw [tupleCode_exact e p]
    exact rightCode_exact D y p t


def entryCode (e : F ≃ Fin q) (pair slot : ℕ) : ℕ :=
  if slot = 0 then pair.unpair.1
  else if slot = 1 then pair.unpair.2
  else
    let x := pair.unpair.1.unpair
    let y := pair.unpair.2.unpair
    Nat.pair (labelOp e (· + ·) x.1 y.1) (labelOp e (· + ·) x.2 y.2)

omit [Fintype F] in
theorem entryCode_exact [CharP F 2] (e : F ≃ Fin q) (p : DistinctPair F) (i : Fin 3) :
    letI : Encodable F := Encodable.ofEquiv (Fin q) e
    entryCode e (encode p) i.val = encode (LocalVerifierSampler.entry p i) := by
  let : Encodable F := Encodable.ofEquiv (Fin q) e
  have hp : (encode p).unpair = (encode p.val.1, encode p.val.2) := by
    change (Nat.pair (encode p.val.1) (encode p.val.2)).unpair = _
    rw [Nat.unpair_pair]
  have hh (a : Index F) : (encode a).unpair = ((e a.val.1).val, (e a.val.2).val) := by
    change (Nat.pair (e a.val.1).val (e a.val.2).val).unpair = _
    rw [Nat.unpair_pair]
  fin_cases i
  · simp [entryCode, LocalVerifierSampler.entry, hp]
  · simp [entryCode, LocalVerifierSampler.entry, hp]
  · simp [entryCode, LocalVerifierSampler.entry, hp, hh]
    rfl

def leftLocal (e : F ≃ Fin q) (w row slot : ℕ) : ℕ :=
  let p := row.unpair
  let d := p.2.unpair
  leftAddr e w p.1 d.1 (entryCode e d.2 slot)

def rightLocal (e : F ≃ Fin q) (r row slot : ℕ) : ℕ :=
  let p := row.unpair
  let d := p.2.unpair
  rightAddr e r p.1 d.1 (entryCode e d.2 slot)

set_option synthInstance.maxSize 1100 in
theorem leftLocal_exact [CharP F 2] (e : F ≃ Fin q) (D : AffineGameReuse.Data X Y k)
    (v : RationalLocalRows.LeftRow (F := F) D) (i : Fin 3) :
    letI : Encodable F := Encodable.ofEquiv (Fin q) e
    leftLocal e (D.width v.1) (encode v) i.val =
      encode (((RationalLocalRows.leftCode e D).row v).1 i) := by
  let : Encodable F := Encodable.ofEquiv (Fin q) e
  rcases v with ⟨x,l,p⟩
  have h : (encode (⟨x,l,p⟩ : RationalLocalRows.LeftRow (F := F) D)).unpair =
      (encode x, encode (l,p)) := by simp only [encode_sigma_val, Nat.unpair_pair]
  unfold leftLocal
  rw [h]
  change leftAddr e (D.width x) (encode x) (encode (l,p)).unpair.1
    (entryCode e (encode (l,p)).unpair.2 i.val) = _
  rw [encode_prod_val, Nat.unpair_pair, entryCode_exact e p i]
  exact leftAddr_exact e D x l (LocalVerifierSampler.entry p i)

set_option synthInstance.maxSize 1100 in
theorem rightLocal_exact [CharP F 2] (e : F ≃ Fin q) (D : AffineGameReuse.Data X Y k) (hk : 0 < k)
    (v : RationalLocalRows.RightRow Y F k) (i : Fin 3) :
    letI : Encodable F := Encodable.ofEquiv (Fin q) e
    rightLocal e k (encode v) i.val =
      encode (((RationalLocalRows.rightCode e D hk).row v).1 i) := by
  let : Encodable F := Encodable.ofEquiv (Fin q) e
  rcases v with ⟨y,l,p⟩
  unfold rightLocal
  simp only [encode_prod_val, Nat.unpair_pair]
  rw [entryCode_exact e p i]
  exact rightAddr_exact e D y l (LocalVerifierSampler.entry p i)

end Exact

end Papers.LowTotalDegree.BCSHalting.NumericLocalAddresses
