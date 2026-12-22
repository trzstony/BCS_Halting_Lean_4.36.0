module

public import Papers.LowTotalDegree.BCSHalting.NumericWireLines
public import Papers.LowTotalDegree.BCSHalting.NumericRepeatedLayout
public import Papers.LowTotalDegree.BCSHalting.NumericBaseAlphabet
public import Papers.LowTotalDegree.BCSHalting.NumericRepetitionCount

/-! Code-level left and right local draws, with exact line labels and the
canonical numeric row order used by the original serializer. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.NumericLocalIndices

open Primrec Encodable Turing BaseCodeRecognition FiniteWireCodes FiniteWireTupleCodes
open NumericWireLines NumericRepeatedLayout NumericBaseAlphabet NumericRepetitionCount
open RationalLocalRows LocalVerifierSampler PrimitiveGaussianCodes
open MatrixMachineVerifier
open PrecisionMachineChecks (checks)

private theorem covers_filter {A : Type} [Encodable A] {p : A → Prop} [DecidablePred p]
    {L : List ℕ} {v : ℕ → Bool} (hL : Covers L A)
    (hv : ∀ a, v (encode a) = true ↔ p a) : Covers (L.filter v) {a // p a} := by
  intro z
  rw [List.mem_filter]
  constructor
  · rintro ⟨hz, hvz⟩
    obtain ⟨a, rfl⟩ := (hL _).1 hz
    exact ⟨⟨a, (hv a).1 hvz⟩, rfl⟩
  · rintro ⟨⟨a, ha⟩, rfl⟩
    exact ⟨(hL _).2 ⟨a, rfl⟩, (hv a).2 ha⟩

variable {F : Type} {q : ℕ}

theorem fieldCodes_cover (e : F ≃ Fin q) :
    letI : Encodable F := Encodable.ofEquiv (Fin q) e
    Covers (List.range q) F := by
  let : Encodable F := Encodable.ofEquiv (Fin q) e
  intro z
  rw [List.mem_range]
  constructor
  · intro h
    exact ⟨e.symm ⟨z, h⟩, by change z = (e (e.symm ⟨z, h⟩)).val; simp⟩
  · rintro ⟨a, rfl⟩
    exact (e a).isLt

variable [Field F] [Fintype F] [DecidableEq F]

def indexCodes (e : F ≃ Fin q) : List ℕ :=
  (pairCodes (List.range q) (List.range q)).filter fun z =>
    z != Nat.pair (e 0).val (e 0).val

def distinctCodes (e : F ≃ Fin q) : List ℕ :=
  (pairCodes (indexCodes e) (indexCodes e)).filter fun z => z.unpair.1 != z.unpair.2

def drawCodes (e : F ≃ Fin q) (n : ℕ) : List ℕ :=
  pairCodes (lineCodes e n) (distinctCodes e)

omit [Fintype F] [DecidableEq F] in
theorem drawCodes_rec (e : F ≃ Fin q) : Primrec (drawCodes e) :=
  pairCodes_rec.comp (lineCodes_rec e) (const _)

omit [Fintype F] in
theorem indexCodes_cover (e : F ≃ Fin q) :
    letI : Encodable F := Encodable.ofEquiv (Fin q) e
    Covers (indexCodes e) (Index F) := by
  let : Encodable F := Encodable.ofEquiv (Fin q) e
  apply covers_filter (pairCodes_cover (fieldCodes_cover e) (fieldCodes_cover e))
  intro a
  change (encode a != encode (0 : F × F)) = true ↔ a ≠ 0
  rw [bne_iff_ne, ne_eq, encode_inj]

omit [Fintype F] in
theorem distinctCodes_cover (e : F ≃ Fin q) :
    letI : Encodable F := Encodable.ofEquiv (Fin q) e
    Covers (distinctCodes e) (DistinctPair F) := by
  let : Encodable F := Encodable.ofEquiv (Fin q) e
  apply covers_filter (pairCodes_cover (indexCodes_cover e) (indexCodes_cover e))
  intro a
  change ((Nat.pair (encode a.1) (encode a.2)).unpair.1 !=
    (Nat.pair (encode a.1) (encode a.2)).unpair.2) = true ↔ a.1 ≠ a.2
  simp only [Nat.unpair_pair, bne_iff_ne, ne_eq, encode_inj]

theorem drawCodes_cover (e : F ≃ Fin q) (n : ℕ) :
    letI : Encodable F := Encodable.ofEquiv (Fin q) e
    Covers (drawCodes e n) (DrawRow F n) := by
  let : Encodable F := Encodable.ofEquiv (Fin q) e
  unfold drawCodes
  rw [lineCodes_exact]
  exact pairCodes_cover (covers_finiteCodes (Line F n)) (distinctCodes_cover e)

omit [Fintype F] [DecidableEq F] in
theorem leftCodes_computable {A : Type} [Primcodable A] (e : F ≃ Fin q)
    (X : A → List ℕ) (width : A → ℕ → ℕ) (hX : Computable X) (hW : Computable₂ width) :
    Computable fun p => canonicalCodes (depCodes (X p) (fun z => drawCodes e (width p z + 1))) := by
  have hStep : Computable₂ fun p z => pairWith z (drawCodes e (width p z + 1)) :=
    (pairWith_rec.to_comp.comp Computable.snd
      ((drawCodes_rec e).to_comp.comp (Primrec.succ.to_comp.comp hW))).to₂
  have hList := ComputableListMap.list_map X
    (fun p z => pairWith z (drawCodes e (width p z + 1))) 0 hX hStep
  exact canonicalCodes_rec.to_comp.comp (Primrec.list_flatten.to_comp.comp hList)

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Primcodable Γ] [Primcodable Λ] [Fintype Γ] [Fintype Λ]

def tapeLeftCodes (e : F ≃ Fin q) (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ)
    (C : RatCode) (u : List Γ) : List ℕ :=
  canonicalCodes (depCodes (tupleCodes (tapeRows n k hk M u) (copies n k hk M C u))
    (fun z => drawCodes e (tupleWidth n k hk M (u, z) + 1)))

def tapeRightCodes (e : F ≃ Fin q) (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ)
    (C : RatCode) (u : List Γ) : List ℕ :=
  let r := copies n k hk M C u
  canonicalCodes (pairCodes (tupleCodes (tapeVars n k hk M u) r) (drawCodes e r))

omit [Fintype F] [DecidableEq F] in
theorem tapeLeftCodes_computable (e : F ≃ Fin q) (n k : ℕ) (hk : 0 < k)
    (M : TM0.Machine Γ Λ) (C : RatCode) : Computable (tapeLeftCodes e n k hk M C) :=
  leftCodes_computable e _ _
    (tupleCodes_rec.to_comp.comp (tapeRows_computable n k hk M) (copies_computable n k hk M C))
    (tupleWidth_computable n k hk M)

omit [Fintype F] [DecidableEq F] in
theorem tapeRightCodes_computable (e : F ≃ Fin q) (n k : ℕ) (hk : 0 < k)
    (M : TM0.Machine Γ Λ) (C : RatCode) : Computable (tapeRightCodes e n k hk M C) := by
  have hr := copies_computable n k hk M C
  exact canonicalCodes_rec.to_comp.comp (pairCodes_rec.to_comp.comp
    (tupleCodes_rec.to_comp.comp (tapeVars_computable n k hk M) hr)
    ((drawCodes_rec e).to_comp.comp hr))

set_option maxSynthPendingDepth 45 in
set_option synthInstance.maxSize 680 in
theorem tapeRightCodes_exact (e : F ≃ Fin q) (n k : ℕ) (hk : 0 < k)
    (M : TM0.Machine Γ Λ) (C : RatCode) (u : List Γ) :
    letI : Encodable F := Encodable.ofEquiv (Fin q) e
    let c := checks n k hk (EJPrecisionBounds.bounds n) M u
    let V := MatrixMachineBase.Variable (n + 1) (MatrixMachineBase.signedRelators (n + 1) c M u)
    let r := copies n k hk M C u
    tapeRightCodes e n k hk M C u = finiteCodes (A := RightRow (Fin r → V) F r) := by
  let : Encodable F := Encodable.ofEquiv (Fin q) e
  let c := checks n k hk (EJPrecisionBounds.bounds n) M u
  let V := MatrixMachineBase.Variable (n + 1) (MatrixMachineBase.signedRelators (n + 1) c M u)
  let r := copies n k hk M C u
  have hV : Covers (tapeVars n k hk M u) V := by
    rw [(tapeCodes_exact n k hk M u).2]
    exact covers_finiteCodes V
  exact canonicalCodes_exact (pairCodes_cover (tupleCodes_cover (A := V) hV r)
    (drawCodes_cover e r))

set_option maxSynthPendingDepth 45 in
set_option synthInstance.maxSize 680 in
theorem tapeLeftCodes_exact (e : F ≃ Fin q) (n k : ℕ) (hk : 0 < k)
    (M : TM0.Machine Γ Λ) (C : RatCode) (u : List Γ) :
    letI : Encodable F := Encodable.ofEquiv (Fin q) e
    let c := checks n k hk (EJPrecisionBounds.bounds n) M u
    letI := variableOrder (n + 1) c M u
    let D := MatrixMachineBase.layout (n + 1) c M u
    let r := copies n k hk M C u
    tapeLeftCodes e n k hk M C u =
      finiteCodes (A := LeftRow (F := F) (RepeatedAffineData.data (BaseAffineData.data D) r)) := by
  let : Encodable F := Encodable.ofEquiv (Fin q) e
  let c := checks n k hk (EJPrecisionBounds.bounds n) M u
  let _ := variableOrder (n + 1) c M u
  let D := MatrixMachineBase.layout (n + 1) c M u
  let r := copies n k hk M C u
  let X := MatrixMachineBase.Row (n + 1) (MatrixMachineBase.signedRelators (n + 1) c M u)
  let P := RepeatedAffineData.data (BaseAffineData.data D) r
  have hX : Covers (tapeRows n k hk M u) X := by
    rw [(tapeCodes_exact n k hk M u).1]
    exact covers_finiteCodes X
  apply canonicalCodes_exact
  apply depCodes_cover (B := fun x : Fin r → X => DrawRow F (P.width x + 1))
    (tupleCodes_cover (A := X) hX r)
  intro x
  have hW : tupleWidth n k hk M (u, encode x) = P.width x := tupleWidth_exact n k hk M u r x
  rw [hW]
  exact drawCodes_cover e _

end Papers.LowTotalDegree.BCSHalting.NumericLocalIndices
