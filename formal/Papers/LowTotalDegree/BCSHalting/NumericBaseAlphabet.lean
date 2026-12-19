module

public import Papers.LowTotalDegree.BCSHalting.FiniteWireCodes
public import Papers.LowTotalDegree.BCSHalting.BaseMachineCertificateValidation

/-! Numeric enumeration of the two finite alphabets of the real base game,
in the original wire-code order. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.NumericBaseAlphabet

open Primrec Encodable Turing FiniteWireCodes BaseDynamicAlphabet
open BaseCodeRecognition BaseLayoutNumericConjugacy BaseLayoutNumericTable
open HaltingLinearCompiler BaseSlofstraCompiler MatrixMachineCodeOrder
open BaseMachineCertificateValidation

def keyCodes (A : Inputs) : List ℕ := A.2.map Prod.fst

def positionCodes (A : Inputs) (extra : ℕ) : List ℕ :=
  depCodes (keyCodes A) fun i =>
    pairCodes [0, 1] (List.range ((wordAt A.2 i).length + extra))

def varCodes (A : Inputs) : List ℕ :=
  let l := A.1
  taggedCodes l (taggedCodes l (taggedCodes (pairCodes l l)
    (taggedCodes [0] (taggedCodes [0, 1] (taggedCodes l
      (taggedCodes (positionCodes A 1) (taggedCodes [0] [0])))))))

def conjCodes (A : Inputs) : List ℕ :=
  taggedCodes A.1 (taggedCodes (pairCodes A.1 [0, 1])
    (taggedCodes (positionCodes A 0) [0]))

def niceCodes (A : Inputs) : List ℕ :=
  let v := varCodes A
  taggedCodes v (taggedCodes v (taggedCodes v (taggedCodes v (taggedCodes [0] (conjCodes A)))))

def variableCodes (A : Inputs) : List ℕ :=
  taggedCodes (niceCodes A) (pairCodes (taggedCodes (varCodes A) (conjCodes A)) (List.range 7))

def rowCodes (A : Inputs) : List ℕ :=
  let v := varCodes A
  let c := conjCodes A
  taggedCodes (taggedCodes (taggedCodes (pairCodes A.1 A.1) [0])
    (taggedCodes v (taggedCodes v c))) (pairCodes (taggedCodes v c) (List.range 6))

theorem keyCodes_rec : Primrec keyCodes :=
  list_map snd (fst.comp snd).to₂

theorem positionCodes_rec (extra : ℕ) : Primrec fun A => positionCodes A extra := by
  have hWord : Primrec fun a : Inputs × ℕ => wordAt a.1.2 a.2 :=
    wordAt_rec.comp (snd.comp fst) snd
  have hLen := nat_add.comp (list_length.comp hWord) (const extra)
  exact depCodes_rec keyCodes_rec ((pairCodes_rec.comp (const [0, 1])
    (list_range.comp hLen)).to₂)

theorem varCodes_rec : Primrec varCodes := by
  have hl : Primrec fun A : Inputs => A.1 := fst
  have hu : Primrec fun _ : Inputs => [0] := const _
  have hb : Primrec fun _ : Inputs => [0, 1] := const _
  exact taggedCodes_rec.comp hl (taggedCodes_rec.comp hl
    (taggedCodes_rec.comp (pairCodes_rec.comp hl hl) (taggedCodes_rec.comp hu
      (taggedCodes_rec.comp hb (taggedCodes_rec.comp hl
        (taggedCodes_rec.comp (positionCodes_rec 1) (taggedCodes_rec.comp hu hu)))))))

theorem conjCodes_rec : Primrec conjCodes :=
  taggedCodes_rec.comp fst (taggedCodes_rec.comp (pairCodes_rec.comp fst (const [0, 1]))
    (taggedCodes_rec.comp (positionCodes_rec 0) (const [0])))

theorem niceCodes_rec : Primrec niceCodes := by
  let v := varCodes_rec
  exact taggedCodes_rec.comp v (taggedCodes_rec.comp v (taggedCodes_rec.comp v
    (taggedCodes_rec.comp v (taggedCodes_rec.comp (const [0]) conjCodes_rec))))

theorem variableCodes_rec : Primrec variableCodes :=
  taggedCodes_rec.comp niceCodes_rec
    (pairCodes_rec.comp (taggedCodes_rec.comp varCodes_rec conjCodes_rec) (const _))

theorem rowCodes_rec : Primrec rowCodes :=
  taggedCodes_rec.comp
    (taggedCodes_rec.comp (taggedCodes_rec.comp (pairCodes_rec.comp fst fst) (const [0]))
      (taggedCodes_rec.comp varCodes_rec (taggedCodes_rec.comp varCodes_rec conjCodes_rec)))
    (pairCodes_rec.comp (taggedCodes_rec.comp varCodes_rec conjCodes_rec) (const _))

private theorem unit_cover : Covers [0] Unit := by
  intro z
  simp only [List.mem_singleton]
  exact ⟨fun hz => ⟨(), hz⟩, fun ⟨_, hz⟩ => hz⟩

private theorem bool_cover : Covers [0, 1] Bool := by
  intro z
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  · rintro ⟨b, rfl⟩
    cases b
    · exact .inl rfl
    · exact .inr rfl

private theorem fin_cover (k : ℕ) : Covers (List.range k) (Fin k) := by
  intro z
  simpa only [List.mem_range, fin, decide_eq_true_eq] using fin_spec k z

section Exact

variable {I K : Type} [Encodable I] [Encodable K] (r : K → List I) (A : Inputs)

theorem positionCodes_cover (e : ℕ) (hk : Covers (keyCodes A) K)
    (hT : ∀ k, wordAt A.2 (encode k) = (r k).map encode) :
    Covers (positionCodes A e) (Σ k : K, Bool × Fin ((r k).length + e)) :=
  depCodes_cover hk fun k => by
    rw [hT k, List.length_map]
    exact pairCodes_cover bool_cover (fin_cover _)

theorem varCodes_cover (hi : Covers A.1 I) (hk : Covers (keyCodes A) K)
    (hT : ∀ k, wordAt A.2 (encode k) = (r k).map encode) :
    Covers (varCodes A) (Var I K r) := by
  have h := taggedCodes_cover hi (taggedCodes_cover hi
    (taggedCodes_cover (pairCodes_cover hi hi)
      (taggedCodes_cover unit_cover (taggedCodes_cover bool_cover (taggedCodes_cover hi
        (taggedCodes_cover (positionCodes_cover r A 1 hk hT)
          (taggedCodes_cover unit_cover unit_cover)))))))
  exact covers_equiv (varCode r) (fun _ => rfl) h

theorem conjCodes_cover (hi : Covers A.1 I) (hk : Covers (keyCodes A) K)
    (hT : ∀ k, wordAt A.2 (encode k) = (r k).map encode) :
    Covers (conjCodes A) (ConjIdx r) :=
  taggedCodes_cover hi (taggedCodes_cover (pairCodes_cover hi bool_cover)
    (taggedCodes_cover (positionCodes_cover r A 0 hk hT) unit_cover))

theorem niceCodes_cover (hv : Covers (varCodes A) (Var I K r))
    (hc : Covers (conjCodes A) (ConjIdx r)) :
    Covers (niceCodes A) (NiceVar (Var I K r) (ConjIdx r)) :=
  covers_equiv (niceCode _ _) (fun _ => rfl)
    (taggedCodes_cover hv (taggedCodes_cover hv (taggedCodes_cover hv
      (taggedCodes_cover hv (taggedCodes_cover unit_cover hc)))))

theorem variableCodes_cover (hv : Covers (varCodes A) (Var I K r))
    (hc : Covers (conjCodes A) (ConjIdx r)) :
    Covers (variableCodes A) (FinalVar (Var I K r) (ConjIdx r)) :=
  covers_equiv (sixCode _ _) (fun _ => rfl)
    (taggedCodes_cover (niceCodes_cover r A hv hc)
      (pairCodes_cover (taggedCodes_cover hv hc) (fin_cover 7)))

theorem rowCodes_cover (hi : Covers A.1 I) (hv : Covers (varCodes A) (Var I K r))
    (hc : Covers (conjCodes A) (ConjIdx r)) :
    Covers (rowCodes A) (FinalRow (Row I) (Var I K r) (ConjIdx r)) :=
  taggedCodes_cover (taggedCodes_cover (taggedCodes_cover (pairCodes_cover hi hi) unit_cover)
    (taggedCodes_cover hv (taggedCodes_cover hv hc)))
    (pairCodes_cover (taggedCodes_cover hv hc) (fin_cover 6))

end Exact

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Primcodable Γ] [Primcodable Λ] [Fintype Γ] [Fintype Λ]

open PrecisionMachineChecks (checks machineOutput)

def tapeRows (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (u : List Γ) : List ℕ :=
  canonicalCodes (rowCodes (input n k hk M u))

def tapeVars (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (u : List Γ) : List ℕ :=
  canonicalCodes (variableCodes (input n k hk M u))

theorem tapeRows_computable (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) :
    Computable (tapeRows n k hk M) :=
  (canonicalCodes_rec.comp rowCodes_rec).to_comp.comp (input_computable n k hk M)

theorem tapeVars_computable (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) :
    Computable (tapeVars n k hk M) :=
  (canonicalCodes_rec.comp variableCodes_rec).to_comp.comp (input_computable n k hk M)

private theorem tapeKeys_cover (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (u : List Γ) :
    Covers (keyCodes (input n k hk M u))
      (Key (machineOutput n k hk (EJPrecisionBounds.bounds n) M u).1.length) := by
  intro z
  rw [← keys_correct n k hk M u z]
  change z ∈ (machineTable n k hk M u).map Prod.fst ↔ _
  change _ ↔ ((machineTable n k hk M u).lookup z).isSome = true
  rw [List.mem_map, List.lookup_isSome_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, by simp⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨a, ha, (beq_iff_eq.mp h).symm⟩

set_option maxSynthPendingDepth 45 in
theorem tapeCodes_exact (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (u : List Γ) :
    let r := MatrixMachineBase.signedRelators (n + 1)
      (checks n k hk (EJPrecisionBounds.bounds n) M u) M u
    tapeRows n k hk M u = finiteCodes (A := MatrixMachineBase.Row (n + 1) r) ∧
      tapeVars n k hk M u = finiteCodes (A := MatrixMachineBase.Variable (n + 1) r) := by
  let r := MatrixMachineBase.signedRelators (n + 1)
    (checks n k hk (EJPrecisionBounds.bounds n) M u) M u
  let A := input n k hk M u
  have hi : Covers A.1 (PrecisionSignedCompiler.Alphabet n) :=
    covers_finiteCodes (PrecisionSignedCompiler.Alphabet n)
  have hk' := tapeKeys_cover n k hk M u
  have hT := machineTable_exact n k hk M u
  have hv := varCodes_cover r A hi hk' hT
  have hc := conjCodes_cover r A hi hk' hT
  exact ⟨canonicalCodes_exact (rowCodes_cover r A hi hv hc),
    canonicalCodes_exact (variableCodes_cover r A hv hc)⟩

end Papers.LowTotalDegree.BCSHalting.NumericBaseAlphabet
