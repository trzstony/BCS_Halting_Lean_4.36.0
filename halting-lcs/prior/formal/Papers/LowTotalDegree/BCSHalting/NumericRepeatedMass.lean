module

public import Papers.LowTotalDegree.BCSHalting.NumericBaseMass
public import Papers.LowTotalDegree.BCSHalting.NumericRepeatedLayout
public import Papers.LowTotalDegree.BCSHalting.VerifierWireFormat
public import Papers.LowTotalDegree.BCSHalting.RationalLocalRows

/-! Finite exact rational products and sums on numeric wire labels. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.NumericRepeatedMass

open Primrec Encodable Turing
open PrimitiveGaussianCodes PrimitiveGaussianRecursion
open NumericBaseMass NumericRepeatedLayout
open NumericBaseAlphabet FiniteWireTupleCodes BaseCodeRecognition FiniteWireCodes
open PrecisionMachineChecks (checks)
open MatrixMachineVerifier
open scoped BigOperators

def prodCode (L : List RatCode) : RatCode := L.foldr mulCode oneCode
def sumCode (L : List RatCode) : RatCode := L.foldr addCode zeroCode

theorem prodCode_rec : Primrec prodCode :=
  list_foldr .id (const oneCode) ((mulCode_rec.comp fst snd).comp snd).to₂

theorem sumCode_rec : Primrec sumCode :=
  list_foldr .id (const zeroCode) ((addCode_rec.comp fst snd).comp snd).to₂

theorem prodCode_value (L : List RatCode) : ratValue (prodCode L) = (L.map ratValue).prod := by
  induction L with
  | nil => exact ratValue_one
  | cons a L ih =>
    change ratValue (mulCode a (prodCode L)) = ratValue a * (L.map ratValue).prod
    rw [ratValue_mul, ih]

theorem sumCode_value (L : List RatCode) : ratValue (sumCode L) = (L.map ratValue).sum := by
  induction L with
  | nil => exact ratValue_zero
  | cons a L ih =>
    change ratValue (addCode a (sumCode L)) = ratValue a + (L.map ratValue).sum
    rw [ratValue_add, ih]

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Primcodable Γ] [Primcodable Λ] [Fintype Γ] [Fintype Λ]

def joint (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (p : List Γ × ℕ × ℕ) : RatCode :=
  prodCode ((List.range (tupleEntries p.2.1).length).map fun i =>
    baseMass n k hk M (p.1, (tupleEntries p.2.1).getD i 0, (tupleEntries p.2.2).getD i 0))

theorem joint_computable (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) :
    Computable (joint n k hk M) := by
  let A := List Γ × ℕ × ℕ
  have hL : Computable (fun p : A => tupleEntries p.2.1) :=
    tupleEntries_rec.to_comp.comp (Computable.fst.comp Computable.snd)
  have hR : Computable (fun p : A => tupleEntries p.2.2) :=
    tupleEntries_rec.to_comp.comp (Computable.snd.comp Computable.snd)
  have hStep : Computable₂ (fun (p : A) i => baseMass n k hk M
      (p.1, (tupleEntries p.2.1).getD i 0, (tupleEntries p.2.2).getD i 0)) :=
    ((baseMass_computable n k hk M).comp ((Computable.fst.comp Computable.fst).pair
      (((list_getD 0).to_comp.comp (hL.comp Computable.fst) Computable.snd).pair
        ((list_getD 0).to_comp.comp (hR.comp Computable.fst) Computable.snd)))).to₂
  exact prodCode_rec.to_comp.comp
    (ComputableListMap.range_map _ _ (Computable.list_length.comp hL) hStep)

private theorem range_map_two {A : Type} {r : ℕ} (a b : Fin r → ℕ) (f : ℕ → ℕ → A) :
    (List.range r).map (fun i => f ((List.ofFn a).getD i 0) ((List.ofFn b).getD i 0)) =
      List.ofFn (fun i => f (a i) (b i)) := by
  apply List.ext_getElem
  · simp
  · intro i hL hR
    have hi : i < r := by simpa using hR
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ (by simpa using hi)]
    simp only [List.getElem_ofFn]

private theorem mass_decEq_irrel {X Y : Type} [Fintype X] (h₁ h₂ : DecidableEq Y)
    (D : BaseGame.Layout X Y) (x : X) (y : Y) :
    @BaseGame.mass X Y _ h₁ D x y = @BaseGame.mass X Y _ h₂ D x y := by
  rw [Subsingleton.elim h₁ h₂]

set_option maxSynthPendingDepth 45 in
set_option synthInstance.maxSize 700 in
theorem joint_exact (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (u : List Γ) (r : ℕ)
    (xs : Fin r → MatrixMachineBase.Row (n + 1) (MatrixMachineBase.signedRelators (n + 1)
      (checks n k hk (EJPrecisionBounds.bounds n) M u) M u))
    (ys : Fin r → MatrixMachineBase.Variable (n + 1) (MatrixMachineBase.signedRelators (n + 1)
      (checks n k hk (EJPrecisionBounds.bounds n) M u) M u)) :
    let c := checks n k hk (EJPrecisionBounds.bounds n) M u
    letI := variableOrder (n + 1) c M u
    ratValue (joint n k hk M (u, encode xs, encode ys)) =
      (RepeatedAffineData.data (BaseAffineData.data (MatrixMachineBase.layout (n + 1) c M u))
        r).weight xs ys := by
  let c := checks n k hk (EJPrecisionBounds.bounds n) M u
  let _ := variableOrder (n + 1) c M u
  let D := MatrixMachineBase.layout (n + 1) c M u
  change ratValue (joint n k hk M (u, encode xs, encode ys)) =
    ∏ i, (BaseAffineData.data D).weight (xs i) (ys i)
  unfold joint
  simp only [tupleEntries_exact, List.length_ofFn]
  have h := range_map_two (fun i => encode (xs i)) (fun i => encode (ys i))
    (fun a b => baseMass n k hk M (u, a, b))
  rw [h, prodCode_value, List.map_ofFn, List.prod_ofFn]
  apply Finset.prod_congr rfl
  intro i _
  exact (baseMass_exact n k hk M u (xs i) (ys i)).1.trans (mass_decEq_irrel _ _ D _ _)

def questionTuples (alphabet : List ℕ) (r : ℕ) : List ℕ :=
  canonicalCodes (tupleCodes alphabet r)

theorem questionTuples_rec : Primrec₂ questionTuples :=
  (canonicalCodes_rec.comp (tupleCodes_rec.comp fst snd)).to₂

theorem questionTuples_eq {A : Type} [Fintype A] [Encodable A] (L : List ℕ)
    (h : Covers L A) (r : ℕ) :
    questionTuples L r = finiteCodes (A := Fin r → A) :=
  canonicalCodes_exact (tupleCodes_cover h r)

def leftMarg (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ)
    (p : List Γ × ℕ × ℕ) : RatCode :=
  sumCode ((questionTuples (tapeVars n k hk M p.1) p.2.1).map fun i =>
    joint n k hk M (p.1, p.2.2, i))

def rightMarg (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ)
    (p : List Γ × ℕ × ℕ) : RatCode :=
  sumCode ((questionTuples (tapeRows n k hk M p.1) p.2.1).map fun i =>
    joint n k hk M (p.1, i, p.2.2))

theorem leftMarg_computable (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) :
    Computable (leftMarg n k hk M) := by
  let A := List Γ × ℕ × ℕ
  have hTape : Computable (fun p : A => p.1) := Computable.fst
  have hR : Computable (fun p : A => p.2.1) := Computable.fst.comp Computable.snd
  have hWord : Computable (fun p : A => p.2.2) := Computable.snd.comp Computable.snd
  have hQ := questionTuples_rec.to_comp.comp ((tapeVars_computable n k hk M).comp hTape) hR
  have hJ : Computable₂ (fun (p : A) j => joint n k hk M (p.1, p.2.2, j)) :=
    ((joint_computable n k hk M).comp ((hTape.comp Computable.fst).pair
      ((hWord.comp Computable.fst).pair Computable.snd))).to₂
  exact sumCode_rec.to_comp.comp (ComputableListMap.list_map _ _ 0 hQ hJ)

theorem rightMarg_computable (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) :
    Computable (rightMarg n k hk M) := by
  let A := List Γ × ℕ × ℕ
  have hTape : Computable (fun p : A => p.1) := Computable.fst
  have hR : Computable (fun p : A => p.2.1) := Computable.fst.comp Computable.snd
  have hWord : Computable (fun p : A => p.2.2) := Computable.snd.comp Computable.snd
  have hQ := questionTuples_rec.to_comp.comp ((tapeRows_computable n k hk M).comp hTape) hR
  have hJ : Computable₂ (fun (p : A) j => joint n k hk M (p.1, j, p.2.2)) :=
    ((joint_computable n k hk M).comp ((hTape.comp Computable.fst).pair
      (Computable.snd.pair (hWord.comp Computable.fst)))).to₂
  exact sumCode_rec.to_comp.comp (ComputableListMap.list_map _ _ 0 hQ hJ)

private theorem sum_finiteCodes {A : Type} [Fintype A] [Encodable A] (f : ℕ → RatCode) :
    ratValue (sumCode ((finiteCodes (A := A)).map f)) =
      ∑ x : A, ratValue (f (encode x)) := by
  rw [sumCode_value, finiteCodes, List.map_map, List.map_map]
  exact VerifierWireFormat.sum_sortedUniv _

set_option maxSynthPendingDepth 45 in
set_option synthInstance.maxSize 700 in
theorem leftMarg_exact (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (u : List Γ) (r : ℕ)
    (xs : Fin r → MatrixMachineBase.Row (n + 1) (MatrixMachineBase.signedRelators (n + 1)
      (checks n k hk (EJPrecisionBounds.bounds n) M u) M u)) :
    let c := checks n k hk (EJPrecisionBounds.bounds n) M u
    letI := variableOrder (n + 1) c M u
    ratValue (leftMarg n k hk M (u, r, encode xs)) =
      RationalLocalRows.xMass
        (RepeatedAffineData.data (BaseAffineData.data (MatrixMachineBase.layout (n + 1)
          c M u)) r) xs := by
  let c := checks n k hk (EJPrecisionBounds.bounds n) M u
  let _ := variableOrder (n + 1) c M u
  let Y := MatrixMachineBase.Variable (n + 1) (MatrixMachineBase.signedRelators (n + 1) c M u)
  let D := MatrixMachineBase.layout (n + 1) c M u
  have h : Covers (tapeVars n k hk M u) Y := by
    rw [(tapeCodes_exact n k hk M u).2]
    exact covers_finiteCodes Y
  change ratValue (sumCode ((questionTuples (tapeVars n k hk M u) r).map
    (fun i => joint n k hk M (u, encode xs, i)))) =
        ∑ ys : Fin r → Y, (RepeatedAffineData.data (BaseAffineData.data D) r).weight xs ys
  rw [questionTuples_eq _ h, sum_finiteCodes]
  exact Finset.sum_congr rfl (fun ys _ => joint_exact n k hk M u r xs ys)

set_option maxSynthPendingDepth 45 in
set_option synthInstance.maxSize 700 in
theorem rightMarg_exact (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (u : List Γ) (r : ℕ)
    (ys : Fin r → MatrixMachineBase.Variable (n + 1) (MatrixMachineBase.signedRelators (n + 1)
      (checks n k hk (EJPrecisionBounds.bounds n) M u) M u)) :
    let c := checks n k hk (EJPrecisionBounds.bounds n) M u
    letI := variableOrder (n + 1) c M u
    ratValue (rightMarg n k hk M (u, r, encode ys)) =
      RationalLocalRows.yMass
        (RepeatedAffineData.data (BaseAffineData.data (MatrixMachineBase.layout (n + 1)
          c M u)) r) ys := by
  let c := checks n k hk (EJPrecisionBounds.bounds n) M u
  let _ := variableOrder (n + 1) c M u
  let X := MatrixMachineBase.Row (n + 1) (MatrixMachineBase.signedRelators (n + 1) c M u)
  let D := MatrixMachineBase.layout (n + 1) c M u
  have h : Covers (tapeRows n k hk M u) X := by
    rw [(tapeCodes_exact n k hk M u).1]
    exact covers_finiteCodes X
  change ratValue (sumCode ((questionTuples (tapeRows n k hk M u) r).map
    (fun i => joint n k hk M (u, i, encode ys)))) =
        ∑ xs : Fin r → X, (RepeatedAffineData.data (BaseAffineData.data D) r).weight xs ys
  rw [questionTuples_eq _ h, sum_finiteCodes]
  exact Finset.sum_congr rfl (fun xs _ => joint_exact n k hk M u r xs ys)

end Papers.LowTotalDegree.BCSHalting.NumericRepeatedMass
