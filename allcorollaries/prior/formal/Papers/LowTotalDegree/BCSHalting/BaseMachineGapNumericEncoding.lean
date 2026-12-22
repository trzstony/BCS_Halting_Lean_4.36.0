module

public import Papers.LowTotalDegree.BCSHalting.BaseMachineDepthExact
public import Papers.LowTotalDegree.BCSHalting.BaseLayoutCountArithmetic
public import Papers.LowTotalDegree.BCSHalting.BaseLayoutIncidenceArithmetic
public import Papers.LowTotalDegree.BCSHalting.BaseGapRationalCode
public import Papers.LowTotalDegree.BCSHalting.MatrixMachineGap
import Mathlib.Tactic

/-! The positive rational base gap computed directly from the tape.
The API emits natural codes so the function is stated in the same
recursion-theoretic computability model as the presentation compiler. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.BaseMachineGapNumeric

open Turing Primrec
open BaseMachineCertificateDepth BaseMachineDepthExact BaseLayoutCountArithmetic
open BaseGapRationalCode PrimitiveGaussianCodes
open HaltingCompiledGapOrdered BaseSolutionPresentationOrdered
open MatrixMachineWitness (machineRelators markedWord)
open PrecisionMachineChecks (checks machineOutput)
open scoped BigOperators

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Primcodable Γ] [Primcodable Λ] [Fintype Γ] [Fintype Λ]

def dimensions {I : Type} (N : ℕ) (r : List (List I)) : ℕ × ℕ × ℕ :=
  let L := (r.map List.length).sum
  let V := sourceVars N r.length L
  let C := sourceConj N L
  let X := finalRows N V C
  (X, finalVars V C, 7 * X - 4)

theorem dimensions_rec {I : Type} [Primcodable I] (N : ℕ) :
    Primrec (dimensions (I := I) N) := by
  have hL : Primrec fun r : List (List I) => (r.map List.length).sum :=
    list_sum (list_map .id (list_length.comp snd).to₂)
  have hv : Primrec fun r : List (List I) => sourceVars N r.length (r.map List.length).sum :=
    nat_add.comp (const _) (nat_mul.comp (const 2) (nat_add.comp hL list_length))
  have hc : Primrec fun r : List (List I) => sourceConj N (r.map List.length).sum :=
    nat_add.comp (nat_add.comp (const _) (nat_mul.comp (const 2) hL)) (const 1)
  have hvc := nat_add.comp hv hc
  have hX : Primrec fun r : List (List I) =>
      finalRows N (sourceVars N r.length (r.map List.length).sum)
        (sourceConj N (r.map List.length).sum) :=
    nat_add.comp (nat_add.comp (nat_add.comp (const _) (nat_mul.comp (const 2) hv)) hc)
      (nat_mul.comp (const 6) hvc)
  have hV := nat_add.comp (nat_add.comp
    (nat_add.comp (nat_mul.comp (const 4) hv) (const 1)) hc) (nat_mul.comp (const 7) hvc)
  exact hX.pair (hV.pair (nat_sub.comp (nat_mul.comp (const 7) hX) (const 4)))

def numericGap (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (u : List Γ) : RatCode :=
  let d := PrecisionSignedCompiler.signed n k hk M u
  let N := Fintype.card (PrecisionSignedCompiler.Alphabet n)
  let c := dimensions N d.1
  encodeGap d.2 (traceDepth n k hk M u, c)

theorem numericGap_computable (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) :
    Computable (numericGap n k hk M) := by
  have h := PrecisionSignedCompiler.signed_computable n k hk M
  have hdim := (dimensions_rec (Fintype.card (PrecisionSignedCompiler.Alphabet n))).to_comp.comp
    (Computable.fst.comp h)
  exact encodeGap_rec.to_comp.comp (Computable.snd.comp h)
    ((traceDepth_computable n k hk M).pair hdim)

private theorem length_ofFn_sum {I : Type} {m : ℕ} (f : Fin m → List I) :
    ((List.ofFn f).map List.length).sum = ∑ i, (f i).length := by
  induction m with
  | zero => simp
  | succ m ih => simp only [List.ofFn_succ, List.map_cons, List.sum_cons, Fin.sum_univ_succ, ih]

set_option maxSynthPendingDepth 48 in
set_option synthInstance.maxSize 550 in
theorem signed_metadata (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (u : List Γ) :
    let R := machineRelators (n + 1) (checks n k hk (EJPrecisionBounds.bounds n) M u) M u
    let W := markedWord (n + 1)
    let L := (PrecisionSignedCompiler.signed n k hk M u).1
    L.length = Fintype.card ((PrecisionMachineChecks.CheckIndex n k hk
      (EJPrecisionBounds.bounds n) M u ⊕ Fin 4) ⊕ Unit) ∧
      (L.map List.length).sum = ∑ i, (involutory R W i).length := by
  rw [(PrecisionSignedCompiler.signed_exact n k hk M u).1]
  constructor
  · simp [Fintype.card_sum]
  · simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, length_ofFn_sum, Fintype.sum_sum_type, Fintype.sum_unique]
    rfl

section ExactCounts

variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
    (R : K → HaltingGroupWitness.Word I) (W : HaltingGroupWitness.Word I)

abbrev alphabetCard := Fintype.card (HaltingGroupWitness.Letter I)

private abbrev varCard := Fintype.card (IV R W)

private abbrev conjCard := Fintype.card (IC R W)

private abbrev rowCard := finalRows (alphabetCard (I := I)) (varCard R W) (conjCard R W)

set_option maxSynthPendingDepth 45 in
omit [DecidableEq I] [DecidableEq K] in
private theorem dimensions_exact (L : List (List (HaltingGroupWitness.Letter I)))
    (hLen : L.length = Fintype.card (K ⊕ Unit))
    (hSum : (L.map List.length).sum = ∑ i, (involutory R W i).length) :
    dimensions (alphabetCard (I := I)) L =
      (rowCard R W, finalVars (varCard R W) (conjCard R W), 7 * rowCard R W - 4) := by
  unfold dimensions
  dsimp only
  rw [hLen, hSum, ← card_var (involutory R W), ← card_conj (involutory R W)]

variable [Encodable I] [Encodable K]

set_option maxSynthPendingDepth 48 in
set_option synthInstance.maxSize 650 in
-- Work over an arbitrary presentation so all dependent cardinalities stay small.
private theorem value_formula (d : RatCode) :
    let X := rowCard R W
    let V := finalVars (varCard R W) (conjCard R W)
    let dep := (compiledCertificates R W).depth
    ratValue (encodeGap d (dep, X, V, 7 * X - 4)) = computedGap R W (ratValue d) := by
  let r := involutory R W
  let D := compiled R W
  let X := rowCard R W
  let V := finalVars (varCard R W) (conjCard R W)
  let dep := (compiledCertificates R W).depth
  have hX : 0 < X := by unfold X rowCard finalRows; positivity
  have hV : 0 < V := by unfold V finalVars; positivity
  have hdep : 0 < dep := (compiledCertificates R W).depth_pos
  have hRows : Fintype.card (BaseLayoutWidthArithmetic.rows r) = X := card_finalRows r
  have hVars : Fintype.card (CV R W) = V := card_finalVars r
  have hChecks : Fintype.card (BaseStrategyApproximationOrdered.Check D) = 7 * X - 4 := by
    change Fintype.card (BaseStrategyApproximationOrdered.Check
      (BaseLayoutWidthArithmetic.layout r (HaltingGroupWitness.j I))) = 7 * X - 4
    rw [card_check_eq, hRows]
  have hI : BaseGameGapOrdered.incidenceMin D = ((3 : ℚ) * X)⁻¹ := by
    change BaseGameGapOrdered.incidenceMin
      (BaseLayoutWidthArithmetic.layout r (HaltingGroupWitness.j I)) = _
    rw [BaseLayoutIncidenceArithmetic.incidenceMin_eq, hRows]
  have hL : BaseStrategyApproximationOrdered.maxLen D = 4 :=
    BaseLayoutWidthArithmetic.maxLen_eq_four r (HaltingGroupWitness.j I)
  change ratValue (encodeGap d (dep, X, V, 7 * X - 4)) = computedGap R W (ratValue d)
  rw [encodeGap_value _ _ hdep hX hV]
  change BaseGapArithmetic.rationalGap ((3 * X : ℚ)⁻¹)
      (min (ratValue d) (1 / 4) / dep) (3 * (V : ℚ) + (7 * X - 4 : ℕ) * 4 ^ 2) 4 = _
  change _ = BaseGameGapOrdered.baseGap D
    (certifiedTolerance _ (ordered R W) (compiledCertificates R W) (ratValue d))
  rw [BaseGameGapOrdered.baseGap, BaseGameGapOrdered.countA, hI, hL, hVars, hChecks,
    certifiedTolerance]
  push_cast
  rfl

set_option maxSynthPendingDepth 48 in
set_option synthInstance.maxSize 650 in
theorem value_from_list (L : List (List (HaltingGroupWitness.Letter I)))
    (dep : ℕ) (d : RatCode) (dval : ℚ)
    (hLen : L.length = Fintype.card (K ⊕ Unit))
    (hSum : (L.map List.length).sum = ∑ i, (involutory R W i).length)
    (hDepth : dep = (compiledCertificates R W).depth) (hValue : ratValue d = dval) :
    ratValue (encodeGap d (dep, dimensions (alphabetCard (I := I)) L)) =
      computedGap R W dval := by
  rw [hDepth, dimensions_exact R W L hLen hSum, ← hValue]
  exact value_formula R W d

end ExactCounts

end Papers.LowTotalDegree.BCSHalting.BaseMachineGapNumeric
