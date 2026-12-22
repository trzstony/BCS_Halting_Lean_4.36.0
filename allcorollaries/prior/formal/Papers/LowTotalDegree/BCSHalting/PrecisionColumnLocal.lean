module
public import Papers.LowTotalDegree.BCSHalting.PrecisionCanonicalCenterRoots
public import Papers.LowTotalDegree.BCSHalting.BlockPolarDefect
public import Papers.LowTotalDegree.BCSHalting.LocalizeSuprema
import Mathlib.Tactic

/-! The actual compiler's growing list of tested first-column stabilizer
words admits a single local SOS slack on each block. The average pays
once per word, independently of the number and ranks of the blocks. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionColumnLocal

open Matrix Finset MatrixMachineWitness MatrixGroupGeneration MatrixSOSKazhdanInputs
open PrecisionFiniteCompiler PrecisionCompiledConsequences PrecisionTripleBudget
open MatrixRationalSOSSearch PrecisionPOneWords PrecisionTransvectionLists
open PrecisionCanonicalCenterWalk
open PrecisionGateLists MatrixSOSEffectiveCertificate PrimitiveGaussianCodes
open PrecisionCanonicalGenerators PrecisionLocalTests
open UniformWordProjections UniformWordMatrix BlockDiagonalEnergy BlockPolarDefect
open BaseNormalClosureCertificate BaseRestrictionGap SlofstraSixRows
open CornerWordLocalEnvelope LocalizeSuprema
open FourRelatorCompiler (Generator)
open HaltingGroupWitness (Word value value_append value_wordInverse)
open scoped BigOperators Matrix.Norms.Frobenius ComplexOrder

variable {m Y : Type} [Fintype m] [DecidableEq m] [Fintype Y]
local notation "M" => Matrix m m ℂ

structure Test (Q : M) where
  val : M
  left : Q * val = val
  right : val * Q = val
  gram : (Q - valᴴ * val).PosSemidef
  cogram : (Q - val * valᴴ).PosSemidef

def Test.zero {Q : M} (h : Q.PosSemidef) : Test Q :=
  ⟨0, mul_zero _, zero_mul _, by simpa using h, by simpa using h⟩

theorem Test.ambient {Q : M} (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) (x : Test Q) :
    (1 - x.valᴴ * x.val).PosSemidef ∧ (1 - x.val * x.valᴴ).PosSemidef := by
  have hp := Matrix.posSemidef_conjTranspose_mul_self (1 - Q)
  have he : (1 - Q)ᴴ * (1 - Q) = 1 - Q := by
    simp [conjTranspose_sub, hQ.eq, sub_mul, mul_sub, hQQ]
  rw [he] at hp
  constructor
  · convert hp.add x.gram using 1; abel
  · convert hp.add x.cogram using 1; abel

def oneMeasured {n : ℕ} (U : Letter (n + 1) → unitary M)
    (s : Word (POneLetter (n + 1))) : unitary M :=
  measured n U (canonicalP (n + 1) (pOneInP s))

def fixedMeasured {n : ℕ} (U : Letter (n + 1) → unitary M)
    (j : Fin (pOneGenerators (n + 1)).length) : unitary M :=
  value U (relabel (pOneLabel (n + 1)) ((pOneGenerators (n + 1)).get j))

private theorem bridge_scalar {a b c e ε : ℝ}
    (h₁ : |a - b| ≤ 8 * e) (h₂ : e ≤ ε) (h₃ : b ≤ c + ε) : a ≤ c + 9 * ε := by
  linarith only [(abs_le.mp h₁).2, h₂, h₃]

set_option maxHeartbeats 1000000 in
-- Relate the two word alphabets without unfolding the dependent compiler certificates.
theorem bridge_measured {n k : ℕ} {hk : 0 < k} {s : Setup n} {h : Bounds n}
    (U : Letter (n + 1) → unitary M) (hU : Passes hk s h U)
    (r : Word (POneLetter (n + 1))) (hr : r ∈ s.pOne)
    (hrB : bridgePOne (n + 1) r ∈ s.directChecks)
    (X : M) (hX₁ : (1 - Xᴴ * X).PosSemidef) (hX₂ : (1 - X * Xᴴ).PosSemidef) :
    ‖derivative (oneMeasured U r : M) X‖ ^ 2 ≤
      (ratValue h.Cₚ₁ : ℝ) * (∑ j, ‖derivative (fixedMeasured U j : M) X‖ ^ 2) +
        9 * (PrecisionListBudget.slack k (count s) : ℝ) := by
  let W := value U (relabel (pOneLabel (n + 1)) r)
  let V := oneMeasured U r
  have hrOut : bridgePOne (n + 1) r ∈ (output hk s h).1 := List.mem_append_left _ hrB
  have hb := hU (bridgePOne (n + 1) r) hrOut
  rw [bridgePOne, value_append, value_wordInverse] at hb
  change hsDistance (W * V⁻¹) 1 ≤ _ at hb
  rw [hs_mul_inv_one] at hb
  have hε : hsDistance W V ≤ (PrecisionListBudget.slack k (count s) : ℝ) :=
    hb.trans (Rat.cast_le.mpr (output_le_slack hk s h))
  have hop := commutator_squared_perturbation V W X hX₁ hX₂
  rw [hsDistance_symm] at hop
  have hp := pOne_bound hk s h U hU X hX₁ hX₂ r hr
  have hn (Q : unitary M) : ‖derivative (Q : M) X‖ = commutatorNorm Q X :=
    norm_derivative (Q : M) X
  simp only [hn] at hop ⊢
  change commutatorNorm W X ^ 2 ≤
    (ratValue h.Cₚ₁ : ℝ) * (∑ j, commutatorNorm (fixedMeasured U j) X ^ 2) + _ at hp
  exact bridge_scalar hop hε hp

def localErr {n : ℕ} (U : Letter (n + 1) → unitary M) (C : ℝ)
    (r : Word (POneLetter (n + 1))) (X : M) : ℝ :=
  ‖derivative (oneMeasured U r : M) X‖ ^ 2 -
    C * (∑ j, ‖derivative (fixedMeasured U j : M) X‖ ^ 2)

private theorem signed_error_bound {n k : ℕ} {hk : 0 < k} {s : Setup n} {h : Bounds n}
    (U : Letter (n + 1) → unitary M) (hU : Passes hk s h U)
    (hb : ∀ r ∈ s.pOne, bridgePOne (n + 1) r ∈ s.directChecks)
    {q : Y → M} (hq : Partition q)
    (r : Y → Fin s.pOne.length) (X : ∀ y, Test (q y)) :
    (∑ y, localErr U (ratValue h.Cₚ₁) (s.pOne.get (r y)) (X y).val) ≤ 9 / (k : ℝ) := by
  have H := arbitrary_corner_words hq
    (fun t : Fin s.pOne.length => (oneMeasured U (s.pOne.get t) : M))
    (fun j => (fixedMeasured U j : M)) (ratValue h.Cₚ₁ : ℝ)
    (9 * (PrecisionListBudget.slack k (count s) : ℝ))
    (fun t x h₁ h₂ => bridge_measured U hU _ (List.get_mem ..)
      (hb _ (List.get_mem ..)) x h₁ h₂) r (fun y => (X y).val)
    (fun y => (X y).left) (fun y => (X y).right) (fun y => (X y).gram) (fun y => (X y).cogram)
  have hcount : s.pOne.length ≤ count s := by unfold count; omega
  have hslack := PrecisionWorstWords.slack_word_count_bound k (count s) s.pOne.length hk hcount
  rw [Fintype.card_fin] at H
  simp only [localErr, sum_sub_distrib, ← mul_sum, Finset.sum_comm (s := univ) (t := univ)
    (f := fun (y : Y) j => ‖derivative (fixedMeasured U j : M) (X y).val‖ ^ 2)]
  apply (sub_le_iff_le_add).2
  refine H.trans ?_
  rw [add_comm (9 / (k : ℝ))]
  apply add_le_add_right
  simpa only [div_eq_mul_inv, one_mul, mul_left_comm (s.pOne.length : ℝ) 9] using
    mul_le_mul_of_nonneg_left hslack (by norm_num : (0 : ℝ) ≤ 9)

theorem exists_local_slack [Nonempty m] {n k : ℕ} {hk : 0 < k} {s : Setup n} {h : Bounds n}
    (U : Letter (n + 1) → unitary M) (hU : Passes hk s h U)
    (hB : ∀ r ∈ s.pOne, bridgePOne (n + 1) r ∈ s.directChecks)
    (hnil : s.pOne ≠ []) {q : Y → M} (hq : Partition q)
    (hpos : ∀ y, 0 < mass (q y)) :
    ∃ ρ : Y → ℝ, (∀ y, 0 ≤ ρ y) ∧ (∑ y, mass (q y) * ρ y) ≤ 9 / (k : ℝ) ∧
      ∀ y r, r ∈ s.pOne → ∀ X : Test (q y),
        localErr U (ratValue h.Cₚ₁) r X.val ≤ mass (q y) * ρ y := by
  let V (y : Y) := Fin s.pOne.length × Test (q y)
  let z (y : Y) : V y := (⟨0, List.length_pos_iff.mpr hnil⟩, Test.zero (hq.pos y))
  let (y : Y) : Nonempty (V y) := ⟨z y⟩
  let E (y : Y) (v : V y) : ℝ := localErr U (ratValue h.Cₚ₁) (s.pOne.get v.1) v.2.val
  have hz (y : Y) : E y (z y) = 0 := by simp [E, z, Test.zero, localErr]
  have hbound (x : ∀ y, V y) : (∑ y, E y (x y)) ≤ 9 / (k : ℝ) :=
    signed_error_bound U hU hB hq (fun y => (x y).1) (fun y => (x y).2)
  have hbd (y : Y) : BddAbove (Set.range (E y)) :=
    bounded_from_global V E z hz _ hbound y
  let e (y : Y) := sSup (Set.range (E y))
  have he (y : Y) : 0 ≤ e y := (hz y).symm.le.trans
    (le_csSup (hbd y) (Set.mem_range_self (z y)))
  have het : (∑ y, e y) ≤ 9 / (k : ℝ) := by
    simpa only [one_mul] using weighted_sup_le V (fun _ => 1) (fun _ => zero_le_one)
      E hbd _ (fun x => by simpa only [one_mul] using hbound x)
  let ρ (y : Y) := e y / mass (q y)
  have hρ (y : Y) : mass (q y) * ρ y = e y := by
    dsimp only [ρ]
    field_simp [(hpos y).ne']
  refine ⟨ρ, fun y => div_nonneg (he y) (hpos y).le, ?_, ?_⟩
  · simpa only [hρ] using het
  · intro y r hr X
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hr
    rw [hρ, ← hj]
    exact le_csSup (hbd y) (Set.mem_range_self (j, X))


open Filter PrecisionTableAction CornerWordTransport CornerLocalConjugation PolarCornerBothSides
open scoped Topology

theorem pOne_member (n : ℕ) (B : List P) (ij : POIndices (n + 1)) {p : P} (hp : p ∈ B) :
    pOneWord n ij.val.property ij.property p ∈ pOneRequests n B :=
  List.mem_flatMap.mpr ⟨ij, by simp, List.mem_map.mpr ⟨p, hp, rfl⟩⟩

theorem pOne_checks (n k : ℕ) (f : Fin 4 → RelatorExpr Generator) (w : RelatorExpr Generator)
    (r : Word (POneLetter (n + 1))) (hr : r ∈ (setup n k f w).pOne) :
    bridgePOne (n + 1) r ∈ (setup n k f w).directChecks := by
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨r, hr, rfl⟩

theorem pOne_nonempty (n k : ℕ) (f : Fin 4 → RelatorExpr Generator)
    (w : RelatorExpr Generator) :
    (setup n k f w).pOne ≠ [] := by
  let ij : POIndices (n + 1) := ⟨⟨(0, 1), by
    exact Fin.ne_of_val_ne (by simp)⟩, Fin.ne_of_val_ne (by simp)⟩
  have hp : ([] : P) ∈ B f w k := depthClosure_base _ _ (by simp [gateValues, constants])
  have hr : pOneWord n ij.val.property ij.property [] ∈ (setup n k f w).pOne :=
    pOne_member n _ ij hp
  exact fun he => List.not_mem_nil (he ▸ hr)

open MatrixMachineSubgroups FiniteMatrixSpecialization in
theorem pOneInP_value (n : ℕ) (ij : POIndices (n + 1)) (p : P) :
    value (pValue (n + 1)) (pOneInP (pOneWord n ij.val.property ij.property p)) =
      topEmbed (n + 1)
        (transvectionUnit ij.val.val.1 ij.val.val.2 ij.val.property
           (algebraEquiv.symm (ExecutableFreePolynomial.value p))) := by
  change value (letter (n + 1) (pLabel (n + 1))) _ = _
  rw [← value_relabel, pOne_relabel, value_relabel, pOneWord_value, topEmbed_single]

def rootToken (n k : ℕ) (hk : 0 < k)
    (f : Fin 4 → RelatorExpr Generator) (w : RelatorExpr Generator)
    (ij : POIndices (n + 1)) (p : P) (hp : p ∈ B f w k) :
    {u : Word (PLetter (n + 1)) // u ∈ (setup n k f w).top} := by
  refine ⟨canonicalP (n + 1) (pOneInP (pOneWord n ij.val.property ij.property p)), ?_⟩
  rw [canonical_eq_of_value _ (v := elementaryWord (n + 1) ij.val p)
    ((pOneInP_value n ij p).trans (by
    rw [elementaryWord_value, MatrixMachineSubgroups.topEmbed_single]))]
  apply selected_products
  apply (products_spec _ _ _ _).mpr
  refine ⟨[elementaryWord (n + 1) ij.val p], hk, ?_, by simp⟩
  intro v hv
  obtain rfl := List.mem_singleton.mp hv
  exact (elementaryWords_spec _ _ _).mpr ⟨ij.val, p, hp, rfl⟩

open MatrixMachineSubgroups FiniteMatrixSpecialization in
theorem rootToken_value (n k : ℕ) (hk : 0 < k)
    (f : Fin 4 → RelatorExpr Generator) (w : RelatorExpr Generator)
    (ij : POIndices (n + 1)) (p : P) (hp : p ∈ B f w k) :
    value (pValue (n + 1)) (rootToken n k hk f w ij p hp).val =
      topEmbed (n + 1)
        (transvectionUnit ij.val.val.1 ij.val.val.2 ij.val.property
          (algebraEquiv.symm (ExecutableFreePolynomial.value p))) :=
  (congrArg Subtype.val (canonicalP_spec (n + 1) _)).trans (pOneInP_value n ij p)

def fixedToken (n k : ℕ) (f : Fin 4 → RelatorExpr Generator) (w : RelatorExpr Generator)
    (s : POneLetter (n + 1)) :
    {u : Word (PLetter (n + 1)) // u ∈ (setup n k f w).top} :=
  ⟨canonicalP (n + 1) [(s.val, false)], List.mem_map.mpr ⟨_,
    List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨s.val, by simp, rfl⟩)), rfl⟩⟩

theorem fixedToken_measured (n k : ℕ) (f : Fin 4 → RelatorExpr Generator)
    (w : RelatorExpr Generator) (U : Letter (n + 1) → unitary M) (s : POneLetter (n + 1)) :
    measured n U (fixedToken n k f w s).val = U (pOneLabel (n + 1) s) ∨
      measured n U (fixedToken n k f w s).val = star (U (pOneLabel (n + 1) s)) := by
  obtain ⟨b, hb⟩ := canonical_generator (n + 1) s.val
  let M₀ := measured n U (canonicalP (n + 1) [(s.val, false)])
  change M₀ = _ ∨ M₀ = _
  dsimp only [M₀]
  have hlabel : pLabel (n + 1) s.val = pOneLabel (n + 1) s := rfl
  rw [hb, ← hlabel]
  cases b
  · exact Or.inl (by simp only [measured, relabel, List.map_cons, List.map_nil,
      HaltingGroupWitness.value_cons, HaltingGroupWitness.value_nil, Bool.false_eq_true,
      ite_false, mul_one])
  · apply Or.inr
    simp only [measured, relabel, List.map_cons, List.map_nil,
      HaltingGroupWitness.value_cons, HaltingGroupWitness.value_nil, ite_true, mul_one,
      Unitary.star_eq_inv]

theorem comm_star_norm (U : unitary M) (X : M) :
    ‖comm (star U).val X‖ = ‖comm U.val X‖ := by
  let a := U.val
  let b := (star U).val
  have hab : a * b = 1 := Unitary.coe_mul_star_self U
  have hba : b * a = 1 := Unitary.coe_star_mul_self U
  have h₁ : b * (a * X) * b = X * b := by rw [← Matrix.mul_assoc b a X, hba, one_mul]
  have h₂ : b * (X * a) * b = b * X := by rw [Matrix.mul_assoc b _ b, Matrix.mul_assoc X a b,
    hab, mul_one]
  have h : comm b X = -(b * comm a X * b) := by
    simp only [CornerLocalConjugation.comm, Matrix.mul_sub, Matrix.sub_mul, h₁, h₂, neg_sub]
  change ‖comm b X‖ = _
  rw [h, norm_neg, frobenius_mul_unitary, frobenius_unitary_mul]

def locNorm (Q U X : M) : ℝ := ‖comm U X‖ / Real.sqrt Q.trace.re

theorem locNorm_nonneg (Q U X : M) : 0 ≤ locNorm Q U X := by
  unfold locNorm
  positivity

theorem mass_locNorm_sq [Nonempty m] {Q : M} (ht : 0 < Q.trace.re) (U X : M) :
    mass Q * locNorm Q U X ^ 2 = ‖derivative U X‖ ^ 2 := by
  have hd : (0 : ℝ) < Fintype.card m := by positivity
  rw [locNorm, norm_derivative, mass, div_pow, div_pow, Real.sq_sqrt ht.le, Real.sq_sqrt hd.le]
  change _ * (‖comm U X‖ ^ 2 / Q.trace.re) = ‖comm U X‖ ^ 2 / _
  field_simp [ht.ne']

theorem local_norm_bound [Nonempty m] {n : ℕ} (U : Letter (n + 1) → unitary M)
    {Q : M} (hQ : 0 < Q.trace.re) (X : Test Q) (C ρ : ℝ)
    (r : Word (POneLetter (n + 1)))
    (hr : localErr U C r X.val ≤ mass Q * ρ) :
    locNorm Q (oneMeasured U r).val X.val ^ 2 ≤
      C * (∑ j, locNorm Q (fixedMeasured U j).val X.val ^ 2) + ρ := by
  apply (mul_le_mul_iff_right₀ (by
    exact div_pos hQ (by positivity) : 0 < mass Q)).mp
  rw [mass_locNorm_sq hQ, mul_add, mul_left_comm _ C, Finset.mul_sum]
  simp only [mass_locNorm_sq hQ]
  exact (sub_le_iff_le_add.mp hr).trans_eq (add_comm _ _)

theorem polar_error_both {Q : M} (hQ : Q.IsHermitian) (hQQ : Q * Q = Q)
    (_ht : 0 < Q.trace.re) (U : unitary M) (V : CornerUnitary Q) (X : Test Q) (ε : ℝ)
    (hε : ‖(U : M) * Q - V.val‖ / Real.sqrt Q.trace.re ≤ ε) :
    |locNorm Q U.val X.val - locNorm Q V.val X.val| ≤ 2 * ε := by
  obtain ⟨h₁, h₂⟩ := X.ambient hQ hQQ
  have hs := commutator_change Q X.val U.val V.val X.left X.right h₁ h₂
  have he := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (left_right_polar_errors_eq U Q V.val hQ V.left V.right)
  rw [he, ← two_mul] at hs
  unfold locNorm
  rw [← sub_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (div_le_div_of_nonneg_right
      ((abs_norm_sub_norm_le _ _).trans hs) (Real.sqrt_nonneg _)).trans
    (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hε (by norm_num))

end Papers.LowTotalDegree.BCSHalting.PrecisionColumnLocal
