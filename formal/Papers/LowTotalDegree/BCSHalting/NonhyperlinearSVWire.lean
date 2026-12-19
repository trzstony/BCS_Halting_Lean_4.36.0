module

public import Papers.LowTotalDegree.BCSHalting.NonhyperlinearSVGerms
public import Papers.LowTotalDegree.BCSHalting.NonhyperlinearSVValue
public import Papers.LowTotalDegree.BCSHalting.NonhyperlinearCommutingWire
import Mathlib.Tactic

/-! The Slofstra–Vidick direction for the unchanged numeric ternary wire:
a homomorphism separating J produces finite strategies of value
approaching one. This direct Kraus proof needs no dimension rounding. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.NonhyperlinearSVWire

open _root_.Filter Topology QuantumParallelRepetition ThreeVariableVerifierCore
open SampledComparisonGame
open NonhyperlinearWireGroup NonhyperlinearPresentedRows NumericWireCode VerifierWireFormat
open NonhyperlinearSVGerms NonhyperlinearSVKraus NonhyperlinearSVValue
open NonhyperlinearSVAlgebra (bit parity slotBit)
open TracialMatrixQuotient
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.Frobenius

variable {V : Type} [Fintype V] [Encodable V] {ι : Type}
variable (ω : Filter ι) (dim : ι → ℕ) (L : List RowCode)
variable (φ : SolutionGroup L →* UQ ω dim)

private theorem bit_val (a : Bool) (X : BSeq dim) (i : ι) :
    (bit X a).val i = bit (X.val i) a := by cases a <;> rfl

private theorem rowRep_val (r : RowCode) (a : Answer) (i : ι) :
    (rowRep ω dim φ r a).val i =
      reverseRow (fun j =>
        (representative ω dim φ (rowValue L r j) i : TracialMatrixQuotient.M dim i)) a := by
  unfold rowRep reverseRow
  change (bit (matrixRep ω dim φ _) _).val i * (bit (matrixRep ω dim φ _) _).val i *
    (bit (matrixRep ω dim φ _) _).val i = _
  rw [bit_val, bit_val, bit_val]
  rfl

private theorem varRep_val (r : RowCode) (j : Fin 3) (b : Bool) (i : ι) :
    (varRep ω dim φ r j b).val i =
      bit (representative ω dim φ (rowValue L r j) i : M dim i) b := by
  unfold varRep
  rw [bit_val]
  rfl

private theorem uniform_reject_error {d : ℝ} (hd : 0 < d) :
    ∀ᶠ i in ω, ∀ (r : Fin L.length) (j : Fin 3) (a : Answer) (b : Bool),
      (parity a ≠ (L.get r).2.2.2.1 ∨ slotBit a j ≠ b) →
      norm₂ dim i
        ((rowRep ω dim φ (L.get r) a * signedMatrix ω dim φ (marked L) *
          varRep ω dim φ (L.get r) j b).val i) < d := by
  apply Filter.eventually_all.mpr
  intro r
  apply Filter.eventually_all.mpr
  intro j
  apply Filter.eventually_all.mpr
  intro a
  apply Filter.eventually_all.mpr
  intro b
  by_cases hb : parity a ≠ (L.get r).2.2.2.1 ∨ slotBit a j ≠ b
  · have h := rejected_is_null ω dim φ (L.get r) (List.get_mem _ _) j a b hb
    exact ((tendsto_order.1 h).2 d hd).mono fun _ hi _ => hi
  · exact Filter.Eventually.of_forall fun _ hb' => (hb hb').elim

private theorem parity_response (a : Answer) (j : Fin 3) :
    parity a = parity3 a ∧ slotBit a j = responseAtSlot a j := by
  refine ⟨rfl, ?_⟩
  fin_cases j <;> rfl

omit [Fintype V] in
private theorem weight_positive
    (e : Equation V) (v : V)
    (h : 0 < wireWeight (L.map realize) (encodeEquation e) (Encodable.encode v)) :
    ∃ r ∈ L, (∀ j, (realize r).atSlot j = Encodable.encode (e.1 j)) ∧
      (realize r).rhs = e.2 ∧ ∃ i, e.1 i = v := by
  have he : ∃ r ∈ L.map realize, r.key = encodeEquation e ∧
      ∃ i, r.atSlot i = Encodable.encode v := by
    by_contra! hN
    unfold wireWeight at h
    have hmap : (L.map realize).map (fun (r : WireRow) => ∑ i : Fin 3,
        if r.key = encodeEquation e ∧ r.atSlot i = Encodable.encode v then r.mass / 3 else 0) =
          (L.map realize).map (fun _ => (0 : ℚ)) := by
      apply List.map_congr_left
      intro r hr
      apply Finset.sum_eq_zero
      intro i _
      exact ite_eq_right fun hi => hN r hr hi.1 i hi.2
    rw [hmap] at h
    simp only [List.map_const', List.sum_replicate, nsmul_zero, lt_self_iff_false] at h
  obtain ⟨_, hr, hk, i, hi⟩ := he
  obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hr
  have hh (j : Fin 3) : (realize r).atSlot j = Encodable.encode (e.1 j) := by
    fin_cases j
    · exact congrArg Prod.fst hk
    · exact congrArg (fun a => a.2.1) hk
    · exact congrArg (fun a => a.2.2.1) hk
  exact ⟨r, hr', hh, congrArg (fun a => a.2.2.2) hk, i,
    Encodable.encode_injective ((hh i).symm.trans hi)⟩

private theorem norm_ratio {i : ι} (D A : M dim i) {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hD : δ ≤ norm₂ dim i D)
    (hA : norm₂ dim i A < δ * ε) :
    0 < ‖D‖ ∧ ‖A‖ / ‖D‖ ≤ ε := by
  have hDp := hδ.trans_le hD
  have hs : 0 < Real.sqrt (dim i : ℝ) := by
    by_contra! hn
    have hz : Real.sqrt (dim i : ℝ) = 0 := le_antisymm hn (Real.sqrt_nonneg _)
    simp [norm₂, hz] at hDp
  have hDp' : 0 < ‖D‖ := by
    exact (div_pos_iff_of_pos_right hs).mp hDp
  refine ⟨hDp', ?_⟩
  have hh : norm₂ dim i A ≤ norm₂ dim i D * ε :=
    hA.le.trans (mul_le_mul_of_nonneg_right hD hε.le)
  rw [norm₂, norm₂, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hs] at hh
  exact (div_le_iff₀ hDp').mpr (by simpa only [mul_comm] using hh)

set_option synthInstance.maxSize 900 in
-- Finite strategy questions are exactly the typed equations on the original wire labels.
theorem near_perfect_on_wire (game : Game (Equation V) V Answer Bool)
    (hWeight : ∀ e v, (wireWeight (L.map realize) (encodeEquation e) (Encodable.encode v) : ℝ) =
      game.questionWeight e v)
    (hAccept : ∀ e v a b, game.predicate e v a b = accept e v a b)
    (hJ : φ (marked L) ≠ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Strategy game, 1 - S.winProbability ≤ 16 * ε ^ 2 := by
  classical
  obtain ⟨δ,hδ,hLarge⟩ := signedMatrix_frequently_large ω dim φ (marked L) hJ
  have hErr := uniform_reject_error ω dim L φ (mul_pos hδ hε)
  obtain ⟨i,hLarge,hErr⟩ := (hLarge.and_eventually hErr).exists
  let D := (signedMatrix ω dim φ (marked L)).val i
  have hD : 0 < ‖D‖ := by
    by_contra! hn
    have hz := le_antisymm hn (norm_nonneg D)
    have he : δ ≤ norm₂ dim i D := hLarge
    rw [norm₂, hz, zero_div] at he
    exact hδ.not_ge he
  let F (v : V) := representative ω dim φ (value L (some (Encodable.encode v))) i
  let P (e : Equation V) := leftRow (fun j => F (e.1 j))
  let Q (v : V) := rightBinary (F v)
  let S := NonhyperlinearSVKraus.strategy game D hD P Q
  refine ⟨S, ?_⟩
  have hReject (e : Equation V) (v : V) (a : Answer) (b : Bool)
      (hxy : 0 < game.questionWeight e v) (hb : game.predicate e v a b = false) :
      S.outcomeProbability e v a b ≤ ε ^ 2 := by
    have hw : 0 < wireWeight (L.map realize) (encodeEquation e) (Encodable.encode v) := by
      exact_mod_cast ((hWeight e v).symm ▸ hxy)
    obtain ⟨r,hr,hs,hrhs,j,hj⟩ := weight_positive L e v hw
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hr
    have hBad : parity a ≠ (L.get k).2.2.2.1 ∨ slotBit a j ≠ b := by
      by_contra! hn
      have ha : accept e v a b = true := by
        unfold accept
        exact decide_eq_true ⟨(parity_response a j).1.symm.trans (hn.1.trans hrhs),
          j, hj, (parity_response a j).2.symm.trans hn.2⟩
      rw [hAccept, ha] at hb
      contradiction
    have hSmall := hErr k j a b hBad
    let A := (rowRep ω dim φ (L.get k) a * signedMatrix ω dim φ (marked L) *
      varRep ω dim φ (L.get k) j b).val i
    have hRatio := (norm_ratio dim D A hδ hε hLarge hSmall).2
    have hF (l : Fin 3) :
        F (e.1 l) = representative ω dim φ (rowValue L (L.get k) l) i := by
      unfold F rowValue
      rw [hs l]
    have hp : (P e).operator a =
        (1 / 8 : ℂ) • (rowRep ω dim φ (L.get k) a).val i := by
      change (leftRow (fun j => F (e.1 j))).operator a = _
      rw [leftRow_operator, rowRep_val]
      simp only [reverseRow, hF]
    have hq : halfBit (F v : TracialMatrixQuotient.M dim i) b =
        (1 / 2 : ℂ) • (varRep ω dim φ (L.get k) j b).val i := by
      rw [← hj, hF j, varRep_val]
      rfl
    have hOut : S.outcomeProbability e v a b =
        (‖(P e).operator a * D * halfBit (F v : TracialMatrixQuotient.M dim i) b‖ / ‖D‖) ^ 2 :=
      outcome_eq game D hD P Q e v a b _ rfl
    rw [hOut, hp, hq, smul_mul_assoc, Matrix.mul_smul, smul_mul_assoc, smul_smul]
    have hNorm : ‖(1 / 2 : ℂ) * (1 / 8 : ℂ)‖ ≤ 1 := by norm_num [norm_mul, norm_div]
    rw [norm_smul]
    apply pow_le_pow_left₀ (by positivity) _ 2
    change ‖(1 / 2 : ℂ) * (1 / 8 : ℂ)‖ * ‖A‖ / ‖D‖ ≤ ε
    exact (div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (norm_nonneg _) hNorm) hD.le).trans hRatio
  have hh := rejection_le game S (sq_nonneg ε) hReject
  norm_num [Answer, Fintype.card_prod, Fintype.card_bool] at hh ⊢
  exact hh

theorem value_one_if_separates (game : Game (Equation V) V Answer Bool)
    (hWeight : ∀ e v, (wireWeight (L.map realize) (encodeEquation e) (Encodable.encode v) : ℝ) =
      game.questionWeight e v)
    (hAccept : ∀ e v a b, game.predicate e v a b = accept e v a b)
    (hJ : φ (marked L) ≠ 1) : entangledValue game = 1 := by
  apply value_one_of_rejection_small
  intro ε hε
  let t := min (ε / 16) 1
  have ht : 0 < t := lt_min (by positivity) zero_lt_one
  have ht₁ : t ≤ 1 := min_le_right _ _
  have htε : t ≤ ε / 16 := min_le_left _ _
  obtain ⟨S,hS⟩ := near_perfect_on_wire ω dim L φ game hWeight hAccept hJ ht
  exact ⟨S,hS.trans (by nlinarith)⟩

end Papers.LowTotalDegree.BCSHalting.NonhyperlinearSVWire
