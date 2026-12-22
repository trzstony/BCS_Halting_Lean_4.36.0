import Papers.LowTotalDegree.BCSHalting.NonhyperlinearSVGerms
import Papers.LowTotalDegree.BCSHalting.NonhyperlinearSVValue
import NativeGroupCommuting

/-! Adapted from the pinned BCS Halting development NonhyperlinearSVWire.
The same rejection bound applies to the unchanged occurrence-indexed game. -/
open Papers.LowTotalDegree.BCSHalting
namespace HaltingLCS.NativeGroupSV
noncomputable section
open _root_.Filter Topology QuantumParallelRepetition ThreeVariableVerifierCore
open SampledComparisonGame
open NonhyperlinearWireGroup NonhyperlinearPresentedRows NumericWireCode VerifierWireFormat
open NonhyperlinearSVGerms NonhyperlinearSVKraus NonhyperlinearSVValue
open NonhyperlinearSVAlgebra (bit parity slotBit)
open TracialMatrixQuotient
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.Frobenius

variable {V : Type} [Fintype V] {ι : Type}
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
theorem near_perfect_indexed {I : Type} [Fintype I] (game : Game I V Answer Bool)
    (eqn : I → Equation V) (code : V → ℕ)
    (hSupport : ∀ x v, 0 < game.questionWeight x v →
      ∃ r ∈ L, (∀ j, (realize r).atSlot j = code ((eqn x).1 j)) ∧
        (realize r).rhs = (eqn x).2 ∧ ∃ i, (eqn x).1 i = v)
    (hAccept : ∀ x v a b, 0 < game.questionWeight x v →
      game.predicate x v a b = accept (eqn x) v a b)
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
  let F (v : V) := representative ω dim φ (value L (some (code v))) i
  let P (x : I) := leftRow (fun j => F ((eqn x).1 j))
  let Q (v : V) := rightBinary (F v)
  let S := NonhyperlinearSVKraus.strategy game D hD P Q
  refine ⟨S, ?_⟩
  have hReject (x : I) (v : V) (a : Answer) (b : Bool)
      (hxy : 0 < game.questionWeight x v) (hb : game.predicate x v a b = false) :
      S.outcomeProbability x v a b ≤ ε ^ 2 := by
    let e := eqn x
    obtain ⟨r,hr,hs,hrhs,j,hj⟩ := hSupport x v hxy
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hr
    have hBad : parity a ≠ (L.get k).2.2.2.1 ∨ slotBit a j ≠ b := by
      by_contra! hn
      have ha : accept e v a b = true := by
        unfold accept
        exact decide_eq_true ⟨(parity_response a j).1.symm.trans (hn.1.trans hrhs),
          j, hj, (parity_response a j).2.symm.trans hn.2⟩
      rw [hAccept x v a b hxy, ha] at hb
      contradiction
    have hSmall := hErr k j a b hBad
    let A := (rowRep ω dim φ (L.get k) a * signedMatrix ω dim φ (marked L) *
      varRep ω dim φ (L.get k) j b).val i
    have hRatio := (norm_ratio dim D A hδ hε hLarge hSmall).2
    have hF (l : Fin 3) :
        F (e.1 l) = representative ω dim φ (rowValue L (L.get k) l) i := by
      unfold F rowValue
      rw [hs l]
    have hp : (P x).operator a =
        (1 / 8 : ℂ) • (rowRep ω dim φ (L.get k) a).val i := by
      change (leftRow (fun j => F (e.1 j))).operator a = _
      rw [leftRow_operator, rowRep_val]
      simp only [reverseRow, hF]
    have hq : halfBit (F v : TracialMatrixQuotient.M dim i) b =
        (1 / 2 : ℂ) • (varRep ω dim φ (L.get k) j b).val i := by
      rw [← hj, hF j, varRep_val]
      rfl
    have hOut : S.outcomeProbability x v a b =
        (‖(P x).operator a * D * halfBit (F v : TracialMatrixQuotient.M dim i) b‖ / ‖D‖) ^ 2 :=
      outcome_eq game D hD P Q x v a b _ rfl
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

theorem value_one_if_separates_indexed {I : Type} [Fintype I] (game : Game I V Answer Bool)
    (eqn : I → Equation V) (code : V → ℕ)
    (hSupport : ∀ x v, 0 < game.questionWeight x v →
      ∃ r ∈ L, (∀ j, (realize r).atSlot j = code ((eqn x).1 j)) ∧
        (realize r).rhs = (eqn x).2 ∧ ∃ i, (eqn x).1 i = v)
    (hAccept : ∀ x v a b, 0 < game.questionWeight x v →
      game.predicate x v a b = accept (eqn x) v a b)
    (hJ : φ (marked L) ≠ 1) : entangledValue game = 1 := by
  apply value_one_of_rejection_small
  intro ε hε
  let t := min (ε / 16) 1
  have ht : 0 < t := lt_min (by positivity) zero_lt_one
  have ht₁ : t ≤ 1 := min_le_right _ _
  have htε : t ≤ ε / 16 := min_le_left _ _
  obtain ⟨S,hS⟩ := near_perfect_indexed ω dim L φ game eqn code hSupport hAccept hJ ht
  exact ⟨S,hS.trans (by nlinarith)⟩


end
end HaltingLCS.NativeGroupSV
