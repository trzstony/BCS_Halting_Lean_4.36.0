import NativeQuadraticTile
import NativeWordBasis

namespace HaltingLCS.NativeQuadratic
open NativeWordArrays NativeWordBasis HaltingLCS.DetectingSupport

section
variable (ι : Type) [Fintype ι]

theorem old_letter_count : Fintype.card (Tiles.Letter ι) = 2 * Fintype.card ι + 10 := by
  rw [← Fintype.card_congr (Tiles.Letter.proxyTypeEquiv ι)]
  simp
  ring

theorem old_index_count :
    Fintype.card (Tiles.Index ι) = 4 * (Fintype.card ι)^2 + 11 * Fintype.card ι + 29 := by
  rw [← Fintype.card_congr (Tiles.Index.proxyTypeEquiv ι)]
  simp only [Fintype.card_sum,Fintype.card_sigma,Fintype.card_bool,Fintype.card_unit, Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id]
  ring

theorem alphabet_count : Fintype.card (Letter ι) = 5 * Fintype.card ι + 12 := by
  rw [← Fintype.card_congr (Letter.proxyTypeEquiv ι)]
  simp [Fintype.card_sigma,old_letter_count]
  ring

theorem equation_count :
    Fintype.card (Index ι) = 4 * (Fintype.card ι)^2 + 15 * Fintype.card ι + 36 := by
  unfold Index
  rw [Fintype.card_sum,old_index_count,
    ← Fintype.card_congr (Extra.proxyTypeEquiv ι)]
  simp only [Fintype.card_sum,Fintype.card_sigma,Fintype.card_bool,Fintype.card_unit, Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id]
  ring

noncomputable def quadraticBasis (d : ℕ) :=
  basis (Fintype.equivFin (Letter ι)) d

theorem coefficient_dimension (d : ℕ) :
    Module.finrank (ZMod 2) (coefficients (Letter ι) d) =
      (words d (Fintype.card (Letter ι))).length := by
  classical
  simpa [NativeWordBasis.Index] using Module.finrank_eq_card_basis (quadraticBasis ι d)

theorem words_length_sum (d n : ℕ) :
    (words d n).length = ∑ k : Fin (d+1), n^k.val := by
  induction d with
  | zero => simp [words]
  | succ d ih =>
    simp only [words,List.length_cons,List.length_flatMap,List.length_map,List.map_const',
      List.length_range,List.sum_replicate_nat,ih]
    symm
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero,Fin.val_succ,pow_succ']
    rw [← Finset.mul_sum]
    omega

theorem coefficient_dimension_exact (d : ℕ) :
    Module.finrank (ZMod 2) (coefficients (Letter ι) d) =
      ∑ k : Fin (d+1), (5 * Fintype.card ι + 12)^k.val := by
  rw [coefficient_dimension,alphabet_count,words_length_sum]

theorem coefficient2_dimension :
    Module.finrank (ZMod 2) (coefficients (Letter ι) 2) =
      (words 2 (5 * Fintype.card ι + 12)).length := by
  rw [coefficient_dimension,alphabet_count]

theorem coefficient4_dimension :
    Module.finrank (ZMod 2) (coefficients (Letter ι) 4) =
      (words 4 (5 * Fintype.card ι + 12)).length := by
  rw [coefficient_dimension,alphabet_count]

omit [Fintype ι] in
/-- Every nonzero linear functional on the new degree-four coefficient
space sees a product of degree-two vectors. -/
theorem degree_four_product_detecting {Ω : Type} [Fintype Ω]
    (s : Ω → coefficients (Letter ι) 2) (hs : Detecting (1/4) s) :
    Detecting (1/16) (fun z : Ω × Ω => coefficientProduct 2 2 (s z.1) (s z.2)) := by
  convert product_detecting (coefficientProduct 2 2) (functional_sees_product 2 2)
    s s (1/4) (1/4) hs hs (by norm_num) using 1
  norm_num
end

#print axioms alphabet_count
#print axioms equation_count
#print axioms coefficient_dimension
#print axioms degree_four_product_detecting
end HaltingLCS.NativeQuadratic

#print axioms HaltingLCS.NativeQuadratic.coefficient_dimension_exact
