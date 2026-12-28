import NativeQuadraticDimensions
import NativeQuadraticPrefixFidelity
import NativeQuadraticWire

/-! Direct links between the marked standalone2 revision and the concrete
prefix emitter: exact number of auxiliary letters, relation occurrences,
and coefficient sizes for the actual degree-two and degree-four words. -/
set_option autoImplicit false
namespace HaltingLCS.NativeQuadratic
open NativeWordArrays
open Papers.LowTotalDegree.BCSHalting

theorem standalone2_auxiliary_count (T : Type) [Fintype T] :
    Fintype.card (Letter T) - Fintype.card (Tiles.Letter T) = 3 * Fintype.card T + 2 := by
  rw [alphabet_count,old_letter_count]
  omega

theorem standalone2_emitted_equations (T : Wang.TileSet) (mark : Finset (Fin T.length)) :
    (NativeQuadraticPrefix.emit (RelatorFidelity.pack T mark)).1.length =
      4*T.length^2 + 15*T.length + 36 := by
  rw [NativeQuadraticPrefix.emit_agree]
  simp only [relators,List.length_map,indices_length]

theorem standalone2_actual_widths (t : ℕ) :
    NativeQuadraticDense.width t = ∑ k : Fin 3, (5*t+12)^k.val ∧
    ∀ p : NativeCoefficientProduct.ProductInput, p.1 = NativeQuadraticDense.alphabetSize t →
      (NativeQuadraticWire.productVector p).length = ∑ k : Fin 5, (5*t+12)^k.val := by
  constructor
  · rw [NativeQuadraticDense.width,NativeQuadraticDense.monomials,words_length_sum]
    simp only [NativeQuadraticDense.alphabetSize,Nat.add_comm]
  · intro p hp
    rw [NativeQuadraticWire.productVector_length,hp,words_length_sum]
    simp only [NativeQuadraticDense.alphabetSize,Nat.add_comm]

end HaltingLCS.NativeQuadratic
#print axioms HaltingLCS.NativeQuadratic.standalone2_auxiliary_count
#print axioms HaltingLCS.NativeQuadratic.standalone2_emitted_equations
#print axioms HaltingLCS.NativeQuadratic.standalone2_actual_widths
#print axioms HaltingLCS.NativeQuadratic.unique_extension
#print axioms HaltingLCS.NativeQuadratic.relators_degree
#print axioms HaltingLCS.NativeQuadratic.marker_degree
#print axioms HaltingLCS.NativeQuadratic.degree_four_product_detecting
#print axioms HaltingLCS.NativeQuadraticPrefix.denseOutput_exact
