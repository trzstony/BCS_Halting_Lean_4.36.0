import NativeCorollaryVerifierCode
import NativeCorollarySampler
import ConcreteBaseLayout

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace HaltingLCS.NativeCorollaryVerifierCode
open NativeRowSyntax NativeOrderedEmitter NativeCorollarySampler SortedBaseRows
open Papers.LowTotalDegree.BCSHalting
open CompactAffineTransport ConcreteBaseLayout ExplicitCompiler

abbrev rowsOf (rs : Table) := sortAll (baseArray rs)

theorem rowsOf_size (rs : Table) : (rowsOf rs).size = rs.length := by
  simp [rowsOf, sortAll_size, baseArray]

theorem incidenceCount_pos (rs : Table) [Nonempty (Fin (rowsOf rs).size)] :
    0 < incidenceCount rs := by
  have h : 0 < (rowsOf rs).size := Nat.zero_lt_of_lt (Classical.choice ‹Nonempty (Fin (rowsOf rs).size)›).isLt
  unfold incidenceCount
  rw [rowsOf_size] at h
  omega

variable (rs : Table) (B : ℕ) (fit : Fits (rowsOf rs) B) (sorted : Sorted (rowsOf rs))
variable [Nonempty (Fin (rowsOf rs).size)]

noncomputable section

abbrev layoutOf := ConcreteBaseLayout.layout (rowsOf rs) B fit sorted
abbrev widthOf := layout_width (rowsOf rs) B fit sorted
abbrev enumerator : Fin (rowsOf rs).size ≃ Fin (Fintype.card (Fin (rowsOf rs).size)) :=
  finCongr (Fintype.card_fin _).symm

theorem count_exact :
    count (X := Fin (rowsOf rs).size) = incidenceCount rs := by
  simp [count, incidenceCount, rowsOf_size, Nat.mul_comm]

abbrev sampledPair (z : seeds (X := Fin (rowsOf rs).size)) :=
  sample (layoutOf rs B fit sorted) (widthOf rs B fit sorted) (enumerator rs) z

private theorem modSlot (i : ℕ) : i % 3 < 3 := Nat.mod_lt _ (by decide)

theorem sampledPair_exact (z : seeds (X := Fin (rowsOf rs).size)) :
    let i := incidenceIndex (rs,z.val)
    let p := sampledPair rs B fit sorted z
    p.1.val = i/3 ∧ p.2 = varAt (rowsOf rs) B fit p.1 ⟨i%3,modSlot i⟩ := by
  rw [incidenceIndex_exact _ (incidenceCount_pos rs)]
  dsimp only
  unfold sampledPair sample incidence
  dsimp only
  rw [slot_eq_varAt]
  constructor
  · simp [finProdFinEquiv, Fin.divNat, count_exact rs]
  · congr 1
    apply Fin.ext
    simp [finProdFinEquiv, Fin.modNat, count_exact rs]

theorem questions_exact (z : seeds (X := Fin (rowsOf rs).size)) :
    questions (rs,z.val) = ((sampledPair rs B fit sorted z).1.val,
      (sampledPair rs B fit sorted z).2.val) := by
  have h := sampledPair_exact rs B fit sorted z
  dsimp only at h
  unfold questions
  apply Prod.ext
  · exact h.1.symm
  · dsimp only
    rw [readVar_exact, baseArray_sortTable, h.2]
    simp only [varAt]
    rw [h.1]

def toAlice (a₀ a₁ : Bool) : Fin 2 → ZMod 2 :=
  fun i => if i = 0 then BaseAffineData.ofBool a₀ else BaseAffineData.ofBool a₁

def toBob (b : Bool) : Fin 1 → ZMod 2 := fun _ => BaseAffineData.ofBool b

theorem accept_at_slot_exact (rhs : Bool) (j : Fin 3) (a₀ a₁ b : Bool) :
    checkBit rhs j.val a₀ a₁ b = true ↔
      toBob b 0 = requiredBit rhs j (toAlice a₀ a₁) := by
  fin_cases j <;> cases rhs <;> cases a₀ <;> cases a₁ <;> cases b <;> decide

theorem accept_exact (z : seeds (X := Fin (rowsOf rs).size)) (a₀ a₁ b : Bool) :
    let p := sampledPair rs B fit sorted z
    accept ((rs,z.val),(a₀,a₁,b)) =
      (fairGame (layoutOf rs B fit sorted) (widthOf rs B fit sorted) (enumerator rs)).predicate
        p.1 p.2 (toAlice a₀ a₁) (toBob b) := by
  let i := incidenceIndex (rs,z.val)
  let p := sampledPair rs B fit sorted z
  let j : Fin 3 := ⟨i%3,modSlot i⟩
  have h := sampledPair_exact rs B fit sorted z
  have hx : p.1.val = i/3 := h.1
  have hy : p.2 = varAt (rowsOf rs) B fit p.1 j := h.2
  have hr : (layoutOf rs B fit sorted).rhs p.1 =
      (readRow (sortTable rs) i).2.2.2 := by
    change ((rowsOf rs).getD p.1.val default).rhs = _
    unfold rowsOf
    rw [hx, ← baseArray_sortTable, baseArray_getD]
    rfl
  have hslot : p.2 = slot (layoutOf rs B fit sorted) (widthOf rs B fit sorted) p.1 j := by
    rw [hy, slot_eq_varAt]
  apply Bool.eq_iff_iff.mpr
  change checkBit (readRow (sortTable rs) i).2.2.2 j.val a₀ a₁ b = true ↔
    (compact (layoutOf rs B fit sorted) (widthOf rs B fit sorted)).predicate
      p.1 p.2 (toAlice a₀ a₁) (toBob b) = true
  rw [hslot,accept_at_slot,hr,accept_at_slot_exact]

end
end HaltingLCS.NativeCorollaryVerifierCode

#print axioms HaltingLCS.NativeCorollaryVerifierCode.questions_exact
#print axioms HaltingLCS.NativeCorollaryVerifierCode.accept_at_slot_exact

#print axioms HaltingLCS.NativeCorollaryVerifierCode.accept_exact
