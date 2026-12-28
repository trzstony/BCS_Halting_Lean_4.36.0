import NativeQuadraticFiveEmission

set_option linter.unusedSimpArgs false
set_option maxRecDepth 2400

/-! Exact rational occurrence weights of the native five-family list.
Collisions are left in the list for the already checked support transport. -/

namespace HaltingLCS.NativeQuadraticFiveEmission

open HaltingLCS.NativeRelationSamples HaltingLCS.NativeCoefficientRows HaltingLCS.NativeFieldMasks
open HaltingLCS.NativeQuadraticWire
open HaltingLCS.NativeLiteralFiveEmission (Layout layout manuscriptLayout manuscriptRank_gt Pair WireWord WeightedWord tableProto literalComm)
open HaltingLCS.NativeWordArrays (words)
open HaltingLCS.LiteralTests
open Papers.LowTotalDegree.BCSHalting HaltingLCSExtendTable

attribute [local irreducible] words rows secondArray

def rationalWeight (w : WeightedWord) : ℚ := w.2.1 / w.2.2

theorem rationalWeight_positive {ws : List WireWord} {a : WeightedWord} (ha : a ∈ weighted ws) :
    0 < rationalWeight a := by
  obtain ⟨w, hw, rfl⟩ := (weighted_support ws a).mp ha
  have h : 0 < ws.length := List.length_pos_of_mem hw
  unfold rationalWeight
  positivity

theorem weighted_sum {ws : List WireWord} (h : 0 < ws.length) :
    ((weighted ws).map rationalWeight).sum = 1/5 := by
  have hn : (ws.length : ℚ) ≠ 0 := by positivity
  simp only [weighted, List.map_map, Function.comp_def, rationalWeight, Nat.cast_one, Nat.cast_mul,
    List.map_const', List.sum_replicate, nsmul_eq_mul]
  field_simp <;> norm_num

theorem rows_length_pos (d : ℕ) : 0 < (rows d).length := by
  by_cases h : d = 0
  · subst d
    simp [rows_zero]
  · rw [rows_length_positive (Nat.pos_of_ne_zero h)]
    unfold fieldOrder
    positivity

theorem prepared_rels_pos (q : DenseInput) : 0 < (prepared q).2.1.length := by
  change 0 < (samples ((words 2 q.1).length, q.2)).length
  rw [samples_count]
  exact rows_length_pos _

theorem prepared_first_pos (q : DenseInput) : 0 < (prepared q).2.2.1.length := by
  change 0 < (rows ((words 2 q.1).length)).length
  exact rows_length_pos _

theorem prepared_second_pos (q : DenseInput) : 0 < (prepared q).2.2.2.length := by
  change 0 < (secondArray q.1).toList.length
  rw [Array.length_toList, (secondArray_dimensions q.1).1]
  exact pow_pos (rows_length_pos _) _

theorem emitFive_law_total {r : ℕ} (hr : 4 < r) (q : DenseInput) :
    ((emitFive (layout r hr) (prepared q)).map rationalWeight).sum = 1 := by
  have hpc := patternCounts r hr
  have hbc := branchCounts (layout r hr) (prepared q)
  have hp₁ : 0 < (relBranch (prepared q)).length := hbc.1.symm ▸ prepared_rels_pos q
  have hp₂ : 0 < (tableBranch (layout r hr) (prepared q)).length := by
    rw [hbc.2.1, hpc.1]
    exact Fintype.card_pos
  have hp₃ : 0 < (commBranch (layout r hr) (prepared q)).length := by
    rw [hbc.2.2.1, hpc.2.1]
    exact Nat.mul_pos Fintype.card_pos (pow_pos (prepared_second_pos q) _)
  have hp₄ : 0 < (mulBranch (layout r hr) (prepared q)).length := by
    rw [hbc.2.2.2.1, hpc.2.2.1]
    exact Nat.mul_pos Fintype.card_pos (pow_pos (prepared_first_pos q) _)
  have hp₅ : 0 < (permBranch (layout r hr) (prepared q)).length := by
    rw [hbc.2.2.2.2, hpc.2.2.2]
    haveI : Nonempty (Permutations r) := ⟨Equiv.refl _⟩
    exact Nat.mul_pos Fintype.card_pos (prepared_first_pos q)
  simp only [emitFive, List.map_append, List.sum_append, weighted_sum hp₁, weighted_sum hp₂,
    weighted_sum hp₃, weighted_sum hp₄, weighted_sum hp₅]
  norm_num

theorem fromDense_law_total (q : DenseInput) :
    ((fromDense q).map rationalWeight).sum = 1 :=
  emitFive_law_total manuscriptRank_gt q

theorem fromDense_positive (q : DenseInput) (a : WeightedWord) (ha : a ∈ fromDense q) :
    0 < rationalWeight a := by
  simp only [fromDense, emitFive, List.mem_append] at ha
  rcases ha with (((h | h) | h) | h) | h <;> exact rationalWeight_positive h

theorem tableProto_length {r : ℕ} (p : TablePattern r) : (tableProto p).length ≤ 3 := by
  cases p with
  | inl p => rcases p with ⟨g,h⟩; simp [tableProto]
  | inr q => simp [tableProto]

theorem fromDense_word_length (q : DenseInput) (a : WeightedWord) (ha : a ∈ fromDense q) :
    a.1.length ≤ 5 := by
  simp only [fromDense, emitFive, List.mem_append] at ha
  rcases ha with (((h | h) | h) | h) | h
  · obtain ⟨w, hw, rfl⟩ := (weighted_support _ _).mp h
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hw
    simp
  · obtain ⟨w, hw, rfl⟩ := (weighted_support _ _).mp h
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hw
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
    simp only [List.length_map]
    exact (tableProto_length p).trans (by decide)
  · obtain ⟨w, hw, rfl⟩ := (weighted_support _ _).mp h
    obtain ⟨p, hp, hm⟩ := List.mem_flatMap.mp hw
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
    simp [literalComm]
  · obtain ⟨w, hw, rfl⟩ := (weighted_support _ _).mp h
    obtain ⟨p, hp, hm⟩ := List.mem_flatMap.mp hw
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
    simp [literalMul, literalComm]
  · obtain ⟨w, hw, rfl⟩ := (weighted_support _ _).mp h
    obtain ⟨p, hp, hm⟩ := List.mem_flatMap.mp hw
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
    simp [literalPerm]

end HaltingLCS.NativeQuadraticFiveEmission

#print axioms HaltingLCS.NativeQuadraticFiveEmission.fromDense_law_total
#print axioms HaltingLCS.NativeQuadraticFiveEmission.fromDense_positive

#print axioms HaltingLCS.NativeQuadraticFiveEmission.fromDense_word_length
