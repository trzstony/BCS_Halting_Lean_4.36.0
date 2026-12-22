import NativeBasisParametricTableAnalytic

set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3500
open scoped BigOperators Matrix.Norms.Frobenius Topology

/-! Basis changes are safe only after the sampled tests have been
upgraded to uniform bounds. This is a defect bound, not an identification
of pushforward distributions. -/
namespace HaltingLCS.NativeBasisParametricAnalytic

open Matrix Filter Papers.LowTotalDegree.BCSHalting HaltingGroupWitness
open HaltingLCSExtendTable HaltingLCSRootWords
open HaltingLCS.LiteralTests HaltingLCS.NativeBasisParametricFive

noncomputable section
variable (T : Wang.TileSet) (r : ℕ) (hr : 4 < r)
variable {D : Type} [Fintype D] [DecidableEq D]
variable (U : Table r → unitary (Matrix D D ℂ)) (π : PairRepr (D := D) T r hr) (B : Bases T)

def transferBound : ℝ :=
  20 * rootMean T r hr U π B + tableBudget T r hr U π B +
  256 * commBudget T r hr U π B +
  (16 * multBudget T r hr U π B + 25 * (8 * Real.sqrt (256 * commBudget T r hr U π B))) +
  4 * permBudget T r hr U π B

variable [Nonempty D]

theorem other_defect_le (C : Bases T) (s : Trial C r hr) :
    rootDefect T r hr U π C s ≤ transferBound T r hr U π B := by
  have h₁ := rootMean_nonneg T r hr U π B
  have h₂ : 0 ≤ tableBudget T r hr U π B := by unfold tableBudget; positivity
  have h₃ := commBudget_nonneg T r hr U π B
  have h₄ : 0 ≤ multBudget T r hr U π B := by unfold multBudget; positivity
  have h₅ : 0 ≤ permBudget T r hr U π B := by unfold permBudget; positivity
  have h₆ := Real.sqrt_nonneg (256 * commBudget T r hr U π B)
  unfold transferBound
  rcases s with ⟨f,z⟩
  cases f
  · rw [rel_defect]
    have he := full_rel_sq T r hr U π B ((lawR C).run z)
    linarith only [he,h₂,h₃,h₄,h₅,h₆]
  · change rootDefect T r hr U π C ⟨.table,z⟩ ≤ _
    have he : rootDefect T r hr U π C ⟨.table,z⟩ = rootDefect T r hr U π B ⟨.table,z⟩ := by
      rcases z with ⟨g,k⟩ | q
      · rw [table_defect_side, table_defect_side]
      · rw [top_identification_defect, top_identification_defect]
    rw [he]
    have hp := table_pattern_sq T r hr U π B z
    linarith only [hp,h₁,h₃,h₄,h₅,h₆]
  · rcases z with ⟨q,a,b⟩
    rw [comm_defect]
    have he := full_comm_sq T r hr U π B q (secondRun C a) (secondRun C b)
    linarith only [he,h₁,h₂,h₄,h₅,h₆]
  · rcases z with ⟨q,a,b⟩
    rw [mul_defect]
    have he := full_mul_sq T r hr U π B q ((law₁ C).run a) ((law₁ C).run b)
    simp only [secondRun]
    linarith only [he,h₁,h₂,h₃,h₅]
  · rcases z with ⟨⟨σ,q⟩,a⟩
    rw [relabel_defect_side]
    have he := perm_uniform_sq T r hr U π B σ q ((law₁ C).run a)
    linarith only [he,h₁,h₂,h₃,h₄,h₆]

theorem other_mean_le (C : Bases T) :
    rootMean T r hr U π C ≤ transferBound T r hr U π B := by
  have hcast : (∑ s : Trial C r hr, (weight C r hr s : ℝ)) = 1 := by
    exact_mod_cast weight_sum C r hr
  calc
    _ ≤ ∑ s : Trial C r hr, (weight C r hr s : ℝ) * transferBound T r hr U π B :=
      Finset.sum_le_sum fun s _ =>
        mul_le_mul_of_nonneg_left (other_defect_le T r hr U π B C s)
          (Rat.cast_nonneg.mpr (weight_pos C r hr s).le)
    _ = _ := by rw [← Finset.sum_mul, hcast, one_mul]

def liftTable (mark : Finset (Fin T.length)) :
    JN T r hr mark → unitary (Matrix D D ℂ)
  | .inl (.inl g) => U g
  | _ => 1

theorem liftTable_decoded (mark : Finset (Fin T.length)) :
    LiteralTests.decodedName T r hr mark (liftTable T r hr U mark) π = decodedName T r hr U π := by
  funext x
  cases x <;> rfl

theorem default_mean_eq (mark : Finset (Fin T.length)) :
    LiteralTests.rootMean T r hr mark (liftTable T r hr U mark) π =
      rootMean T r hr U π (defaultBases T) := by
  unfold LiteralTests.rootMean LiteralTests.rootDefect
  rw [liftTable_decoded]
  rfl

theorem default_mean_le (mark : Finset (Fin T.length)) :
    LiteralTests.rootMean T r hr mark (liftTable T r hr U mark) π ≤
      transferBound T r hr U π B := by
  rw [default_mean_eq]
  exact other_mean_le T r hr U π B (defaultBases T)

section Limit
variable {ι : Type} (ω : Filter ι) (tiles : ι → Wang.TileSet)
variable (dim : ι → ℕ) (hd : ∀ i, 0 < dim i)
variable (table : ∀ i, Table r → unitary (Matrix (Fin (dim i)) (Fin (dim i)) ℂ))
variable (ρ : ∀ i, PairRepr (D := Fin (dim i)) (tiles i) r hr) (bases : ∀ i, Bases (tiles i))

theorem transferBound_tendsto
    (h : Tendsto (fun i => rootMean (tiles i) r hr (table i) (ρ i) (bases i)) ω (𝓝 0)) :
    Tendsto (fun i => transferBound (tiles i) r hr (table i) (ρ i) (bases i)) ω (𝓝 0) := by
  let m := fun i => rootMean (tiles i) r hr (table i) (ρ i) (bases i)
  have h₁ := h.const_mul (20 : ℝ)
  have h₂ : Tendsto (fun i => tableBudget (tiles i) r hr (table i) (ρ i) (bases i)) ω (𝓝 0) := by
    simpa only [tableBudget, mul_zero] using h.const_mul (5 * Fintype.card (TablePattern r) : ℝ)
  have hc : Tendsto (fun i => commBudget (tiles i) r hr (table i) (ρ i) (bases i)) ω (𝓝 0) := by
    simpa only [commBudget, mul_zero] using h.const_mul (5 * Fintype.card (Compat r hr) : ℝ)
  have h₃ : Tendsto (fun i => 256 * commBudget (tiles i) r hr (table i) (ρ i) (bases i)) ω (𝓝 0) := by
    simpa only [mul_zero] using hc.const_mul (256 : ℝ)
  have hm : Tendsto (fun i => multBudget (tiles i) r hr (table i) (ρ i) (bases i)) ω (𝓝 0) := by
    simpa only [multBudget, mul_zero] using h.const_mul (5 * Fintype.card (Chain r hr) : ℝ)
  have h₄ : Tendsto (fun i => Real.sqrt (256 * commBudget (tiles i) r hr (table i) (ρ i) (bases i)))
      ω (𝓝 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp h₃
  have h₅ : Tendsto (fun i => permBudget (tiles i) r hr (table i) (ρ i) (bases i)) ω (𝓝 0) := by
    simpa only [permBudget, mul_zero] using h.const_mul (5 * Fintype.card (Permutations r × Root r hr) : ℝ)
  have h₆ := ((h₁.add h₂).add h₃).add ((hm.const_mul (16 : ℝ)).add ((h₄.const_mul (8 : ℝ)).const_mul (25 : ℝ)))
  simpa only [transferBound, mul_zero, add_zero] using h₆.add (h₅.const_mul (4 : ℝ))

include hd in
theorem default_mean_tendsto (marks : ∀ i, Finset (Fin (tiles i).length))
    (h : Tendsto (fun i => rootMean (tiles i) r hr (table i) (ρ i) (bases i)) ω (𝓝 0)) :
    Tendsto (fun i => LiteralTests.rootMean (tiles i) r hr (marks i)
      (liftTable (tiles i) r hr (table i) (marks i)) (ρ i)) ω (𝓝 0) := by
  have hu (i : ι) : LiteralTests.rootMean (tiles i) r hr (marks i)
      (liftTable (tiles i) r hr (table i) (marks i)) (ρ i) ≤
      transferBound (tiles i) r hr (table i) (ρ i) (bases i) := by
    letI : Nonempty (Fin (dim i)) := ⟨⟨0,hd i⟩⟩
    exact default_mean_le (tiles i) r hr (table i) (ρ i) (bases i) (marks i)
  have hl (i : ι) : 0 ≤ LiteralTests.rootMean (tiles i) r hr (marks i)
      (liftTable (tiles i) r hr (table i) (marks i)) (ρ i) := by
    letI : Nonempty (Fin (dim i)) := ⟨⟨0,hd i⟩⟩
    rw [default_mean_eq]
    exact rootMean_nonneg _ _ _ _ _ _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (transferBound_tendsto r hr ω tiles dim table ρ bases h) hl hu

end Limit

end
end HaltingLCS.NativeBasisParametricAnalytic

#print axioms HaltingLCS.NativeBasisParametricAnalytic.other_defect_le
#print axioms HaltingLCS.NativeBasisParametricAnalytic.other_mean_le
#print axioms HaltingLCS.NativeBasisParametricAnalytic.default_mean_le
#print axioms HaltingLCS.NativeBasisParametricAnalytic.default_mean_tendsto
