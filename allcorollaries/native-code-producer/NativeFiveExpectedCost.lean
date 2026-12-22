import NativeLiteralFiveOccurrenceLaw

/-! The weighted native list and the typed five-family law give the
same expectation for every rational word cost, before any words
are coalesced. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 850000
namespace HaltingLCS.NativeLiteralFiveOccurrenceLaw

open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.LiteralTests HaltingLCS.NativeLiteralSampleOccurrences
open HaltingLCS.NativeLiteralFiveEmission HaltingLCS.NativeBasisParametricFive
open HaltingLCS.NativeLiteralBasisBridge
open HaltingLCS.NativeCoefficientRows (Row)
open scoped BigOperators

noncomputable section

variable {T : Wang.TileSet} (b : Bases T) (r : ℕ) (hr : 4 < r)
local notation "S" => Seeds r hr (SeedsR b) (Seeds₁ b) (Seeds₂ b)

theorem branch_cost_exact (f : Family) (c : WireWord → ℚ) :
    ((weighted (canonicalBranch T r hr b f)).map fun w => rationalWeight w * c w.1).sum =
      ∑ s : S f, weight b r hr ⟨f,s⟩ * c (wireWord b r hr ⟨f,s⟩) := by
  let n := Fintype.card (S f)
  let e : Fin n ≃ S f := (Fintype.equivFin (S f)).symm
  let g (s : S f) := weight b r hr ⟨f,s⟩ * c (wireWord b r hr ⟨f,s⟩)
  change _ = ∑ s, g s
  rw [weighted]
  simp only [canonicalBranch,allSeeds,List.map_ofFn,Function.comp_def,List.sum_ofFn]
  apply Fintype.sum_equiv e
  intro i
  have he := congrArg (fun q : ℚ => q * c (wireWord b r hr ⟨f,e i⟩))
    (canonical_weight T r hr b f (e i))
  simpa only [canonicalBranch,allSeeds,e,g,List.length_map,List.length_ofFn] using he

theorem canonical_cost_exact (c : WireWord → ℚ) :
    ((canonicalWeighted T r hr b).map fun w => rationalWeight w * c w.1).sum =
      ∑ s : Trial b r hr, weight b r hr s * c (wireWord b r hr s) := by
  rw [Fintype.sum_sigma]
  simp only [canonicalWeighted,List.map_append,List.sum_append,branch_cost_exact]
  let g (f : Family) := ∑ x : S f, weight b r hr ⟨f,x⟩ * c (wireWord b r hr ⟨f,x⟩)
  change g .rel + g .table + g .comm + g .mul + g .perm = ∑ f, g f
  rw [← Fintype.sum_equiv familyEquiv (g ∘ familyEquiv) g (fun _ => rfl)]
  simp only [Function.comp_def,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change _ = g .rel + (g .table + (g .comm + (g .mul + g .perm)))
  ac_rfl

theorem dense_cost_exact (rs : List Row) (hw : ∀ x ∈ rs, x.length = firstWidth T)
    (he : CorrectRows T rs) (c : WireWord → ℚ) :
    ((fromDense (count T,rs)).map fun w => rationalWeight w * c w.1).sum =
      ∑ s : Trial (nativeBases T rs hw he) manuscriptRank manuscriptRank_gt,
        weight (nativeBases T rs hw he) manuscriptRank manuscriptRank_gt s *
          c (wireWord (nativeBases T rs hw he) manuscriptRank manuscriptRank_gt s) := by
  exact (nativeWeighted_expect T rs hw he manuscriptRank manuscriptRank_gt c).trans
    (canonical_cost_exact (nativeBases T rs hw he) manuscriptRank manuscriptRank_gt c)

end
end HaltingLCS.NativeLiteralFiveOccurrenceLaw

#print axioms HaltingLCS.NativeLiteralFiveOccurrenceLaw.dense_cost_exact
