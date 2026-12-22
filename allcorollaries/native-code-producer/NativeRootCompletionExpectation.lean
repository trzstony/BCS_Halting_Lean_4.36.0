import NativeCodeJoinedEmitter
import NativeCodeExtrasCorrect

/-! Exact uniform occurrences for the extra branch and exact expectation
under the completed half-Fourier/half-extra relator law. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace HaltingLCS.NativeCodeJoinedEmitter

open Papers.LowTotalDegree.BCSHalting CVY HaltingLCSCodeNamedPresentation
open CVYBase (Binary)
open HaltingLCS.NativeCodeWeightedJoin (expect value)
open HaltingLCS.NativeCodeScopedTags (Name scopeWord)
open scoped BigOperators

noncomputable section

theorem codeExtras_expect (p : RootPacket) (hw : NativeCodeExtras.Widths p.2.2.1)
    (c : HaltingLCS.NativeCodeScopedTags.Word → ℚ) :
    expect c (codeRows p).2 =
      (∑ i : ExtraIndex (NativeCodeExtras.labels p.2.2.1),
        c (scopeWord (p.1,NativeCodeExtras.encodedExtraWord p.2.2.1 i))) /
        Fintype.card (ExtraIndex (NativeCodeExtras.labels p.2.2.1)) := by
  obtain ⟨e,he⟩ := NativeCodeExtras.uniform_exact p.2.2.1 hw
  simp only [codeRows,scopeRows,he,expect,List.map_ofFn,Function.comp_def,List.sum_ofFn,value,Nat.cast_one]
  rw [Finset.sum_div]
  apply Fintype.sum_equiv e
  intro i
  ring

theorem codeExtras_mem (p : RootPacket) (hw : NativeCodeExtras.Widths p.2.2.1)
    (t : HaltingLCS.NativeCodeWeightedJoin.WeightedRow Name) (ht : t ∈ (codeRows p).2) :
    ∃ i : ExtraIndex (NativeCodeExtras.labels p.2.2.1),
      t.1 = scopeWord (p.1,NativeCodeExtras.encodedExtraWord p.2.2.1 i) ∧
        t.2 = (1,Fintype.card (ExtraIndex (NativeCodeExtras.labels p.2.2.1))) := by
  obtain ⟨e,he⟩ := NativeCodeExtras.uniform_exact p.2.2.1 hw
  simp only [codeRows,scopeRows,he,List.map_ofFn,Function.comp_def] at ht
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
  exact ⟨e i,rfl,rfl⟩

theorem complete_expect_exact {Γ S : Type} [Fintype Γ] [Fintype S] {n : ℕ}
    (g : Γ → Binary n) [Nonempty (ExtraIndex g)] (q : PMF S) (f : S → CVYFullWordWalk.Word Γ)
    (c : CVYFullWordWalk.Word (Generator g) → ℝ) :
    realExpect (completedLaw g (q.map f)) c =
      ((∑ s, (q s).toReal * c (liftWord g (f s))) +
        (∑ e : ExtraIndex g, c (extraWord g e)) / Fintype.card (ExtraIndex g)) / 2 := by
  classical
  let u := (q.map f).map (liftWord g)
  let v := (bitUniform (ExtraIndex g)).map (extraWord g)
  let K : Finset (CVYFullWordWalk.Word (Generator g)) :=
    Finset.univ.image (liftWord g ∘ f) ∪ Finset.univ.image (extraWord g)
  have hu : u.support ⊆ K := by
    intro w hw
    dsimp only [u] at hw
    rw [PMF.map_comp] at hw
    obtain ⟨s,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ s))
  have hv : v.support ⊆ K := by
    intro w hw
    obtain ⟨e,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ e))
  have hh : (completedLaw g (q.map f)).support ⊆ K := by
    intro w hw
    rw [completedLaw_support] at hw
    rcases hw with ⟨x,hx,rfl⟩ | ⟨e,rfl⟩
    · exact hu ((PMF.mem_support_map_iff _ _ _).mpr ⟨x,hx,rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ e))
  have hmass (w : CVYFullWordWalk.Word (Generator g)) :
      ((completedLaw g (q.map f)) w).toReal = (u w).toReal / 2 + (v w).toReal / 2 := by
    rw [completedLaw_apply]
    change ((2 : ENNReal)⁻¹ * u w + (2 : ENNReal)⁻¹ * v w).toReal = _
    rw [ENNReal.toReal_add
      (ENNReal.mul_ne_top (by norm_num) (PMF.apply_ne_top _ _))
      (ENNReal.mul_ne_top (by norm_num) (PMF.apply_ne_top _ _))]
    simp only [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofNat,div_eq_inv_mul]
  have he : realExpect (completedLaw g (q.map f)) c = (realExpect u c + realExpect v c) / 2 := by
    rw [realExpect_eq_sum_of_support _ _ K hh,realExpect_eq_sum_of_support _ _ K hu,
      realExpect_eq_sum_of_support _ _ K hv]
    simp only [hmass, add_mul, div_mul_eq_mul_div, Finset.sum_add_distrib]
    ring_nf
    exact congrArg₂ (· + ·)
      ((Finset.sum_mul K (fun x => (u x).toReal * c x) (1 / 2 : ℝ)).symm)
      ((Finset.sum_mul K (fun x => (v x).toReal * c x) (1 / 2 : ℝ)).symm)
  rw [he]
  have hu' : realExpect u c = ∑ s, (q s).toReal * c (liftWord g (f s)) := by
    dsimp only [u]
    rw [PMF.map_comp,realExpect_map_finite]
    rfl
  have hv' : realExpect v c = (∑ e : ExtraIndex g, c (extraWord g e)) / Fintype.card (ExtraIndex g) := by
    dsimp only [v]
    rw [realExpect_map_finite]
    simp only [bitUniform_apply,ENNReal.toReal_inv,ENNReal.toReal_natCast,← Finset.mul_sum,div_eq_inv_mul]
  rw [hu',hv']

/-- If the active Fourier list has the verified draw law, the two native
code branches have precisely the expectation of the completed presentation,
including every extra relation with its own original occurrence mass. -/
theorem codeRows_completed_cost (p : RootPacket) (hw : NativeCodeExtras.Widths p.2.2.1)
    [Nonempty (ExtraIndex (NativeCodeExtras.labels p.2.2.1))]
    {S : Type} [Fintype S] (q : PMF S) (w : S → CVYFullWordWalk.Word (Fin p.2.2.1.2.length))
    (f : Generator (NativeCodeExtras.labels p.2.2.1) → Name)
    (hs : ∀ g, HaltingLCS.NativeCodeScopedTags.scopeName (p.1,NativeCodeExtras.genOf p.2.2.1 g) = f g)
    (c : HaltingLCS.NativeCodeScopedTags.Word → ℚ)
    (hf : ((expect c (codeRows p).1 : ℚ) : ℝ) =
      ∑ s, (q s).toReal * ((c ((liftWord (NativeCodeExtras.labels p.2.2.1) (w s)).map (Prod.map f id)) : ℚ) : ℝ)) :
    realExpect (completedLaw (NativeCodeExtras.labels p.2.2.1) (q.map w))
      (fun v => ((c (v.map (Prod.map f id)) : ℚ) : ℝ)) =
      (((expect c (codeRows p).1 : ℚ) : ℝ) + ((expect c (codeRows p).2 : ℚ) : ℝ)) / 2 := by
  rw [complete_expect_exact, ← hf, codeExtras_expect p hw]
  push_cast
  have he (i : ExtraIndex (NativeCodeExtras.labels p.2.2.1)) :
      scopeWord (p.1,NativeCodeExtras.encodedExtraWord p.2.2.1 i) =
        (extraWord (NativeCodeExtras.labels p.2.2.1) i).map (Prod.map f id) := by
    simp only [scopeWord,NativeCodeExtras.encodedExtraWord,List.map_map,Function.comp_def,Prod.map_apply,id_eq,hs]
    rfl
  simp only [he]


end
end HaltingLCS.NativeCodeJoinedEmitter

#print axioms HaltingLCS.NativeCodeJoinedEmitter.codeExtras_expect
#print axioms HaltingLCS.NativeCodeJoinedEmitter.complete_expect_exact

#print axioms HaltingLCS.NativeCodeJoinedEmitter.codeRows_completed_cost
