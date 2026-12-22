module

public import Papers.LowTotalDegree.BCSHalting.CVYBitSampler
public import Mathlib.Algebra.GroupWithZero.Action.Units

/-! Exact changes of variables used by the CVY decoder. The hidden point
and the pointed outer point have uniform marginals via explicit bijections. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.CVY

theorem bitUniform_map_equiv {α β : Type} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] (e : α ≃ β) :
    (bitUniform α).map e = bitUniform β := by
  classical
  ext b
  rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · rw [ite_eq_left (e.apply_symm_apply b).symm, bitUniform_apply, bitUniform_apply,
      Fintype.card_congr e]
  · intro a ha
    exact ite_eq_right fun h => ha (e.injective (h.symm.trans (e.apply_symm_apply b).symm))

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {k m s : ℕ}

instance (l : LocalVerifierSampler.Line F s) : Nonempty {y : Point F s // y ∈ l.val} :=
  ⟨⟨LocalVerifierSampler.point l 0, LocalVerifierSampler.point_mem l 0⟩⟩

/-- Uniform parameters for the canonical parametrization are exactly uniform
points on the affine line, not just uniform in the ambient space on average. -/
noncomputable def bitLineParameterEquiv (l : LocalVerifierSampler.Line F s) :
    F ≃ {y : Point F s // y ∈ l.val} :=
  Equiv.ofBijective (fun t => ⟨LocalVerifierSampler.point l t, LocalVerifierSampler.point_mem l t⟩)
    ⟨fun _ _ hh => LocalVerifierSampler.point_injective l (congrArg Subtype.val hh), by
      intro y
      have hy := congrArg (fun w : Finset (Point F s) => y.val ∈ w)
        (LocalVerifierSampler.line_eq l)
      obtain ⟨t, ht⟩ := EndToEnd.mem_line.mp (Eq.mpr hy y.property)
      exact ⟨t, Subtype.ext ht⟩⟩

theorem bitLineParameter_uniform (l : LocalVerifierSampler.Line F s) :
    (bitUniform F).map (bitLineParameterEquiv l) = bitUniform {y : Point F s // y ∈ l.val} :=
  bitUniform_map_equiv (bitLineParameterEquiv l)

theorem hiddenProbeAlice (locations : Fin k → Point F m) (j : OuterQuestion F k m)
    (t : F) (z : Point F s) (u : NonzeroParameter F) :
    testAlice (testForDraw locations (.inr ((j, t, z), some u))) = .inr (j, t, z) :=
  rfl

theorem directProbeAlice (locations : Fin k → Point F m) (j : OuterQuestion F k m)
    (t : F) (z : Point F s) :
    testAlice (testForDraw locations (.inr ((j, t, z), none))) = .inr (j, t, z) := by
  rcases j with l | ⟨i, v⟩
  · rfl
  · by_cases ht : t = 0 <;> simp [testForDraw, testAlice, ht]

omit [DecidableEq F] in
/-- For fixed j,t and nonzero hidden u, the question y is uniform over the
inner ambient point space when z is uniform. -/
theorem hiddenProbe_uniform (t : F) (u : NonzeroParameter F) :
    (bitUniform (Point F s)).map (fun z => probePoint t z u.val) = bitUniform (Point F s) :=
  bitUniform_map_equiv ((Equiv.smulRight u.property).trans (Equiv.addLeft (momentPoint s t)))

/-- Given a designated location and a nonzero parameter, uniformly sampled
directions give a uniform outer point even though zero directions are retained. -/
theorem pointedOuter_uniform (locations : Fin k → Point F m) (i : Fin k)
    (t : NonzeroParameter F) :
    (bitUniform (Point F m)).map (fun v => outerPoint locations (.inr (i, v)) t.val) =
      bitUniform (Point F m) :=
  bitUniform_map_equiv ((Equiv.smulRight t.property).trans (Equiv.addLeft (locations i)))

end Papers.LowTotalDegree.BCSHalting.CVY
