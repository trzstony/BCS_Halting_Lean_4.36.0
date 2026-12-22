module

public import Papers.LowTotalDegree.BCSHalting.CanonicalVerifierLines

/-! A change of affine parametrization preserves the uniform punctured
linearity test exactly. It changes only that line's private slope names. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.VerifierLineChange

open ThreeVariableVerifierCore LocalVerifierSampler
open CanonicalVerifierLines (pointLabel second)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n q : ℕ}

structure Change (e : F ≃ Fin q) (l : Line F n) where
  scale : F
  shift : F
  scale_pos : scale ≠ 0
  base_eq : CanonicalVerifierLines.base e l = base l + shift • direction l
  step_eq : CanonicalVerifierLines.step e l = scale • direction l

theorem exists_change (e : F ≃ Fin q) (l : Line F n) : Nonempty (Change e l) := by
  have h₀ := CanonicalVerifierLines.base_mem e l
  have h₁ := CanonicalVerifierLines.second_mem e l
  rw [← LocalVerifierSampler.line_eq l] at h₀ h₁
  obtain ⟨β, hβ⟩ := EndToEnd.mem_line.mp h₀
  obtain ⟨γ, hγ⟩ := EndToEnd.mem_line.mp h₁
  have he : CanonicalVerifierLines.step e l = (γ - β) • direction l := by
    rw [CanonicalVerifierLines.step, ← hβ, ← hγ, add_sub_add_left_eq_sub, sub_smul]
  refine ⟨⟨γ - β, β, ?_, hβ.symm, he⟩⟩
  intro hz
  exact CanonicalVerifierLines.step_ne_zero e l (by rw [he, hz, zero_smul])

noncomputable def changeOf (e : F ≃ Fin q) (l : Line F n) : Change e l :=
  Classical.choice (exists_change e l)

def maskMap (α β : F) (hα : α ≠ 0) : (F × F) ≃ (F × F) where
  toFun a := (a.1, β * a.1 + α * a.2)
  invFun a := (a.1, (a.2 - β * a.1) / α)
  left_inv a := by
    refine Prod.ext rfl ?_
    change (β * a.1 + α * a.2 - β * a.1) / α = a.2
    field_simp
    ring
  right_inv a := by
    refine Prod.ext rfl ?_
    change β * a.1 + α * ((a.2 - β * a.1) / α) = a.2
    field_simp
    ring

omit [Fintype F] [DecidableEq F] in
theorem maskMap_zero (α β : F) (hα : α ≠ 0) : maskMap α β hα 0 = 0 := by
  simp [maskMap]

omit [Fintype F] [DecidableEq F] in
theorem maskMap_add (α β : F) (hα : α ≠ 0) (a b : F × F) :
    maskMap α β hα (a + b) = maskMap α β hα a + maskMap α β hα b := by
  refine Prod.ext rfl ?_
  change β * (a.1 + b.1) + α * (a.2 + b.2) = _
  simp only [Prod.snd_add, maskMap, Equiv.coe_fn_mk]
  ring

def indexMap (α β : F) (hα : α ≠ 0) : Index F ≃ Index F :=
  (maskMap α β hα).subtypeEquiv (fun a => by
    constructor
    · intro ha hm
      exact ha ((maskMap α β hα).injective (hm.trans (maskMap_zero α β hα).symm))
    · intro hm ha
      exact hm (ha.symm ▸ maskMap_zero α β hα))

def pairMap (α β : F) (hα : α ≠ 0) : DistinctPair F ≃ DistinctPair F :=
  ((indexMap α β hα).prodCongr (indexMap α β hα)).subtypeEquiv
    (fun _ => (not_congr (indexMap α β hα).injective.eq_iff).symm)

omit [Fintype F] [DecidableEq F] in
theorem entry_map [CharP F 2] (α β : F) (hα : α ≠ 0) (p : DistinctPair F) (i : Fin 3) :
    entry (pairMap α β hα p) i = indexMap α β hα (entry p i) := by
  fin_cases i
  · rfl
  · rfl
  · apply Subtype.ext
    exact (maskMap_add α β hα p.val.1.val p.val.2.val).symm

def slopeMap (α : F) (hα : α ≠ 0) : TraceIndex F ≃ TraceIndex F where
  toFun w := ⟨α * w.val, mul_ne_zero hα w.property⟩
  invFun w := ⟨w.val / α, div_ne_zero w.property hα⟩
  left_inv w := Subtype.ext (mul_div_cancel_left₀ w.val hα)
  right_inv w := Subtype.ext (mul_div_cancel₀ w.val hα)

theorem address_map {e : F ≃ Fin q} {l : Line F n} (W : Change e l) (a : Index F) :
    LocalVerifierSampler.address l (indexMap W.scale W.shift W.scale_pos a) =
      Sum.map id (slopeMap W.scale W.scale_pos) (CanonicalVerifierLines.address e l a) := by
  by_cases hr : a.val.1 = 0
  · have h₁ : (indexMap W.scale W.shift W.scale_pos a).val.1 = 0 := hr
    have h₂ : (indexMap W.scale W.shift W.scale_pos a).val.2 = W.scale * a.val.2 := by
      change W.shift * a.val.1 + W.scale * a.val.2 = _
      rw [hr, mul_zero, zero_add]
    simp only [LocalVerifierSampler.address, CanonicalVerifierLines.address, dite_eq_left h₁,
      dite_eq_left hr, Sum.map_inr, slopeMap, Equiv.coe_fn_mk, Sum.inr.injEq]
    exact Subtype.ext h₂
  · have h₁ : (indexMap W.scale W.shift W.scale_pos a).val.1 ≠ 0 := hr
    simp only [LocalVerifierSampler.address, CanonicalVerifierLines.address, dite_eq_right h₁,
      dite_eq_right hr, Sum.map_inl, id_eq, Sum.inl.injEq]
    refine Prod.ext ?_ (Subtype.ext rfl)
    change LocalVerifierSampler.point l ((W.shift * a.val.1 + W.scale * a.val.2) / a.val.1) =
      CanonicalVerifierLines.point e l (a.val.2 / a.val.1)
    unfold LocalVerifierSampler.point CanonicalVerifierLines.point
    rw [W.base_eq, W.step_eq, ← smul_assoc, add_assoc, ← add_smul]
    congr 2
    change (W.shift * a.val.1 + W.scale * a.val.2) / a.val.1 =
      W.shift + (a.val.2 / a.val.1) * W.scale
    field_simp

end Papers.LowTotalDegree.BCSHalting.VerifierLineChange
