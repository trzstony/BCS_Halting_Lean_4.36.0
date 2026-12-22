import BinaryCoefficientSpaces
import DesignatedCorner

/-! Keep the actual marked input circuits in the manuscript's truncated
free algebra, before imposing any of the relators. -/

namespace HaltingLCS.DetectingSupport

open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.DesignatedCorner
open RelatorExpr

def degree {G : Type} : RelatorExpr G → ℕ
  | .one => 0
  | .var _ => 1
  | .add a b | .sub a b => max (degree a) (degree b)
  | .mul a b => degree a + degree b

@[local simp] theorem degree_one {G : Type} : degree (1 : RelatorExpr G) = 0 := rfl
@[local simp] theorem degree_zero {G : Type} : degree (0 : RelatorExpr G) = 0 := rfl
@[local simp] theorem degree_add {G : Type} (a b : RelatorExpr G) : degree (a+b) = max (degree a) (degree b) := rfl
@[local simp] theorem degree_sub {G : Type} (a b : RelatorExpr G) : degree (a-b) = max (degree a) (degree b) := rfl
@[local simp] theorem degree_mul {G : Type} (a b : RelatorExpr G) : degree (a*b) = degree a + degree b := rfl

theorem degree_sum_le {G : Type} (l : List (RelatorExpr G)) (d : ℕ)
    (h : ∀ a ∈ l, degree a ≤ d) : degree (RelatorExpr.sum l) ≤ d := by
  induction l with
  | nil => exact Nat.zero_le d
  | cons a l ih =>
    exact max_le (h a List.mem_cons_self)
      (ih fun p hp => h p (List.mem_cons_of_mem _ hp))

theorem degree_mark_le {T : Wang.TileSet} (mark : Finset (Fin T.length)) :
    degree (markExpression mark) ≤ 2 := by
  unfold markExpression
  apply degree_sum_le
  intro a ha
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
  exact Nat.le_refl 2

theorem degree_tiling_le (T : Wang.TileSet) (a : RelatorExpr (TilingGenerator T.length))
    (h : a ∈ tilingRelators T) : degree a ≤ 6 := by
  classical
  simp only [tilingRelators, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_map] at h
  have hsum : degree (RelatorExpr.sum ((List.finRange T.length).map
      (fun i => var (.q i : TilingGenerator T.length)))) ≤ 1 := by
    apply degree_sum_le
    intro p hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    exact le_rfl
  have hsum6 := hsum.trans (by decide : 1 ≤ 6)
  aesop (add safe cases Or) (add safe cases Exists) (add safe cases And)
    (add simp degree)

theorem coefficients_mono {G : Type} {d e : ℕ} (h : d ≤ e) :
    coefficients G d ≤ coefficients G e := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w, hw, rfl⟩
  exact word_mem_coefficients w (hw.trans h)

noncomputable def wordEval {G : Type} (p : RelatorExpr G) : BinaryAlgebra G :=
  p.eval (fun x => wordElement [x])

theorem wordEval_mem {G : Type} (p : RelatorExpr G) : wordEval p ∈ coefficients G (degree p) := by
  induction p with
  | one =>
    change wordElement ([] : List G) ∈ coefficients G 0
    exact word_mem_coefficients _ le_rfl
  | var x => exact word_mem_coefficients [x] le_rfl
  | add a b ha hb =>
    exact (coefficients G _).add_mem (coefficients_mono (Nat.le_max_left _ _) ha)
      (coefficients_mono (Nat.le_max_right _ _) hb)
  | sub a b ha hb =>
    exact (coefficients G _).sub_mem (coefficients_mono (Nat.le_max_left _ _) ha)
      (coefficients_mono (Nat.le_max_right _ _) hb)
  | mul a b ha hb => exact coefficient_mul_mem ⟨_, ha⟩ ⟨_, hb⟩

theorem polynomial_wordEval {G : Type} (p : RelatorExpr G) :
    FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ZMod 2) (X := G) p.polynomial =
      wordEval p := by
  change FreeAlgebra.lift (ZMod 2) (fun x => MonoidAlgebra.of (ZMod 2) (FreeMonoid G)
    (FreeMonoid.of x)) p.polynomial = _
  rw [RelatorExpr.lift_polynomial]
  rfl

theorem literal_tiling_in_V1 (T : Wang.TileSet) (p : RelatorExpr (TilingGenerator T.length))
    (hp : p ∈ tilingRelators T) : wordEval p ∈ coefficients _ 8 :=
  coefficients_mono ((degree_tiling_le T p hp).trans (by decide : 6 ≤ 8)) (wordEval_mem p)

theorem literal_marker_in_V1 {T : Wang.TileSet} (mark : Finset (Fin T.length)) :
    wordEval (markExpression mark) ∈ coefficients _ 8 :=
  coefficients_mono ((degree_mark_le mark).trans (by decide : 2 ≤ 8)) (wordEval_mem _)

/-- List exactly the native circuit's subexpressions, retaining occurrences. -/
def gates {G : Type} : RelatorExpr G → List (RelatorExpr G)
  | .one => [.one]
  | .var v => [.var v]
  | .add a b => .add a b :: (gates a ++ gates b)
  | .sub a b => .sub a b :: (gates a ++ gates b)
  | .mul a b => .mul a b :: (gates a ++ gates b)

theorem gate_degree_le {G : Type} (p q : RelatorExpr G) (h : q ∈ gates p) :
    degree q ≤ degree p := by
  induction p with
  | one =>
    have hq : q = .one := by simpa [gates] using h
    rw [hq]
  | var v =>
    have hq : q = .var v := by simpa [gates] using h
    rw [hq]
  | add a b ha hb =>
    simp only [gates, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · exact le_rfl
    · exact (ha h).trans (Nat.le_max_left _ _)
    · exact (hb h).trans (Nat.le_max_right _ _)
  | sub a b ha hb =>
    simp only [gates, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · exact le_rfl
    · exact (ha h).trans (Nat.le_max_left _ _)
    · exact (hb h).trans (Nat.le_max_right _ _)
  | mul a b ha hb =>
    simp only [gates, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · exact le_rfl
    · exact (ha h).trans (Nat.le_add_right _ _)
    · exact (hb h).trans (Nat.le_add_left _ _)

/-- Every gate of every actual circuit, rather than just the circuit
output, is in the length-eight coefficient space. -/
theorem literal_gates_in_V1 {T : Wang.TileSet} (mark : Finset (Fin T.length))
    (p q : RelatorExpr (TilingGenerator T.length))
    (hp : p ∈ markExpression mark :: tilingRelators T) (hq : q ∈ gates p) :
    wordEval q ∈ coefficients _ 8 := by
  have hl : degree p ≤ 8 := by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact (degree_mark_le mark).trans (by decide)
    · exact (degree_tiling_le T p hp).trans (by decide)
  exact coefficients_mono ((gate_degree_le p q hq).trans hl) (wordEval_mem q)

noncomputable def literalRelatorVector (T : Wang.TileSet)
    (p : {p // p ∈ tilingRelators T}) : coefficients (TilingGenerator T.length) 8 :=
  ⟨wordEval p.val, literal_tiling_in_V1 T p.val p.property⟩

noncomputable def literalRelatorSpan (T : Wang.TileSet) :
    Submodule (ZMod 2) (coefficients (TilingGenerator T.length) 8) :=
  Submodule.span (ZMod 2) (Set.range (literalRelatorVector T))

noncomputable def literalMarker {T : Wang.TileSet} (mark : Finset (Fin T.length)) :
    coefficients (TilingGenerator T.length) 8 :=
  ⟨wordEval (markExpression mark), literal_marker_in_V1 mark⟩

/-- The finite-model map kills the precise `R₀rel` sampling space before
taking any quotient, and not just a list of compressed test words. -/
theorem kills_literal_span {B : Type*} [Ring B] [Algebra (ZMod 2) B]
    (T : Wang.TileSet) (φ : FreeAlgebra (ZMod 2) (TilingGenerator T.length) →ₐ[ZMod 2] B)
    (hφ : ∀ p ∈ tilingRelators T, φ p.polynomial = 0) :
    let f := φ.comp FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm.toAlgHom
    ∀ a ∈ literalRelatorSpan T, f (a : BinaryAlgebra (TilingGenerator T.length)) = 0 := by
  let f := φ.comp FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm.toAlgHom
  have h : literalRelatorSpan T ≤ LinearMap.ker
      (f.toLinearMap.comp (coefficients (TilingGenerator T.length) 8).subtype) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p, rfl⟩
    change φ (FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm (wordEval p.val)) = 0
    rw [← polynomial_wordEval, AlgEquiv.symm_apply_apply]
    exact hφ p.val p.property
  exact fun a ha => h ha

theorem literal_marker_value {B : Type*} [Ring B] [Algebra (ZMod 2) B]
    {T : Wang.TileSet} (mark : Finset (Fin T.length))
    (φ : FreeAlgebra (ZMod 2) (TilingGenerator T.length) →ₐ[ZMod 2] B) :
    φ (FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm ((literalMarker mark).val)) =
      φ (markExpression mark).polynomial := by
  change φ (FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm (wordEval (markExpression mark))) = _
  rw [← polynomial_wordEval, AlgEquiv.symm_apply_apply]

end HaltingLCS.DetectingSupport
