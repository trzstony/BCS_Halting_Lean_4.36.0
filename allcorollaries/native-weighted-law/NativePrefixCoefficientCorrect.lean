import NativePrefixCoefficientKernel

set_option maxHeartbeats 700000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency true

namespace HaltingLCS.NativePrefixCoefficients

open HaltingLCS.NativeWordArrays HaltingLCS.NativeCoefficientRows
open HaltingLCS.NativeRelatorSyntax HaltingLCS.NativeCoefficientProduct
open HaltingLCS.DetectingSupport
open Papers.LowTotalDegree.BCSHalting

attribute [local irreducible] words monomials oneRow variableRow multiply value

def runStack (m : ℕ) (c : Code) (s : Stack) : Stack :=
  c.reverse.foldl (step m) s

private theorem runStack_cons (m : ℕ) (t : Token) (c : Code) (s : Stack) :
    runStack m (t :: c) s = step m (runStack m c s) t := by
  simp only [runStack, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem runStack_append (m : ℕ) (c₁ c₂ : Code) (s : Stack) :
    runStack m (c₁ ++ c₂) s = runStack m c₁ (runStack m c₂ s) := by
  simp only [runStack, List.reverse_append, List.foldl_append]

private theorem step_add (m : ℕ) (a b : Row) (s : Stack) (o : ℕ) (ho : o = 2 ∨ o = 3) :
    step m (a :: b :: s) (tok o) = (a.zipWith Bool.xor b) :: s := by
  rcases ho with rfl | rfl <;> rfl

private theorem step_mul (m : ℕ) (a b : Row) (s : Stack) :
    step m (a :: b :: s) (tok 4) = multiply m a b :: s := rfl

theorem runStack_exact {m : ℕ} (p : RelatorExpr (TilingGenerator m)) (h : degree p ≤ 8) (s : Stack) :
    ∃ r, runStack m (expr p) s = r :: s ∧ Supports m (degree p) r ∧ value m r = wordEval p := by
  induction p generalizing s with
  | one =>
    exact ⟨oneRow m, rfl, supports_one m, value_one m⟩
  | var g =>
    exact ⟨variableRow m (genCode g), rfl, supports_variable m _, value_variable g⟩
  | add a b ia ib =>
    change max (degree a) (degree b) ≤ 8 at h
    obtain ⟨br, hb, hbs, hbv⟩ := ib ((Nat.le_max_right ..).trans h) s
    obtain ⟨ar, ha, has, hav⟩ := ia ((Nat.le_max_left ..).trans h) (br::s)
    refine ⟨ar.zipWith Bool.xor br, ?_, supports_xor has hbs, ?_⟩
    · rw [expr, add, runStack_cons, runStack_append, hb, ha, step_add m _ _ _ _ (Or.inl rfl)]
    · rw [value_xor has.1 hbs.1, hav, hbv] <;> rfl
  | sub a b ia ib =>
    change max (degree a) (degree b) ≤ 8 at h
    obtain ⟨br, hb, hbs, hbv⟩ := ib ((Nat.le_max_right ..).trans h) s
    obtain ⟨ar, ha, has, hav⟩ := ia ((Nat.le_max_left ..).trans h) (br::s)
    refine ⟨ar.zipWith Bool.xor br, ?_, supports_xor has hbs, ?_⟩
    · rw [expr, sub, runStack_cons, runStack_append, hb, ha, step_add m _ _ _ _ (Or.inr rfl)]
    · rw [value_xor has.1 hbs.1, hav, hbv]
      change wordEval a + wordEval b = wordEval a - wordEval b
      apply MonoidAlgebra.coeff_injective
      apply Finsupp.ext
      intro j
      simp only [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_neg,
        Finsupp.add_apply, Finsupp.sub_apply, Finsupp.neg_apply, sub_eq_add_neg,
        ZMod.neg_eq_self_mod_two]
  | mul a b ia ib =>
    change degree a + degree b ≤ 8 at h
    obtain ⟨br, hb, hbs, hbv⟩ := ib (by omega) s
    obtain ⟨ar, ha, has, hav⟩ := ia (by omega) (br::s)
    refine ⟨multiply m ar br, ?_, supports_multiply has hbs, ?_⟩
    · rw [expr, mul, runStack_cons, runStack_append, hb, ha, step_mul]
    · rw [value_multiply has hbs h, hav, hbv] <;> rfl

theorem evalRow_exact {m : ℕ} (p : RelatorExpr (TilingGenerator m)) (h : degree p ≤ 8) :
    value m (evalRow (m, expr p)) = wordEval p := by
  obtain ⟨r, hrun, _, hv⟩ := runStack_exact p h []
  change value m ((runStack m (expr p) []).getD 0 []) = _
  rw [hrun]
  exact hv

theorem evalRow_width {m : ℕ} (p : RelatorExpr (TilingGenerator m)) (h : degree p ≤ 8) :
    (evalRow (m, expr p)).length = width m := by
  obtain ⟨r, hrun, hr, _⟩ := runStack_exact p h []
  change ((runStack m (expr p) []).getD 0 []).length = width m
  rw [hrun]
  exact hr.1

open HaltingLCS.DesignatedCorner HaltingLCS.RelatorFidelity in
theorem denseOutput_exact (T : Wang.TileSet) (mark : Finset (Fin T.length)) :
    let out := denseOutput (T.length, emit (pack T mark))
    out.1 = width T.length ∧
      out.2.1.map (value T.length) = (tilingRelators T).map wordEval ∧
      value T.length out.2.2 = wordEval (markExpression mark) := by
  rw [emit_agree]
  refine ⟨rfl, ?_, evalRow_exact _ ((degree_mark_le mark).trans (show 2 ≤ 8 by decide))⟩
  simp only [denseOutput, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro p hp
  exact evalRow_exact p ((degree_tiling_le T p hp).trans (show 6 ≤ 8 by decide))

open HaltingLCS.DesignatedCorner HaltingLCS.RelatorFidelity in
theorem denseOutput_widths (T : Wang.TileSet) (mark : Finset (Fin T.length)) :
    let out := denseOutput (T.length, emit (pack T mark))
    out.1 = width T.length ∧
      (∀ r ∈ out.2.1, r.length = out.1) ∧ out.2.2.length = out.1 := by
  rw [emit_agree]
  refine ⟨rfl, ?_, evalRow_width _ ((degree_mark_le mark).trans (show 2 ≤ 8 by decide))⟩
  simp only [denseOutput, List.map_map, Function.comp_def, List.mem_map]
  rintro r ⟨p, hp, rfl⟩
  exact evalRow_width p ((degree_tiling_le T p hp).trans (show 6 ≤ 8 by decide))

end HaltingLCS.NativePrefixCoefficients


#print axioms HaltingLCS.NativePrefixCoefficients.evalRow_exact
#print axioms HaltingLCS.NativePrefixCoefficients.denseOutput_exact
#print axioms HaltingLCS.NativePrefixCoefficients.denseOutput_widths
