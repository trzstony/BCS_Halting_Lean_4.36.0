import NativeQuadraticDenseKernel
import NativeQuadraticSyntax

set_option maxHeartbeats 700000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency true

namespace HaltingLCS.NativeQuadraticDense

open HaltingLCS.NativeWordArrays HaltingLCS.NativeCoefficientRows
open HaltingLCS.NativeRelatorSyntax HaltingLCS.NativeCoefficientProduct
open HaltingLCS.DetectingSupport
open HaltingLCS.NativeQuadratic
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

theorem runStack_exact {m : ℕ} (p : RelatorExpr (Letter (Fin m))) (h : degree p ≤ 2) (s : Stack) :
    ∃ r, runStack m (encodeExpr p) s = r :: s ∧ Supports m (degree p) r ∧ value m r = wordEval p := by
  induction p generalizing s with
  | one =>
    exact ⟨oneRow m, rfl, supports_one m, value_one m⟩
  | var g =>
    exact ⟨variableRow m (genCode g), rfl, supports_variable m _, value_variable g⟩
  | add a b ia ib =>
    change max (degree a) (degree b) ≤ 2 at h
    obtain ⟨br, hb, hbs, hbv⟩ := ib ((Nat.le_max_right ..).trans h) s
    obtain ⟨ar, ha, has, hav⟩ := ia ((Nat.le_max_left ..).trans h) (br::s)
    refine ⟨ar.zipWith Bool.xor br, ?_, supports_xor has hbs, ?_⟩
    · rw [encodeExpr, add, runStack_cons, runStack_append, hb, ha, step_add m _ _ _ _ (Or.inl rfl)]
    · rw [value_xor has.1 hbs.1, hav, hbv] <;> rfl
  | sub a b ia ib =>
    change max (degree a) (degree b) ≤ 2 at h
    obtain ⟨br, hb, hbs, hbv⟩ := ib ((Nat.le_max_right ..).trans h) s
    obtain ⟨ar, ha, has, hav⟩ := ia ((Nat.le_max_left ..).trans h) (br::s)
    refine ⟨ar.zipWith Bool.xor br, ?_, supports_xor has hbs, ?_⟩
    · rw [encodeExpr, sub, runStack_cons, runStack_append, hb, ha, step_add m _ _ _ _ (Or.inr rfl)]
    · rw [value_xor has.1 hbs.1, hav, hbv]
      change wordEval a + wordEval b = wordEval a - wordEval b
      apply MonoidAlgebra.coeff_injective
      apply Finsupp.ext
      intro j
      simp only [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_neg,
        Finsupp.add_apply, Finsupp.sub_apply, Finsupp.neg_apply, sub_eq_add_neg,
        ZMod.neg_eq_self_mod_two]
  | mul a b ia ib =>
    change degree a + degree b ≤ 2 at h
    obtain ⟨br, hb, hbs, hbv⟩ := ib (by omega) s
    obtain ⟨ar, ha, has, hav⟩ := ia (by omega) (br::s)
    refine ⟨multiply m ar br, ?_, supports_multiply has hbs, ?_⟩
    · rw [encodeExpr, mul, runStack_cons, runStack_append, hb, ha, step_mul]
    · rw [value_multiply has hbs h, hav, hbv] <;> rfl

theorem evalRow_exact {m : ℕ} (p : RelatorExpr (Letter (Fin m))) (h : degree p ≤ 2) :
    value m (evalRow (m, encodeExpr p)) = wordEval p := by
  obtain ⟨r, hrun, _, hv⟩ := runStack_exact p h []
  change value m ((runStack m (encodeExpr p) []).getD 0 []) = _
  rw [hrun]
  exact hv

theorem evalRow_width {m : ℕ} (p : RelatorExpr (Letter (Fin m))) (h : degree p ≤ 2) :
    (evalRow (m, encodeExpr p)).length = width m := by
  obtain ⟨r, hrun, hr, _⟩ := runStack_exact p h []
  change ((runStack m (encodeExpr p) []).getD 0 []).length = width m
  rw [hrun]
  exact hr.1


end HaltingLCS.NativeQuadraticDense
#print axioms HaltingLCS.NativeQuadraticDense.evalRow_exact
#print axioms HaltingLCS.NativeQuadraticDense.evalRow_width
