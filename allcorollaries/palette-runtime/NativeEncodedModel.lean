import NativeTilingPrefix

/-! Interpret the emitted prefix tokens directly. The exact finite model
statement below mentions only the native output, not a separate AST. -/

namespace HaltingLCS.NativeEncodedModel

open Turing
open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.NativeRelatorSyntax HaltingLCS.NativeTilingPrefix

def push {R : Type} [Ring R] (f : GeneratorCode → R) : Token → List R → List R
  | (0, _), stk => 1 :: stk
  | (1, g), stk => f g :: stk
  | (2, _), a :: b :: stk => (a + b) :: stk
  | (3, _), a :: b :: stk => (a - b) :: stk
  | (4, _), a :: b :: stk => (a * b) :: stk
  | _, stk => stk

def value {R : Type} [Ring R] (f : GeneratorCode → R) (p : Code) : R :=
  (p.foldr (push f) []).headD 0

theorem foldr_expr {n : ℕ} {R : Type} [Ring R] (f : GeneratorCode → R)
    (p : RelatorExpr (TilingGenerator n)) (stk : List R) :
    (expr p).foldr (push f) stk = p.eval (f ∘ genCode) :: stk := by
  induction p generalizing stk with
  | one => rfl
  | var => rfl
  | add a b ha hb =>
      simp only [expr, add, List.foldr_cons, List.foldr_append, hb, ha, push, tok,
        RelatorExpr.eval]
  | sub a b ha hb =>
      simp only [expr, sub, List.foldr_cons, List.foldr_append, hb, ha, push, tok,
        RelatorExpr.eval]
  | mul a b ha hb =>
      simp only [expr, mul, List.foldr_cons, List.foldr_append, hb, ha, push, tok,
        RelatorExpr.eval]

theorem value_expr {n : ℕ} {R : Type} [Ring R] (f : GeneratorCode → R)
    (p : RelatorExpr (TilingGenerator n)) : value f (expr p) = p.eval (f ∘ genCode) := by
  simp only [value, foldr_expr, List.headD_cons]

theorem genCode_injective (n : ℕ) : Function.Injective (genCode (n := n)) := by
  intro a b h
  cases a <;> cases b <;> simp [genCode, Fin.val_inj] at h <;> simp [*]

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ] {nq ns : ℕ}

theorem halts_iff_encoded_model (M : TM0.Machine Γ Λ) (eq : Λ ≃ Fin nq)
    (es : Γ ≃ Fin ns) (xs : List Γ) :
    let out := run M eq es (xs.map fun a => (es a).val)
    (TM0.eval M xs).Dom ↔
      ∃ (R : Type) (_ : Ring R) (_ : Algebra (ZMod 2) R) (_ : Finite R)
        (f : GeneratorCode → R), value f out.2 ≠ 0 ∧ ∀ p ∈ out.1, value f p = 0 := by
  dsimp only
  rw [run_eq_tiling_relators M eq es xs, halts_iff_finite_model M eq es xs]
  let T := tiles M eq es xs
  constructor
  · rintro ⟨R, hR, hA, hF, φ, hw, hr⟩
    let g : TilingGenerator T.length → R := φ ∘ FreeAlgebra.ι (ZMod 2)
    let f : GeneratorCode → R := Function.extend genCode g (fun _ => 0)
    have he : f ∘ genCode = g := by
      funext i
      change Function.extend genCode g (fun _ => (0 : R)) (genCode i) = g i
      exact (genCode_injective T.length).extend_apply g (fun _ => (0 : R)) i
    have hf : FreeAlgebra.lift (ZMod 2) g = φ :=
      FreeAlgebra.lift_comp_ι φ
    refine ⟨R, hR, hA, hF, f, ?_, ?_⟩
    · simpa only [value_expr, he, ← RelatorExpr.lift_polynomial, hf] using hw
    · intro c hc
      change c ∈ (tilingRelators T).map expr at hc
      obtain ⟨p, hp, heq⟩ := List.mem_map.mp hc
      rw [← heq, value_expr, he, ← RelatorExpr.lift_polynomial, hf]
      exact hr p hp
  · rintro ⟨R, hR, hA, hF, f, hw, hr⟩
    refine ⟨R, hR, hA, hF, FreeAlgebra.lift (ZMod 2) (f ∘ genCode), ?_, ?_⟩
    · simpa only [value_expr, RelatorExpr.lift_polynomial] using hw
    · intro p hp
      have hh := hr (expr p) (List.mem_map.mpr ⟨p, hp, rfl⟩)
      simpa only [value_expr, RelatorExpr.lift_polynomial] using hh

end HaltingLCS.NativeEncodedModel

#print axioms HaltingLCS.NativeEncodedModel.value_expr
#print axioms HaltingLCS.NativeEncodedModel.halts_iff_encoded_model
