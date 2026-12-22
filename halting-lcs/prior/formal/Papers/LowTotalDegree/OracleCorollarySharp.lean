module

public import Papers.LowTotalDegree.OracleCorollaryTheorem
public import Papers.LowTotalDegree.OracleCorollaryCompleteness
public import Papers.LowTotalDegree.BCSHalting.SharpLine
import Mathlib.Tactic

/-! The December manuscript's one-query corollary at its exact sharp
line-decoding constant. The transcript and decoder both use the input density. -/

@[expose] public section
namespace Papers.LowTotalDegree.OracleCorollary

open Matrix Finset Cslib.Quantum BCSHalting
open scoped ComplexOrder

variable {I J C Msg R F : Type} {m d n : ℕ}
  [Fintype I] [Fintype J] [Fintype C] [Fintype R] [DecidableEq I] [DecidableEq J]
  [Field F] [Fintype F] [DecidableEq F]

local notation "D" => Matrix (I × J) (I × J) ℂ
local notation "X" => (Fin m → F)

/-- The one-query soundness bound at the sharp December line constant, with a
supplied classical decoding bound. The same (B_x) is used in both branches. -/
theorem one_query_sharp_with_R
    (hm : 1 ≤ m) (hq : 2 * d + 1 ≤ Fintype.card F)
    (Rdec : ℝ) (hRdec : 1 ≤ Rdec)
    (hcl : EndToEnd.Classical (EndToEnd.code F m d) EndToEnd.lineLaw Rdec)
    {ρ : D} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (Line : Finset X → POVM (X → F) I) (B : X → POVM F J)
    (hLegal : ∀ b, EndToEnd.lineLaw b ≠ 0 →
      ∀ g, ¬EndToEnd.Legal (EndToEnd.code F m d) b g → (Line b).effect g = 0)
    (w : C → ℝ) (hw : ∀ c, 0 ≤ w c) (hw1 : ∑ c, w c = 1)
    (x : C → X) (hx : UniformQuery w x) (next : C → History Msg R → Msg)
    (M : C → POVM (Fin n → R) I) (E : PrefixEffects Msg R I) (fallback : R)
    (hM : ∀ c t, (M c).effect t = E.effect (view next c (List.ofFn t)))
    (reject : C → (Fin n → R) → F → Bool) (α : ℝ) (hα : 0 ≤ α)
    (sound : FixedTableSoundness w x next reject (EndToEnd.code F m d) α) :
    α / (2 * (1 + 8 * sharpBlockConstant Rdec)) ≤
      (MixedBlock.loss ρ EndToEnd.lineLaw Line B +
        ∑ c, w c * MixedBlock.prob ρ (M c) (B (x c)) (fun t a => reject c t a = true)) / 2 :=
  one_query_of_threeBounds hρ hρ1 (EndToEnd.code F m d) EndToEnd.lineLaw
    (EndToEnd.lineLaw_isPairLaw hm) Line B (sharpBlockConstant Rdec)
    (by unfold sharpBlockConstant; positivity)
    (sharp_line_with_R hm hq Rdec hRdec hcl hρ hρ1 Line B hLegal)
    w hw hw1 x hx next M E fallback hM reject α hα sound

/-- The exact soundness bound of the December one-query corollary, with
(C=3200) and (K=256(1+101\cdot2^{122})), on the original state. -/
theorem one_query_sharp_absolute
    (hm : 1 ≤ m) (hq : 3200 * (d + 1) ≤ Fintype.card F)
    {ρ : D} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (Line : Finset X → POVM (X → F) I) (B : X → POVM F J)
    (hLegal : ∀ b, EndToEnd.lineLaw b ≠ 0 →
      ∀ g, ¬EndToEnd.Legal (EndToEnd.code F m d) b g → (Line b).effect g = 0)
    (w : C → ℝ) (hw : ∀ c, 0 ≤ w c) (hw1 : ∑ c, w c = 1)
    (x : C → X) (hx : UniformQuery w x) (next : C → History Msg R → Msg)
    (M : C → POVM (Fin n → R) I) (E : PrefixEffects Msg R I) (fallback : R)
    (hM : ∀ c t, (M c).effect t = E.effect (view next c (List.ofFn t)))
    (reject : C → (Fin n → R) → F → Bool) (α : ℝ) (hα : 0 ≤ α)
    (sound : FixedTableSoundness w x next reject (EndToEnd.code F m d) α) :
    α / (2 * (1 + 8 * sharpBlockConstant 100)) ≤
      (MixedBlock.loss ρ EndToEnd.lineLaw Line B +
        ∑ c, w c * MixedBlock.prob ρ (M c) (B (x c)) (fun t a => reject c t a = true)) / 2 :=
  one_query_sharp_with_R hm (by omega) 100 (by norm_num)
    (EndToEnd.affine_line_classical_absolute hm hq) hρ hρ1 Line B hLegal
    w hw hw1 x hx next M E fallback hM reject α hα sound

end Papers.LowTotalDegree.OracleCorollary
