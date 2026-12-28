import NativeRevisionConsequencesTrace
import NativeRevisionConsequencesTraceSupport
import OrderedEmitValue
import SortedBaseRows

/-! Trilinear trace transport to the actual emitted literal row list.
Uses the prior publicRow/sampleMap embeddings, positive-mass surjectivity,
literal names and RHS lemmas; no comparison-game value equivalence is
substituted for the trilinear statistic. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
namespace HaltingLCS.NativeRevisionConsequencesTraceEmit
open Classical Matrix QuantumParallelRepetition
open ExplicitCompiler CompactAffineTransport ConcreteBaseLayout
open OrderedEmitNames OrderedEmitValue
open Papers.LowTotalDegree.BCSHalting
open AffineGameReuse ComparisonRowSampling ComparisonFiberGame TraceCharacter
open NativeRevisionConsequencesTrace NativeRevisionConsequencesTraceSupport
open scoped BigOperators Matrix.Norms.L2Operator

noncomputable section
variable {N : Type} [Fintype N] [Nonempty N]
local notation "Mat" => Matrix N N ℂ

variable (rows : Array BaseRow) (B : ℕ) (hfit : Fits rows B) (hsort : Sorted rows)
variable [Nonempty (Fin rows.size)] (k : ℕ)

/-- Transfer the trace theorem across the unique Fintype instance on
each answer type. In the concrete affine game Fin uses its executable
DecidableEq whereas the abstract theorem uses classical DecidableEq. -/
private theorem comparison_rows_trace_bound_any {F I J X Y : Type} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
    {fA : Fintype (I → F)} {fB : Fintype (J → F)}
    (G : @Game X Y (I → F) (J → F) _ _ fA fB)
    (L : X → Y → Matrix J I F) (c : X → Y → J → F)
    (hG : ∀ x y a b, G.predicate x y a b = true ↔ b = (L x y).mulVec a + c x y)
    (U D : X → (I → F) → Mat) (V : Y → (J → F) → Mat)
    (hU : ∀ x a, ‖U x a‖ ≤ 1) (hD : ∀ x a, ‖D x a‖ ≤ 1)
    (hV : ∀ y b, ‖V y b‖ ≤ 1) :
    ‖(∑ x, ∑ y, G.questionWeight x y •
      (((Fintype.card (J → F) : ℝ)⁻¹) • ∑ s,
        vectorSign (c x y) s •
          ((((Fintype.card (I → F) : ℝ)⁻¹) • ∑ a,
             U x a * D x (a + (L x y).transpose.mulVec s)) * V y s))).trace /
        (Fintype.card N : ℂ)‖ ≤ √(@entangledValue X Y (I → F) (J → F) _ _ fA fB G) := by
  have ha : fA = @Pi.instFintype I (fun _ => F) (Classical.decEq I)
      (inferInstance : Fintype I) (fun _ => (inferInstance : Fintype F)) := Subsingleton.elim _ _
  have hb : fB = @Pi.instFintype J (fun _ => F) (Classical.decEq J)
      (inferInstance : Fintype J) (fun _ => (inferInstance : Fintype F)) := Subsingleton.elim _ _
  subst fA
  subst fB
  exact comparison_rows_trace_bound (F := F) (I := I) (J := J) (X := X) (Y := Y) (N := N)
    G L c hG U D V hU hD hV

private abbrev Data' := RepeatedAffineData.data (BaseAffineData.data (layout rows B hfit hsort)) k

def literalProduct (O : Name → Mat) (r : FinalRow) : Mat :=
  (if r.rhs then (-1 : ℝ) else 1) • (O r.a * (O r.b * O r.c))

def literalAverage (O : Name → Mat) : Mat :=
  ((emit rows k).length : ℝ)⁻¹ • ∑ i : Fin (emit rows k).length,
    literalProduct O ((emit rows k)[i.val]'i.isLt)

private def fiberProduct (O : Name → Mat) (r : TypedRow rows.size B k) : Mat :=
  (if ComparisonFiberGame.rhs (Data' rows B hfit hsort k) (1 : ZMod 2) r then (-1 : ℝ) else 1) •
    (O (variableCode (name (typedL rows B hfit hsort k) r 0)) *
      (O (variableCode (name (typedL rows B hfit hsort k) r 1)) *
      O (variableCode (name (typedL rows B hfit hsort k) r 2))))

private theorem fiber_at_entry (O : Name → Mat) (i : Fin (emit rows k).length) :
    fiberProduct rows B hfit hsort k O (publicRow rows B hfit hsort k i) =
      literalProduct O ((emit rows k)[i.val]'i.isLt) := by
  simp only [fiberProduct,literalProduct,affine_rhs_at_entry,list_visible_name,literalNameAt]
  norm_num

theorem literalAverage_eq_fiber (O : Name → Mat) :
    literalAverage rows k O =
      ∑ a : Fin 3 × TypedRow rows.size B k,
        ComparisonFiberGame.mass (Data' rows B hfit hsort k) a • fiberProduct rows B hfit hsort k O a.2 := by
  let e := sampleMap rows B hfit hsort k
  let w (a : Fin 3 × TypedRow rows.size B k) :=
    ComparisonFiberGame.mass (Data' rows B hfit hsort k) a • fiberProduct rows B hfit hsort k O a.2
  have hz (a : Fin 3 × TypedRow rows.size B k) (ha : a ∉ Set.range e) : w a = 0 := by
    have hm : ComparisonFiberGame.mass (Data' rows B hfit hsort k) a = 0 := by
      by_contra hn
      exact ha (sampleMap_complete rows B hfit hsort k a
        (lt_of_le_of_ne (ComparisonRowSampling.weight_nonneg _ (fun x y => by
           exact_mod_cast (Data' rows B hfit hsort k).nonnegative x y) a) (Ne.symm hn)))
    simp [w,hm]
  change _ = ∑ a, w a
  rw [sum_supported e w hz]
  have hterm (a : Fin 3 × Fin (emit rows k).length) :
      w (e a) = ((Fintype.card (Fin 3 × Fin (emit rows k).length) : ℝ)⁻¹) •
        literalProduct O ((emit rows k)[a.2.val]'a.2.isLt) := by
    change ComparisonFiberGame.mass _ (sampleMap rows B hfit hsort k a) •
      fiberProduct rows B hfit hsort k O (publicRow rows B hfit hsort k a.2) = _
    rw [mass_at_entry,fiber_at_entry]
    rfl
  simp only [hterm,Fintype.sum_prod_type,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  rw [Finset.sum_comm]
  unfold literalAverage
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_three]
  rw [← add_smul,← add_smul]
  congr 1
  have hrows : 0 < rows.size := by
    simpa using (Fintype.card_pos : 0 < Fintype.card (Fin rows.size))
  have hn : ((emit rows k).length : ℝ) ≠ 0 := by
    exact_mod_cast (show (emit rows k).length ≠ 0 from by
      rw [emit_length]
      positivity)
  field_simp <;> norm_num

private theorem graph (x : Fin k → Fin rows.size) (y : Fin k → Fin B)
    (a : Fin (2*k) → ZMod 2) (z : Fin k → ZMod 2) :
    (asGame (Data' rows B hfit hsort k)
      (repeated_width_le (layout rows B hfit hsort) (layout_width rows B hfit hsort))).predicate x y a z = true ↔
        z = (typedL rows B hfit hsort k x y).mulVec a + (Data' rows B hfit hsort k).offset x y := by
  let D := Data' rows B hfit hsort k
  let hb := repeated_width_le (k := k) (layout rows B hfit hsort) (layout_width rows B hfit hsort)
  rw [asGame_predicate]
  constructor
  · intro h
    funext i
    change z i = ((paddedLinear D x y).mulVec a + D.offset x y) i
    rw [Pi.add_apply,paddedLinear_mulVec D hb]
    simpa only [Data.signedAnswer,restrictBits,smul_eq_mul] using h i
  · intro h i
    rw [h]
    change ((paddedLinear D x y).mulVec a + D.offset x y) i = _
    rw [Pi.add_apply,paddedLinear_mulVec D hb]
    simp only [Data.signedAnswer,restrictBits,smul_eq_mul]
    rfl

/-- The trace gap for precisely the list emitted from the sorted copied
base rows, before final bit encoding. The input to the analytic bound is
the repeated affine game used by that same emitter. -/
theorem emitted_trace_bound (O : Name → Mat) (hO : ∀ v, ‖O v‖ ≤ 1) :
    ‖(literalAverage rows k O).trace / (Fintype.card N : ℂ)‖ ≤
      √(entangledValue (asGame (Data' rows B hfit hsort k)
        (repeated_width_le (layout rows B hfit hsort) (layout_width rows B hfit hsort)))) := by
  let D := Data' rows B hfit hsort k
  let hb := repeated_width_le (k := k) (layout rows B hfit hsort) (layout_width rows B hfit hsort)
  let U (x : Fin k → Fin rows.size) (a : Fin (2*k) → ZMod 2) : Mat :=
    O (variableCode (Sum.inl (x,a) : TypedKey rows.size B k))
  let V (x : Fin k → Fin rows.size) (a : Fin (2*k) → ZMod 2) : Mat :=
    O (variableCode (Sum.inr (Sum.inl (x,a)) : TypedKey rows.size B k))
  let Z (y : Fin k → Fin B) (s : Fin k → ZMod 2) : Mat :=
    O (variableCode (Sum.inr (Sum.inr (y,s)) : TypedKey rows.size B k))
  have ha := comparison_rows_trace_bound_any (I := Fin (2*k)) (J := Fin k)
    (X := Fin k → Fin rows.size) (Y := Fin k → Fin B) (F := ZMod 2) (N := N) (asGame D hb) (typedL rows B hfit hsort k) D.offset
    (fun x y a z => by exact graph rows B hfit hsort k x y a z) U V Z (fun _ _ => hO _) (fun _ _ => hO _) (fun _ _ => hO _)
  have he : literalAverage rows k O =
      ∑ x, ∑ y, (asGame D hb).questionWeight x y •
        (((Fintype.card (Fin k → ZMod 2) : ℝ)⁻¹) • ∑ s,
          vectorSign (D.offset x y) s •
            ((((Fintype.card (Fin (2*k) → ZMod 2) : ℝ)⁻¹) • ∑ a,
               U x a * V x (a + (typedL rows B hfit hsort k x y).transpose.mulVec s)) * Z y s)) := by
    rw [literalAverage_eq_fiber]
    unfold ComparisonFiberGame.mass
    rw [sum_weight_smul]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
    norm_num
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    change (D.weight x y : ℝ) • _ = (D.weight x y : ℝ) • _
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Matrix.sum_mul,Finset.smul_sum]
    -- Separate the scalar normalizations at each mask.
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_comm]
    congr 1
    unfold fiberProduct
    rw [vectorSign_dotProduct,Algebra.trace_self_apply]
    have hsign : bitSign (D.offset x y ⬝ᵥ s) =
        if ComparisonFiberGame.rhs D (1 : ZMod 2) ((x,y),a,s) then (-1 : ℝ) else 1 := by
      rw [HaltingLCSBinaryComparison.rhs_eq_binary_dot]
      by_cases h : D.offset x y ⬝ᵥ s = 0 <;> simp [bitSign,h]
    rw [hsign]
    simp [U,V,Z,name,mul_assoc]
    rfl
  rw [he]
  exact ha
end
end HaltingLCS.NativeRevisionConsequencesTraceEmit

#print axioms HaltingLCS.NativeRevisionConsequencesTraceEmit.emitted_trace_bound
