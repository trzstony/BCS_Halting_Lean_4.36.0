module

public import Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelNearest
public import Papers.LowTotalDegree.BCSHalting.RecoveryLineExtension
import Mathlib.Tactic

/-! Exact bridge from a closest legal line word to the ordinary-line
corrector on its affine-incidence law. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelSampler

open Finset MvPolynomial CVY CVY.Weighted HaltingLCSCodeView HaltingLCSKernelLineCorrection
open HaltingLCSKernelCurveCorrection (relDist relDist_prod)
open scoped BigOperators

variable {F B J : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype B]
  {n m p : ℕ}

/-- Inverts the fixed affine parametrization of a sampled ordinary line. -/
def lineCoord (l : Line F m) : l.val → F :=
  (RecoveryLineExtension.parameterEquiv l).symm

def lineAxis (l : Line F m) : MvPolynomial (Fin m) F :=
  C ((LocalVerifierSampler.direction l (RecoveryLineExtension.axis l))⁻¹) *
    (X (RecoveryLineExtension.axis l) - C (LocalVerifierSampler.base l (RecoveryLineExtension.axis l)))

theorem lineAxis_degree (l : Line F m) : (lineAxis l).totalDegree ≤ 1 := by
  unfold lineAxis
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact (totalDegree_sub _ _).trans (by simp)

theorem eval_lineAxis_point (l : Line F m) (a : F) :
    eval (LocalVerifierSampler.point l a) (lineAxis l) = a := by
  simp only [lineAxis, map_mul, map_sub, eval_C, eval_X, LocalVerifierSampler.point,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
  field_simp [RecoveryLineExtension.axis_nonzero l]

theorem eval_lineAxis (l : Line F m) (s : l.val) : eval s.val (lineAxis l) = lineCoord l s := by
  obtain ⟨a,rfl⟩ := (RecoveryLineExtension.parameterEquiv l).surjective s
  rw [lineCoord, Equiv.symm_apply_apply]
  exact eval_lineAxis_point l a

def liftLinePoly (l : Line F m) (P : Polynomial F) : MvPolynomial (Fin m) F :=
  ∑ k ∈ P.support, C (P.coeff k) * (lineAxis l) ^ k

theorem liftLinePoly_degree (l : Line F m) (P : Polynomial F) :
    (liftLinePoly l P).totalDegree ≤ P.natDegree := by
  unfold liftLinePoly
  apply totalDegree_finsetSum_le
  intro k hk
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_pow _ _).trans ?_
  calc
    _ ≤ k * 1 := Nat.mul_le_mul_left _ (lineAxis_degree l)
    _ ≤ _ := by simpa using Polynomial.le_natDegree_of_mem_supp k hk

theorem eval_liftLinePoly (l : Line F m) (P : Polynomial F) (s : l.val) :
    eval s.val (liftLinePoly l P) = P.eval (lineCoord l s) := by
  conv_rhs => rw [P.as_sum_support_C_mul_X_pow]
  change _ = Polynomial.evalRingHom (lineCoord l s) (∑ k ∈ P.support, Polynomial.C (P.coeff k) *
    Polynomial.X ^ k)
  simp only [liftLinePoly, map_sum, map_mul, map_pow, eval_C, eval_lineAxis]
  apply sum_congr rfl
  intro k _
  change P.coeff k * lineCoord l s ^ k =
    (Polynomial.C (P.coeff k)).eval (lineCoord l s) * Polynomial.X.eval (lineCoord l s) ^ k
  rw [Polynomial.eval_C, Polynomial.eval_X]

variable [Algebra Bit F]

def closestLinePoly (S : ViewData F B J n m p)
    (table : Word (Fintype.card (Name F B n m))) (q : Line F m) : Polynomial F :=
  (closestLine_exists S table q).choose

theorem closestLinePoly_spec (S : ViewData F B J n m p)
    (table : Word (Fintype.card (Name F B n m))) (q : Line F m) :
    (closestLinePoly S table q).natDegree ≤ S.degree ∧
      (fun (s : q.val × B) => S.encode s.2 ((closestLinePoly S table q).eval (S.coordinate q s.1))) =
        closestWord S table (.inl q) :=
  (closestLine_exists S table q).choose_spec

def closestLineField (S : ViewData F B J n m p)
    (table : Word (Fintype.card (Name F B n m))) (L : Finset (Pt F m)) (z : Pt F m) : F := by
  classical
  exact if hL : L ∈ EndToEnd.lines then eval z (liftLinePoly ⟨L,hL⟩ (closestLinePoly S table ⟨L,hL⟩))
    else 0

theorem closestLineField_legal (S : ViewData F B J n m p)
    (table : Word (Fintype.card (Name F B n m))) (L : Finset (Pt F m))
    (hL : EndToEnd.lineLaw L ≠ 0) :
    EndToEnd.Legal (EndToEnd.code F m S.degree) L (closestLineField S table L) := by
  classical
  have hm : L ∈ EndToEnd.lines := by
    by_contra h
    apply hL
    simp [EndToEnd.lineLaw, h]
  let Q := liftLinePoly ⟨L,hm⟩ (closestLinePoly S table ⟨L,hm⟩)
  refine ⟨fun z => eval z Q, ?_, ?_⟩
  · exact mem_filter.mpr ⟨mem_univ _, ⟨Q, (liftLinePoly_degree _ _).trans
      (closestLinePoly_spec S table ⟨L,hm⟩).1, fun _ => rfl⟩⟩
  · intro z _
    simp [closestLineField, hm, Q]

theorem closestLineField_slot (S : ViewData F B J n m p)
    (table : Word (Fintype.card (Name F B n m))) (coord : S.coordinate = lineCoord)
    (l : Line F m) (s : l.val × B) :
    S.encode s.2 (closestLineField S table l.val s.1.val) =
      closestWord S table (.inl l) s := by
  have h := congrFun (closestLinePoly_spec S table l).2 s
  rw [coord] at h
  simpa [closestLineField, l.property, eval_liftLinePoly] using h

theorem encodedLineError_eq_closest (S : ViewData F B J n m p)
    (table : Word (Fintype.card (Name F B n m))) (coord : S.coordinate = lineCoord)
    (bit : Bit → Bool) (hinj : Function.Injective bit) :
    encodedLineError (fun y b => bit (S.encode b y))
      (fun z b => bit (typedProof table z b)) (closestLineField S table) =
      (𝔼 l : Line F m, viewDistance S.views
        (Sum.inl l) (HaltingLCSCodeView.restrict S.views (Sum.inl l) table)) := by
  rw [encodedLineError, ← lineMean_eq_incidentMean]
  apply expect_congr rfl
  intro l _
  rw [← closestWord_distance S table (.inl l) bit hinj]
  change (𝔼 s : l.val, relDist (fun b => bit (typedProof table s.val b))
      (fun b => bit (S.encode b (closestLineField S table l.val s.val)))) =
    relDist (fun s : l.val × B => bit (typedRead S table (.inl l) s))
      (fun s : l.val × B => bit (closestWord S table (.inl l) s))
  rw [relDist_prod]
  apply expect_congr rfl
  intro z _
  change relDist (fun b => bit (typedProof table z.val b))
      (fun b => bit (S.encode b (closestLineField S table l.val z.val))) =
    relDist (fun b => bit (typedRead S table (.inl l) (z,b)))
      (fun b => bit (closestWord S table (.inl l) (z,b)))
  congr 1
  funext b
  congr 1
  exact closestLineField_slot S table coord l (z,b)

variable [Nonempty B]

theorem closestLineRepair (S : ViewData F B J n m p)
    (table : Word (Fintype.card (Name F B n m))) (coord : S.coordinate = lineCoord)
    (bit : Bit → Bool) (hinj : Function.Injective bit) (hm : 1 ≤ m)
    (hq : 3200 * (S.degree + 1) ≤ Fintype.card F ∨
      8 * (m + 1) * (S.degree + 1) ^ 2 ≤ Fintype.card F)
    (he : ∀ x y, x ≠ y → 2 * hammingDist (fun b => bit (S.encode b x))
      (fun b => bit (S.encode b y)) = Fintype.card B) :
    ∃ Q : MvPolynomial (Fin m) F, Q.totalDegree ≤ S.degree ∧
      (𝔼 z : Pt F m, relDist (fun b => bit (typedProof table z b))
        (fun b => bit (S.encode b (eval z Q)))) ≤
      (1 + 2 * (HaltingLCSTracialLine.exceptionalIncidences : ℝ)) *
        (𝔼 l : Line F m, viewDistance S.views (Sum.inl l)
          (HaltingLCSCodeView.restrict S.views (Sum.inl l) table)) := by
  classical
  obtain ⟨f, hf, h⟩ := encodedLineCorrection hm hq _ he _ _
    (closestLineField_legal S table)
  rw [encodedLineError_eq_closest S table coord bit hinj] at h
  obtain ⟨Q,hQ,hfQ⟩ := (mem_filter.mp hf).2
  refine ⟨Q, hQ, ?_⟩
  simp only [hfQ] at h
  rw [Fintype.expect_eq_sum_div_card]
  rw [← sum_div] at h
  simpa only [relDist, blockError] using h

end Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelSampler
