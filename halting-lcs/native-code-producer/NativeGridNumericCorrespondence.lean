import NativeGridBoardIndex
import NativeGridNumericGameDefs
import NativeGridFactorVariables

set_option autoImplicit false
set_option maxHeartbeats 800000
namespace HaltingLCS.NativeGridFeasibility
open Papers.LowTotalDegree.BCSHalting PrimitiveGaussianCodes
open GridGame GridGame.FixedGame

/-- A typed enumeration and the numeric list use the exact same order. -/
theorem map_finRange_eq_range {A : Type} (m : ℕ) (f : Fin m → A) (g : ℕ → A)
    (h : ∀ i, f i = g i.val) : (List.finRange m).map f = (List.range m).map g := by
  apply List.ext_getElem
  · simp
  · intro j hj hk
    simp only [List.getElem_map, h, List.getElem_finRange, List.getElem_range, Fin.val_cast]

private theorem csum_fin {d m : ℕ} (f : Fin m → CExpr d) (g : ℕ → CProgram)
    (h : ∀ i, (f i).compile = g i.val) :
    (CExpr.sum (List.finRange m) f).compile = rangeCSum m g := by
  rw [cpSum_eq, rangeCSum, map_finRange_eq_range m _ _ h]

private theorem sum_fin {d m : ℕ} (f : Fin m → Expr d) (g : ℕ → Program)
    (h : ∀ i, (f i).compile = g i.val) :
    (GridGame.sumExpr (List.finRange m) f).compile = rangeSum m g := by
  rw [compile_sumExpr, rangeSum, map_finRange_eq_range m _ _ h]

private theorem csum_joint {d : ℕ} (s : Board) (f : Fin (dp s) × Fin (dq s) → CExpr d)
    (g : ℕ → CProgram) (h : ∀ i, (f i).compile = g (jointIndex s i).val) :
    (CExpr.sum (jointEnum s).list f).compile = rangeCSum (dj s) g := by
  rw [cpSum_eq]
  change cpSum (((List.finRange (dj s)).map (jointIndex s).symm).map
    (fun i => (f i).compile)) = _
  rw [List.map_map, rangeCSum]
  congr 1
  apply map_finRange_eq_range
  intro i
  simp [h]

theorem state_gram_eq (s : Board) (i j : Fin (dp s) × Fin (dq s)) :
    (stateEffect (boardEnums s) (symbolic (boardCoordIndex s)) i j).compile =
      stateGram s (jointIndex s i).val (jointIndex s j).val := by
  unfold stateEffect MatrixExpr.gram MatrixExpr.multiply MatrixExpr.adjoint stateGram cpGram
  apply csum_joint
  intro k
  change cpMul (cpConj (((symbolic (boardCoordIndex s)).state k i).compile))
    (((symbolic (boardCoordIndex s)).state k j).compile) = _
  rw [state_factor_eq,state_factor_eq]

theorem alice_gram_eq (s : Board) (x : Fin (nx s)) (a : Fin 8) (i j : Fin (dp s)) :
    (aliceEffect (boardEnums s) (symbolic (boardCoordIndex s)) x a i j).compile =
      aliceGram s x.val a.val i.val j.val := by
  unfold aliceEffect MatrixExpr.gram MatrixExpr.multiply MatrixExpr.adjoint aliceGram cpGram
  apply csum_fin
  intro k
  change cpMul (cpConj (((symbolic (boardCoordIndex s)).alice x a k i).compile))
    (((symbolic (boardCoordIndex s)).alice x a k j).compile) = _
  rw [alice_factor_eq,alice_factor_eq]

theorem bob_gram_eq (s : Board) (y : Fin (ny s)) (b : Fin 2) (i j : Fin (dq s)) :
    (bobEffect (boardEnums s) (symbolic (boardCoordIndex s)) y b i j).compile =
      bobGram s y.val b.val i.val j.val := by
  unfold bobEffect MatrixExpr.gram MatrixExpr.multiply MatrixExpr.adjoint bobGram cpGram
  apply csum_fin
  intro k
  change cpMul (cpConj (((symbolic (boardCoordIndex s)).bob y b k i).compile))
    (((symbolic (boardCoordIndex s)).bob y b k j).compile) = _
  rw [bob_factor_eq,bob_factor_eq]

private theorem trace_mul_eq {d : ℕ} (s : Board)
    (K L : MatrixExpr.Mat d (Fin (dp s) × Fin (dq s)) (Fin (dp s) × Fin (dq s)))
    (N M : CPMat)
    (hK : ∀ i j, (K i j).compile = N (jointIndex s i).val (jointIndex s j).val)
    (hL : ∀ i j, (L i j).compile = M (jointIndex s i).val (jointIndex s j).val) :
    (MatrixExpr.trace (jointEnum s).list (MatrixExpr.multiply (jointEnum s).list K L)).compile =
      cpTraceProduct (dj s) N M := by
  unfold MatrixExpr.trace MatrixExpr.multiply cpTraceProduct
  apply csum_joint
  intro i
  apply csum_joint
  intro j
  change cpMul (K i j).compile (L j i).compile = _
  rw [hK,hL]

private theorem kron_eq {d : ℕ} (s : Board)
    (K : MatrixExpr.Mat d (Fin (dp s)) (Fin (dp s)))
    (L : MatrixExpr.Mat d (Fin (dq s)) (Fin (dq s)))
    (N M : CPMat)
    (hK : ∀ i j, (K i j).compile = N i.val j.val)
    (hL : ∀ i j, (L i j).compile = M i.val j.val)
    (i j : Fin (dp s) × Fin (dq s)) :
    (MatrixExpr.kron K L i j).compile =
      cpKron (dq s) N M (jointIndex s i).val (jointIndex s j).val := by
  change cpMul (K i.1 j.1).compile (L i.2 j.2).compile = _
  rw [hK,hL]
  unfold cpKron
  have hi := (jointIndex s).symm_apply_apply i
  have hj := (jointIndex s).symm_apply_apply j
  have hp : (i,j) = ((jointIndex s).symm (jointIndex s i), (jointIndex s).symm (jointIndex s j)) :=
    Prod.ext hi.symm hj.symm
  exact congrArg (fun ij : (Fin (dp s) × Fin (dq s)) × (Fin (dp s) × Fin (dq s)) =>
    cpMul (N ij.1.1.val ij.2.1.val) (M ij.1.2.val ij.2.2.val)) hp

theorem outcome_eq (s : Board) (x : Fin (nx s)) (y : Fin (ny s)) (a : Fin 8) (b : Fin 2) :
    (outcome (boardEnums s) (symbolic (boardCoordIndex s)) x y a b).compile =
      cpOutcome s x.val y.val a.val b.val := by
  let E := boardEnums s
  let F := symbolic (boardCoordIndex s)
  let K := stateEffect E F
  let A := aliceEffect E F x a
  let B := bobEffect E F y b
  let C := cpKron (dq s) (aliceGram s x.val a.val) (bobGram s y.val b.val)
  have he := trace_mul_eq s K (MatrixExpr.kron A B) (stateGram s) C (state_gram_eq s)
    (kron_eq s A B _ _ (alice_gram_eq s x a) (bob_gram_eq s y b))
  exact congrArg Prod.fst he

theorem norm_error_eq (s : Board) :
    (normalizationError (boardEnums s).joint
      (stateEffect (boardEnums s) (symbolic (boardCoordIndex s)))).compile =
      cpNormError s := by
  unfold normalizationError cpNormError cpTrace MatrixExpr.trace
  change cpError (cpSub ((CExpr.sum (jointEnum s).list _).compile) cpOne) = _
  congr 2
  exact csum_joint s _ _ (fun i => state_gram_eq s i i)

theorem alice_errors_eq (s : Board) :
    (sumExpr (boardEnums s).questionsA.list fun x =>
      measurementError (boardEnums s).alice (boardEnums s).answersA
        (aliceEffect (boardEnums s) (symbolic (boardCoordIndex s)) x)).compile =
      cpAliceErrors s := by
  unfold cpAliceErrors measurementError cpMeasurementError
  apply sum_fin
  intro x
  apply sum_fin
  intro i
  apply sum_fin
  intro j
  let E := boardEnums s
  let F := symbolic (boardCoordIndex s)
  have he : ((if i = j then CExpr.one else CExpr.zero : CExpr (coordCount s))).compile =
      if i.val = j.val then cpOne else cpZero := by
    by_cases h : i = j
    · subst j
      simp only [ite_true]
      rfl
    · have h' : i.val ≠ j.val := fun e => h (Fin.ext e)
      simp only [h,h',ite_false]
      rfl
  have hs : (CExpr.sum (List.finRange 8) (fun a => aliceEffect E F x a i j)).compile =
      rangeCSum 8 (fun a => aliceGram s x.val a i.val j.val) :=
    csum_fin _ _ (fun a => alice_gram_eq s x a i j)
  change cpError (cpSub
    ((CExpr.sum (List.finRange 8) (fun a => aliceEffect E F x a i j)).compile)
    ((if i = j then CExpr.one else CExpr.zero : CExpr (coordCount s)).compile)) =
    cpError (cpSub (rangeCSum 8 (fun a => aliceGram s x.val a i.val j.val))
      (if i.val = j.val then cpOne else cpZero))
  rw [hs,he]


theorem bob_errors_eq (s : Board) :
    (sumExpr (boardEnums s).questionsB.list fun y =>
      measurementError (boardEnums s).bob (boardEnums s).answersB
        (bobEffect (boardEnums s) (symbolic (boardCoordIndex s)) y)).compile =
      cpBobErrors s := by
  unfold cpBobErrors measurementError cpMeasurementError
  apply sum_fin
  intro y
  apply sum_fin
  intro i
  apply sum_fin
  intro j
  let E := boardEnums s
  let F := symbolic (boardCoordIndex s)
  have he : ((if i = j then CExpr.one else CExpr.zero : CExpr (coordCount s))).compile =
      if i.val = j.val then cpOne else cpZero := by
    by_cases h : i = j
    · subst j
      simp only [ite_true]
      rfl
    · have h' : i.val ≠ j.val := fun e => h (Fin.ext e)
      simp only [h,h',ite_false]
      rfl
  have hs : (CExpr.sum (List.finRange 2) (fun a => bobEffect E F y a i j)).compile =
      rangeCSum 2 (fun a => bobGram s y.val a i.val j.val) :=
    csum_fin _ _ (fun a => bob_gram_eq s y a i j)
  change cpError (cpSub
    ((CExpr.sum (List.finRange 2) (fun a => bobEffect E F y a i j)).compile)
    ((if i = j then CExpr.one else CExpr.zero : CExpr (coordCount s)).compile)) =
    cpError (cpSub (rangeCSum 2 (fun a => bobGram s y.val a i.val j.val))
      (if i.val = j.val then cpOne else cpZero))
  rw [hs,he]


theorem score_eq (s : Board) (w : ℕ → ℕ → RatCode) (payoff : ℕ → ℕ → ℕ → ℕ → Bool)
    (wn : ∀ (x : Fin (nx s)) (y : Fin (ny s)), ofRat (ratValue (w x.val y.val)) = w x.val y.val) :
    (score (boardEnums s) (symbolic (boardCoordIndex s))
      (fun x y => ratValue (w x.val y.val))
      (fun x y a b => payoff x.val y.val a.val b.val)).compile =
      cpScore s w payoff := by
  unfold score cpScore
  apply sum_fin
  intro x
  apply sum_fin
  intro y
  change binary 4 (atom (ofRat (ratValue (w x.val y.val))))
    ((sumExpr (List.finRange 8) _).compile) = _
  rw [wn x y]
  congr 1
  apply sum_fin
  intro a
  apply sum_fin
  intro b
  split
  · exact outcome_eq s x y a b
  · rfl

theorem numeric_residual_eq (s : Board) (w : ℕ → ℕ → RatCode)
    (payoff : ℕ → ℕ → ℕ → ℕ → Bool) (t : ℚ)
    (wn : ∀ (x : Fin (nx s)) (y : Fin (ny s)), ofRat (ratValue (w x.val y.val)) = w x.val y.val) :
    (FixedGame.residual (boardEnums s) (symbolic (boardCoordIndex s))
      (fun x y => ratValue (w x.val y.val))
      (fun x y a b => payoff x.val y.val a.val b.val) t).compile =
       numericResidual s w payoff (ofRat t) := by
  let E := boardEnums s
  let F := symbolic (boardCoordIndex s)
  let wr (x : Fin (nx s)) (y : Fin (ny s)) := ratValue (w x.val y.val)
  let pr (x : Fin (nx s)) (y : Fin (ny s)) (a : Fin 8) (b : Fin 2) := payoff x.val y.val a.val b.val
  have h0 := norm_error_eq s
  have h1 := alice_errors_eq s
  have h2 := bob_errors_eq s
  have h3 := score_eq s w payoff wn
  change binary 2 ((normalizationError E.joint (stateEffect E F)).compile)
    (binary 2 ((sumExpr E.questionsA.list fun x =>
      measurementError E.alice E.answersA (aliceEffect E F x)).compile)
      (binary 2 ((sumExpr E.questionsB.list fun y =>
        measurementError E.bob E.answersB (bobEffect E F y)).compile)
        (binary 6 (atom zeroCode) (binary 2 (atom (ofRat t)) (unary 3 ((score E F wr pr).compile)))))) =
    numericResidual s w payoff (ofRat t)
  rw [h0,h1,h2,h3]
  rfl

end HaltingLCS.NativeGridFeasibility
