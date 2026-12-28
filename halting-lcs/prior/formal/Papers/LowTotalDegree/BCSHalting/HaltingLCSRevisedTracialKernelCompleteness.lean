module

public import Papers.LowTotalDegree.BCSHalting.HaltingLCSRevisedTracialKernelConcrete
public import Papers.LowTotalDegree.Polynomials
import Mathlib.Tactic

/-! Every binary kernel vector has one perfect proof, given by a fixed
linear map. The actual repeated link slots are not collapsed. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSRevisedTracialKernel

open HaltingLCSKernelSampler
open Finset MvPolynomial CVY CVY.Weighted HaltingLCSCodeView
open HaltingLCSKernelCurveCorrection (Slot legalCurve_iff legalLink_iff nodes_eval)
open ProjectionPCPCurves
open scoped BigOperators

variable {F B I : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype B] [Nonempty B]
    [Algebra Bit F] [Fintype I] {n m p h : ℕ}

variable (D : ConcreteData F B I n m p h)

def evalBitLinear (z : Pt F ((m + m) + 1)) : TaggedPoly F m →ₗ[Bit] F :=
  ((MvPolynomial.aeval z).toLinearMap).restrictScalars Bit

def ConcreteData.honestTable (D : ConcreteData F B I n m p h) :
    Word n →ₗ[Bit] Word (Fintype.card (Name F B n ((m + m) + 1))) :=
  LinearMap.pi fun a =>
    match (Fintype.equivFin (Name F B n ((m + m) + 1))).symm a with
    | .inl j => LinearMap.proj j
    | .inr (z,b) => (D.encode b).comp ((evalBitLinear z).comp
        (honestPolynomial D.grid D.gamma D.row D.col D.matrix))

theorem honestTable_input (x : Word n) (a : Fin n) :
    typedInput (D.honestTable x) a = x a := by
  simp [typedInput, ConcreteData.honestTable]

theorem honestTable_proof (x : Word n) (z : Pt F ((m + m) + 1)) (b : B) :
    typedProof (D.honestTable x) z b =
      D.encode b (eval z (honestPolynomial D.grid D.gamma D.row D.col D.matrix x)) := by
  simp [typedProof, ConcreteData.honestTable, evalBitLinear, aeval_eq_eval]

omit [Algebra Bit F] in
theorem normalLine_eval (P : TaggedPoly F m) (l : Line F ((m + m) + 1)) (s : l.val) :
    (restrictLine P (LocalVerifierSampler.base l) (LocalVerifierSampler.direction l)).eval
        (lineCoord l s) = eval s.val P := by
  rw [eval_restrictLine]
  have h := congrArg Subtype.val ((RecoveryLineExtension.parameterEquiv l).apply_symm_apply s)
  exact congrArg (fun z => eval z P) h

/-- Validation on the actual typed legal words. -/
theorem honest_legal_typed (x : Word n) (hx : ∀ i, ∑ j, D.matrix i j * x j = 0)
    (q : Query F (Pt F (m + m)) ((m + m) + 1) n) :
    typedRead D.viewData (D.honestTable x) q ∈
      legal D.viewData.nodes D.viewData.checks D.viewData.linkNode D.viewData.degree
        D.viewData.encode D.viewData.lambda D.viewData.coordinate q := by
  let Q := honestPolynomial D.grid D.gamma D.row D.col D.matrix x
  have hQ : Q.totalDegree ≤ honestDegree h m :=
    honestPolynomial_degree D.grid D.gamma D.row D.col D.matrix x
  rcases q with l | ⟨j,w⟩ | ⟨a,w⟩
  · change (fun s : l.val × B => typedRead D.viewData (D.honestTable x) (.inl l) s) ∈
      lineLegal (d := honestDegree h m) l (lineCoord l) D.encode
    rw [lineLegal_iff]
    let P := restrictLine Q (LocalVerifierSampler.base l) (LocalVerifierSampler.direction l)
    refine ⟨P, (natDegree_restrictLine_le _ _ _).trans hQ, ?_⟩
    funext s
    rw [normalLine_eval]
    exact (honestTable_proof D x s.1.val s.2).symm
  · change (fun s : Slot (B := B) D.nodes =>
      typedRead D.viewData (D.honestTable x) (.inr (.inl (j,w))) s) ∈
      HaltingLCSKernelCurveCorrection.legalCurve D.nodes D.encode (honestDegree h m * p)
        (D.checkSpace j)
    rw [legalCurve_iff]
    let P := ProjectionPCPCurveRestriction.restrict (curve D.nodes (D.pointList j) w) Q
    refine ⟨P, ProjectionPCPCurveRestriction.natDegree_curve_restrict_le _ D.nodes.injective
      _ _ _ hQ, ?_, ?_⟩
    · change (fun s => P.eval (D.nodes (D.order.symm s))) ∈ partialSpace (eval j D.coeff)
      have htmp := nodes_eval D.nodes D.nodes.injective (D.pointList j) w Q
      have heq : (fun s => P.eval (D.nodes (D.order.symm s))) =
          (fun s => eval (partialPoints D.grid (D.gamma (.inl ())) (D.gamma ∘ Sum.inr)
            (fun i => j (i.castAdd m)) (fun k => j (k.natAdd m)) s) Q) := by
        funext s
        simpa [P, ConcreteData.pointList, indexedPartial] using congrFun htmp (D.order.symm s)
      rw [heq]
      have hsplit : Fin.addCases (fun i => j (i.castAdd m)) (fun k => j (k.natAdd m)) = j := by
        exact funext (Fin.addCases_castAdd_natAdd j)
      have hHon := honestPolynomial_checks D.grid D.grid.injective D.gamma D.gamma.injective
        D.row D.col D.matrix x hx (fun i => j (i.castAdd m)) (fun k => j (k.natAdd m))
      rwa [hsplit] at hHon
    · funext s
      change D.encode s.2 (P.eval s.1.val) =
        typedProof (D.honestTable x) (point D.nodes (D.pointList j) w s.1.val) s.2
      rw [honestTable_proof, ProjectionPCPCurveRestriction.eval_curve_restrict]
  · change (fun s : Slot (B := B) D.linkNode ⊕ Slot (B := B) D.linkNode =>
      typedRead D.viewData (D.honestTable x) (.inr (.inr (a,w))) s) ∈
      HaltingLCSKernelCurveCorrection.legalLink D.linkNode D.encode D.lambda (D.linkNode 0)
        (honestDegree h m)
    rw [legalLink_iff]
    let P := ProjectionPCPCurveRestriction.restrict
      (curve D.linkNode (fun _ => D.inputLocation a) w) Q
    refine ⟨P, ?_, ?_⟩
    · simpa only [Nat.mul_one] using ProjectionPCPCurveRestriction.natDegree_curve_restrict_le _
        D.link_injective _ w Q hQ
    · funext s
      cases s with
      | inl b =>
        change D.encode b.2 (P.eval b.1.val) =
          typedProof (D.honestTable x) (point D.linkNode (fun _ => D.inputLocation a) w b.1.val) b.2
        rw [honestTable_proof, ProjectionPCPCurveRestriction.eval_curve_restrict]
      | inr b =>
        have he := congrFun (nodes_eval D.linkNode D.link_injective
          (fun _ => D.inputLocation a) w Q) 0
        change D.lambda (P.eval (D.linkNode 0)) = typedInput (D.honestTable x) a
        rw [he, honestTable_input]
        exact honestPolynomial_link D.grid D.grid.injective D.gamma D.gamma.injective
          D.row D.col D.matrix D.lambda D.lambda_one x a

theorem honest_legal (x : Word n) (hx : ∀ i, ∑ j, D.matrix i j * x j = 0)
    (q : Query F (Pt F (m + m)) ((m + m) + 1) n) :
    HaltingLCSCodeView.restrict D.viewData.views q (D.honestTable x) ∈ D.viewData.views.legal q := by
  change (HaltingLCSCodeView.restrict D.viewData.views q (D.honestTable x) ∘
      Fintype.equivFin (Slots (B := B) D.nodes D.linkNode q)) ∈
      legal D.viewData.nodes D.viewData.checks D.viewData.linkNode D.viewData.degree
        D.viewData.encode D.viewData.lambda D.viewData.coordinate q
  have he : HaltingLCSCodeView.restrict D.viewData.views q (D.honestTable x) ∘
      Fintype.equivFin (Slots (B := B) D.nodes D.linkNode q) =
      typedRead D.viewData (D.honestTable x) q := by
    funext s
    exact restrict_eq_typedRead D.viewData (D.honestTable x) q s
  rw [he]
  exact honest_legal_typed D x hx q

end Papers.LowTotalDegree.BCSHalting.HaltingLCSRevisedTracialKernel

#print axioms Papers.LowTotalDegree.BCSHalting.HaltingLCSRevisedTracialKernel.honest_legal
