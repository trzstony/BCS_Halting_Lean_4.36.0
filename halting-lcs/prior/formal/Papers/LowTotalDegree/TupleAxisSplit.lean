module

public import Papers.LowTotalDegree.TupleAxisRoot
public import Papers.LowTotalDegree.TupleAddressSplit
import Mathlib.Tactic

/-! Splitting off one actual coordinate turns a violation of the individual
degree bound into the hypothesis of the hidden-axis root estimate. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset DiagonalSampling MvPolynomial Finsupp

variable {F : Type} [Field F] {m d D : ℕ}

theorem degreeOf_le_hidden_degree (p : MvPolynomial (Fin 1 ⊕ Fin m) F) :
    p.degreeOf (Sum.inl 0) ≤ (sumAlgEquiv F (Fin 1) (Fin m) p).totalDegree := by
  classical
  rw [degreeOf_le_iff]
  intro t ht
  let e : (Fin 1 ⊕ Fin m →₀ ℕ) ≃+ (Fin 1 →₀ ℕ) × (Fin m →₀ ℕ) :=
    Finsupp.sumFinsuppAddEquivProdFinsupp
  let a := (e t).1
  let b := (e t).2
  have he : a.sumElim b = t := e.symm_apply_apply _
  have ha : a ∈ (sumAlgEquiv F (Fin 1) (Fin m) p).support := by
    rw [MvPolynomial.mem_support_iff]
    intro h
    have h0 := congrArg (fun c : MvPolynomial (Fin m) F => c.coeff b) h
    rw [split_coeff, he] at h0
    exact (MvPolynomial.mem_support_iff.mp ht) (by simpa using h0)
  have hd := le_totalDegree ha
  rw [← he, Finsupp.sumElim_inl]
  simpa only [Finsupp.sum_fintype _ (fun _ (n : ℕ) => n) (fun _ => rfl),
    Fin.sum_univ_one] using hd

/-- The observed axis leaves one independent uniform field element hidden from
the line answering measurement; all other coordinates are visible. -/
theorem axis_split_leading_degree {h : ℕ} (e : Fin 1 ⊕ Fin m ≃ Fin h)
    (p : MvPolynomial (Fin h) F) (hp : d < p.degreeOf (e (Sum.inl 0))) :
    d < (sumAlgEquiv F (Fin 1) (Fin m) (splitAddressPoly e p)).totalDegree := by
  have hd := degreeOf_rename_of_injective (p := p) e.symm.injective (e (Sum.inl 0))
  rw [e.symm_apply_apply] at hd
  exact (hp.trans_le (le_of_eq hd.symm)).trans_le (degreeOf_le_hidden_degree _)

open scoped Classical in
theorem actual_axis_root [Fintype F] {h : ℕ} (e : Fin 1 ⊕ Fin m ≃ Fin h)
    (p : MvPolynomial (Fin h) F) (hp : p.totalDegree ≤ D)
    (hOff : d < p.degreeOf (e (Sum.inl 0)))
    (predict : (Fin m → F) → MvPolynomial (Fin 1) F)
    (hlegal : ∀ y, (predict y).totalDegree ≤ d) :
    avg univ (fun x : Fin h → F =>
      if eval x p = eval (x ∘ e ∘ Sum.inl) (predict (x ∘ e ∘ Sum.inr)) then 1 else 0) ≤
      (D : ℝ) / Fintype.card F := by
  have h := hidden_axis_prediction_actual (splitAddressPoly e p)
    ((splitAddress_degree e p).trans_le hp) (axis_split_leading_degree e p hOff) predict hlegal
  rw [← addressPoint_average e]
  apply (le_of_eq ?_).trans h
  refine congrArg (avg (univ : Finset (Fin m → F))) (funext fun y => ?_)
  refine congrArg (avg (univ : Finset (Fin 1 → F))) (funext fun z => ?_)
  rw [addressPoint_eval, addressPoint_visible]
  have he : (addressPointEquiv e (y, z)) ∘ e ∘ Sum.inl = z := by
    funext j
    exact congrArg (Sum.elim z y) (e.symm_apply_apply (Sum.inl j))
  rw [he]

end Papers.LowTotalDegree.Tuple
