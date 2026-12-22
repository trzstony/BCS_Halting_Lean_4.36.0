module

public import Papers.LowTotalDegree.TupleHiddenVariables
public import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Tactic

/-! Exact split of an actual total-degree-bounded polynomial into visible and hidden
variables in the five-prediction test. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset DiagonalSampling MvPolynomial Finsupp

variable {F : Type} [Field F] {m n d : ℕ}

local notation "Y" => (Fin m → F)
local notation "Z" => (Fin n → F)
local notation "Poly" => MvPolynomial (Fin n ⊕ Fin m) F

theorem split_coeff (p : Poly) (a : Fin n →₀ ℕ) (b : Fin m →₀ ℕ) :
    ((sumAlgEquiv F (Fin n) (Fin m) p).coeff a).coeff b = p.coeff (a.sumElim b) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial u c =>
    let e : (Fin n ⊕ Fin m →₀ ℕ) ≃+ (Fin n →₀ ℕ) × (Fin m →₀ ℕ) :=
      Finsupp.sumFinsuppAddEquivProdFinsupp
    have hMon : sumAlgEquiv F (Fin n) (Fin m) (monomial u c) =
        monomial (e u).1 (monomial (e u).2 c) := by
      simp only [sumAlgEquiv, AlgEquiv.trans_apply]
      change AddMonoidAlgebra.curryAlgEquiv F
        (AddMonoidAlgebra.domCongr F F e (AddMonoidAlgebra.single u c)) = _
      rw [AddMonoidAlgebra.domCongr_single]
      exact AddMonoidAlgebra.curryAlgEquiv_single (e u).1 (e u).2 c
    have he : u = a.sumElim b ↔ (e u).1 = a ∧ (e u).2 = b := by
      have h : e (a.sumElim b) = (a, b) := e.apply_symm_apply (a, b)
      constructor
      · intro hu
        simp [hu, h]
      · intro hu
        apply e.injective
        rw [h]
        exact Prod.ext hu.1 hu.2
    simp only [hMon, coeff_monomial, he]
    by_cases h : (e u).1 = a <;> simp [h, coeff_monomial]

private theorem degree_sumElim (a : Fin n →₀ ℕ) (b : Fin m →₀ ℕ) :
    (a.sumElim b).sum (fun _ k => k) = a.sum (fun _ k => k) + b.sum (fun _ k => k) := by
  classical
  simp only [Finsupp.sum_fintype _ (fun _ (k : ℕ) => k) (fun _ => rfl), Fintype.sum_sum_type,
    Finsupp.sumElim_inl, Finsupp.sumElim_inr]

theorem split_degree_budget (p : Poly) {a : Fin n →₀ ℕ}
    (ha : a ∈ (sumAlgEquiv F (Fin n) (Fin m) p).support) :
    ((sumAlgEquiv F (Fin n) (Fin m) p).coeff a).totalDegree + a.sum (fun _ k => k) ≤
      p.totalDegree := by
  classical
  let c := (sumAlgEquiv F (Fin n) (Fin m) p).coeff a
  have hc : c ≠ 0 := MvPolynomial.mem_support_iff.mp ha
  have hs : c.support.Nonempty := by
    by_contra hn
    exact hc (support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp hn))
  obtain ⟨b, hb, hd⟩ := exists_mem_eq_sup c.support hs (fun b => b.sum (fun _ k => k))
  have hp : a.sumElim b ∈ p.support := by
    rw [MvPolynomial.mem_support_iff, ← split_coeff]
    exact MvPolynomial.mem_support_iff.mp hb
  change c.totalDegree = _ at hd
  change c.totalDegree + _ ≤ _
  rw [hd, Nat.add_comm, ← degree_sumElim]
  exact le_totalDegree hp

theorem split_eval (p : Poly) (y : Y) (z : Z) :
    eval z (MvPolynomial.map (eval y) (sumAlgEquiv F (Fin n) (Fin m) p)) =
      eval (Sum.elim z y) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp => cases v <;> simp [hp]

open scoped Classical in
/-- The manuscript's prediction bound for the true polynomial before splitting it into
blocks, with no extra assumption on the coefficient budget. -/
theorem hidden_prediction_actual [Fintype F] (p : Poly) (hp : p.totalDegree ≤ d)
    (hdep : 0 < (sumAlgEquiv F (Fin n) (Fin m) p).totalDegree) (predict : Y → F) :
    avg univ (fun y : Y => avg univ (fun z : Z =>
      if eval (Sum.elim z y) p = predict y then 1 else 0)) ≤
      (d : ℝ) / Fintype.card F := by
  simpa only [split_eval] using hidden_prediction_bound (sumAlgEquiv F (Fin n) (Fin m) p) hdep
    (fun _ ha => (split_degree_budget p ha).trans hp) predict

end Papers.LowTotalDegree.Tuple
