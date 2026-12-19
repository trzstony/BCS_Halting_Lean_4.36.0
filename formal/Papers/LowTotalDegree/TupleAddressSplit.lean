module

public import Papers.LowTotalDegree.TupleOutsideUnion
public import Papers.LowTotalDegree.TupleAnswerVerifier
import Mathlib.Tactic

/-! Each true address embedding has an exact complementary coordinate split.
Renaming into the split preserves total degree and evaluation, and dependence
on a hidden variable is exactly failure to be a polynomial on the address block. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset MvPolynomial Matrix Cslib.Quantum DiagonalSampling
open scoped ComplexOrder Kronecker

variable {F : Type} [Field F] {h m n d : ℕ}

theorem exists_address_split (a : Fin m → Fin h) (ha : Function.Injective a) :
    ∃ n, ∃ e : Fin n ⊕ Fin m ≃ Fin h, e ∘ Sum.inr = a := by
  classical
  let R := Set.range a
  let C := (Rᶜ : Set (Fin h))
  let eC := Fintype.equivFin C
  refine ⟨Fintype.card C, ((eC.symm.sumCongr (Equiv.ofInjective a ha)).trans
    (Equiv.sumComm _ _)).trans (Equiv.Set.sumCompl R), ?_⟩
  funext i
  rfl

/-- The polynomial in hidden and visible coordinates, with the visible block last. -/
noncomputable def splitAddressPoly (e : Fin n ⊕ Fin m ≃ Fin h)
    (p : MvPolynomial (Fin h) F) : MvPolynomial (Fin n ⊕ Fin m) F :=
  rename e.symm p

theorem splitAddress_degree (e : Fin n ⊕ Fin m ≃ Fin h) (p : MvPolynomial (Fin h) F) :
    (splitAddressPoly e p).totalDegree = p.totalDegree :=
  totalDegree_renameEquiv e.symm p

theorem outside_degree_iff (e : Fin n ⊕ Fin m ≃ Fin h) (p : MvPolynomial (Fin h) F) :
    (sumAlgEquiv F (Fin n) (Fin m) (splitAddressPoly e p)).totalDegree = 0 ↔
      ∃ q : MvPolynomial (Fin m) F, p = rename (e ∘ Sum.inr) q := by
  let E := sumAlgEquiv F (Fin n) (Fin m)
  have hC (q : MvPolynomial (Fin m) F) : E (rename Sum.inr q) = C q := by
    have h := congrArg (fun f : MvPolynomial (Fin m) F →ₐ[F]
      MvPolynomial (Fin n) (MvPolynomial (Fin m) F) => f q) (sumAlgEquiv_comp_rename_inr
        (R := F) (S₁ := Fin n) (S₂ := Fin m))
    exact h
  constructor
  · intro h
    let q := (E (splitAddressPoly e p)).coeff 0
    have hq : E (splitAddressPoly e p) = C q := totalDegree_eq_zero_iff_eq_C.mp h
    have he : splitAddressPoly e p = rename Sum.inr q := E.injective (hq.trans (hC q).symm)
    have hp := congrArg (rename e) he
    exact ⟨q, by simpa only [splitAddressPoly, rename_rename, e.self_comp_symm,
      rename_id_apply] using hp⟩
  · rintro ⟨q, hq⟩
    have he : e.symm ∘ (e ∘ Sum.inr) = Sum.inr := by
      funext i
      exact e.symm_apply_apply _
    have hsplit : splitAddressPoly e p = rename Sum.inr q := by
      rw [hq, splitAddressPoly, rename_rename, he]
    rw [hsplit]
    change (E (rename Sum.inr q)).totalDegree = 0
    rw [hC, totalDegree_C]

/-- Visible and hidden field assignments are jointly equivalent to the actual
ambient field point. -/
def addressPointEquiv (e : Fin n ⊕ Fin m ≃ Fin h) :
    ((Fin m → F) × (Fin n → F)) ≃ (Fin h → F) where
  toFun p := Sum.elim p.2 p.1 ∘ e.symm
  invFun z := (z ∘ e ∘ Sum.inr, z ∘ e ∘ Sum.inl)
  left_inv p := Prod.ext (funext fun _ => by simp [Function.comp_def])
    (funext fun _ => by simp [Function.comp_def])
  right_inv z := by
    funext i
    obtain ⟨a, rfl⟩ := e.surjective i
    cases a <;> simp [Function.comp_def]

omit [Field F] in
theorem addressPoint_visible (e : Fin n ⊕ Fin m ≃ Fin h) (y : Fin m → F) (z : Fin n → F) :
    addressPointEquiv e (y, z) ∘ e ∘ Sum.inr = y := by
  funext i
  simp [addressPointEquiv, Function.comp_def]

theorem addressPoint_eval (e : Fin n ⊕ Fin m ≃ Fin h) (y : Fin m → F) (z : Fin n → F)
    (p : MvPolynomial (Fin h) F) :
    eval (Sum.elim z y) (splitAddressPoly e p) = eval (addressPointEquiv e (y, z)) p := by
  rw [splitAddressPoly, eval_rename]
  rfl

omit [Field F] in
theorem addressPoint_average [Fintype F] (e : Fin n ⊕ Fin m ≃ Fin h) (f : (Fin h → F) → ℝ) :
    avg univ (fun y : Fin m → F => avg univ (fun z : Fin n → F => f (addressPointEquiv e (y,z)))) =
      avg univ f := by
  classical
  let E : ((Fin m → F) × (Fin n → F)) ≃ (Fin h → F) := addressPointEquiv e
  have he := E.sum_comp f
  have hc := Fintype.card_congr E
  rw [Fintype.sum_prod_type] at he
  rw [Fintype.card_prod] at hc
  simp only [avg, card_univ, ← sum_div, div_div, Nat.cast_mul, ← hc]
  rw [mul_comm (Fintype.card (Fin n → F) : ℝ), he]

variable {G ι κ : Type} [Fintype G] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The actual observed point prediction for one address block charges the mass
of all polynomial outcomes that are not supported on that block. -/
theorem actual_address_prediction [Fintype F]
    (ρ : Matrix (ι × κ) (ι × κ) ℂ) (hρ : ρ.PosSemidef)
    (a : Fin m → Fin h) (ha : Function.Injective a)
    (M : (Fin m → F) → POVM F ι) (Q : POVM G κ) (p : G → MvPolynomial (Fin h) F)
    (degree : ∀ g, (p g).totalDegree ≤ d) (bad : Finset G)
    (hbad : ∀ g ∈ bad, ¬∃ q : MvPolynomial (Fin m) F, p g = rename a q) :
    (1 - (d : ℝ) / Fintype.card F) * ∑ g ∈ bad, (((1 ⊗ₖ Q.effect g) * ρ).trace).re ≤
      avg univ (fun z : Fin h → F =>
        MixedBlock.prob ρ (M (z ∘ a)) Q (fun b g => eval z (p g) ≠ b)) := by
  classical
  obtain ⟨n, e, rfl⟩ := exists_address_split a ha
  have hg (g : G) (h : g ∈ bad) :
      0 < (sumAlgEquiv F (Fin n) (Fin m) (splitAddressPoly e (p g))).totalDegree :=
    Nat.pos_of_ne_zero (fun h0 => hbad g h ((outside_degree_iff e (p g)).mp h0))
  have h := quantum_prediction_mass ρ hρ M Q (fun g => splitAddressPoly e (p g))
    (fun g => (splitAddress_degree e _).trans_le (degree g)) bad hg
  refine h.trans_eq ?_
  rw [← addressPoint_average e]
  refine congrArg (avg (univ : Finset (Fin m → F))) (funext fun y => ?_)
  refine congrArg (avg (univ : Finset (Fin n → F))) (funext fun z => ?_)
  rw [addressPoint_visible]
  simp only [addressPoint_eval]

end Papers.LowTotalDegree.Tuple
