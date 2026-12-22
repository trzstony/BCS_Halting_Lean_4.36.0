module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeCurveScalar
import Mathlib.Tactic

/-! Exactness of the scalar Lagrange evaluation loop on the sampled
curve, without having to construct the visible polynomial coefficients. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitNativeCurveExact

open Finset Polynomial
open Papers.LowTotalDegree.Tuple
open ProjectionPCPFieldBitNativeCodec ProjectionPCPFieldBitNativeCurveScalar
open ProjectionPCPFieldBitNativeScalarRelation ProjectionPCPFieldBitNoisePacking
open scoped BigOperators

local notation "Bit" => ZMod 2

private theorem rel_ofFn {α β : Type} {p : ℕ} {R : α → β → Prop}
    (x : Fin p → α) (y : Fin p → β) (h : ∀ i, R (x i) (y i)) :
    List.Forall₂ R (List.ofFn x) (List.ofFn y) := by
  induction p with
  | zero => exact List.Forall₂.nil
  | succ p ih =>
    simp only [List.ofFn_succ]
    exact List.Forall₂.cons (h 0) (ih (fun i => x i.succ) (fun i => y i.succ) (fun i => h i.succ))

variable {k p : ℕ} (m : Vector Bit (k + 1))
local notation "FQ" => AdjoinRoot (Modulus m)

def curveQuery (h : ℕ) (nodes values : Fin p → Vector Bit k) (noise u : Vector Bit k) : Query :=
  (((h, k, residueBoolWord m), residueBoolWord u),
    (List.ofFn (fun b => (residueBoolWord (nodes b), residueBoolWord (values b))),
      residueBoolWord noise))

section Field

variable [Fact (Irreducible (Modulus m))] {h : ℕ}
variable (hk : 0 < k) (he : 2 ^ k ≤ nativeLayoutFieldBudget h)
variable (hLead : m.get (Fin.last k) = 1) (hm : (Modulus m).Monic) (hd : (Modulus m).degree = k)
variable (nodes values : Fin p → Vector Bit k) (noise u : Vector Bit k)

noncomputable def basisAt (a b : Fin p) : FQ :=
  if a = b then 1
  else (residueDecode m u - residueDecode m (nodes b)) /
    (residueDecode m (nodes a) - residueDecode m (nodes b))

include hk he hLead hm hd in
theorem factorOn_exact (hNodes : Function.Injective (fun a => residueDecode m (nodes a)))
    (a b : Fin p) :
    Represents m (factorOn ((((h, k, residueBoolWord m), residueBoolWord u),
      residueBoolWord (nodes a)), residueBoolWord (nodes b))) (basisAt m nodes u a b) := by
  unfold factorOn basisAt
  dsimp only
  by_cases hab : a = b
  · subst b
    simp only [BEq.rfl, ite_true]
    exact field_one m hk
  · have hraw : residueBoolWord (nodes a) ≠ residueBoolWord (nodes b) := by
      intro hraw
      have ht := (residueBoolWord_injective k) hraw
      exact hab (hNodes (congrArg (residueDecode m) ht))
    simp only [beq_eq_false_iff_ne.mpr hraw, ite_eq_right hab]
    exact factor_represents m hk he hLead hm hd (represents_decode m _)
      (represents_decode m _) (represents_decode m _)

include hk he hLead hm hd in
theorem weight_exact (hNodes : Function.Injective (fun a => residueDecode m (nodes a)))
    (a : Fin p) :
    Represents m (weight ((((h, k, residueBoolWord m), residueBoolWord u),
      List.ofFn (fun b => residueBoolWord (nodes b))), residueBoolWord (nodes a)))
      (∏ b, basisAt m nodes u a b) := by
  unfold weight
  simp only [List.map_ofFn]
  have hF := rel_ofFn _ _ (fun b => factorOn_exact m hk he hLead hm hd nodes u hNodes a b)
  simpa only [List.prod_ofFn, Function.comp_def] using scalar_product m hk hLead hm hd hF

include hk hLead hm hd in
theorem nodalValue_exact :
    Represents m (nodalValue (((h, k, residueBoolWord m), residueBoolWord u),
      List.ofFn (fun b => residueBoolWord (nodes b))))
      (∏ b, (residueDecode m u - residueDecode m (nodes b))) := by
  unfold nodalValue
  simp only [List.map_ofFn]
  have hF := rel_ofFn _ _ (fun b : Fin p => field_sub m (represents_decode m u)
    (represents_decode m (nodes b)))
  simpa only [List.prod_ofFn, Function.comp_def] using scalar_product m hk hLead hm hd hF

include hk he hLead hm hd in
theorem fromNode_exact (hNodes : Function.Injective (fun a => residueDecode m (nodes a))) :
    List.Forall₂ (Represents m) (fromNode (curveQuery m h nodes values noise u))
      (List.ofFn (fun a => residueDecode m (values a) * ∏ b, basisAt m nodes u a b)) := by
  unfold fromNode curveQuery
  simp only [List.map_ofFn]
  apply rel_ofFn
  intro a
  exact field_mul m hLead hm hd (represents_decode m (values a))
    (weight_exact m hk he hLead hm hd nodes u hNodes a)

include hk hLead hm hd in
theorem fromNoise_exact :
    Represents m (fromNoise (curveQuery m h nodes values noise u))
      (residueDecode m noise * ∏ b, (residueDecode m u - residueDecode m (nodes b))) := by
  unfold fromNoise curveQuery
  simp only [List.map_ofFn]
  exact field_mul m hLead hm hd (represents_decode m noise)
    (nodalValue_exact m (h := h) hk hLead hm hd nodes u)

theorem basisAt_prod (a : Fin p) :
    (∏ b, basisAt m nodes u a b) =
      ∏ b ∈ (univ : Finset (Fin p)).erase a,
        (residueDecode m (nodes a) - residueDecode m (nodes b))⁻¹ *
          (residueDecode m u - residueDecode m (nodes b)) := by
  classical
  have hF : (univ : Finset (Fin p)).filter (fun b => b ≠ a) = univ.erase a := by
    ext b
    simp
  rw [← hF, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro b _
  by_cases hab : a = b
  · simp [basisAt, hab]
  · simp [basisAt, hab, Ne.symm hab, div_eq_mul_inv, mul_comm]

include hk he hLead hm hd in
theorem nativeCurveScalar_exact (hNodes : Function.Injective (fun a => residueDecode m (nodes a))) :
    Represents m (nativeCurveScalar (curveQuery m h nodes values noise u))
      (ProjectionPCPCurves.point (fun a => residueDecode m (nodes a))
        (fun a (_ : Unit) => residueDecode m (values a))
        (fun _ => residueDecode m noise) (residueDecode m u) ()) := by
  unfold nativeCurveScalar
  have h := List.Forall₂.cons (fromNoise_exact m (h := h) hk hLead hm hd nodes values noise u)
    (fromNode_exact m hk he hLead hm hd nodes values noise u hNodes)
  have ht := scalar_sum m h
  rw [point_scalar_recipe]
  simpa only [curveQuery, List.sum_cons, List.sum_ofFn, basisAt_prod, add_comm] using ht

end Field

end Papers.LowTotalDegree.ProjectionPCPFieldBitNativeCurveExact
