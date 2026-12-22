import CompactAffineTransport
import NativeCorollaryModulo

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace HaltingLCS.NativeCorollarySampler

open Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition
open scoped BigOperators

variable {X : Type} [Fintype X] [Nonempty X] {V : Type} [Fintype V] [LinearOrder V]
variable (D : BaseGame.Layout X V) (h₃ : ∀ x, (D.support x).card = 3)
variable (e : X ≃ Fin (Fintype.card X))

abbrev count := Fintype.card X * 3
abbrev seeds := Fin (2 ^ Nat.clog 2 (count (X := X)))

def incidence (z : Fin (count (X := X))) : X × V :=
  let p : Fin (Fintype.card X) × Fin 3 := finProdFinEquiv.symm z
  let x := e.symm p.1
  (x, CompactAffineTransport.slot D h₃ x p.2)

theorem count_gt : 1 < count (X := X) := by
  have h : 0 < Fintype.card X := Fintype.card_pos
  unfold count
  omega

def sample (z : seeds (X := X)) : X × V :=
  incidence D h₃ e ⟨z.val % count (X := X), Nat.mod_lt _ (lt_trans Nat.zero_lt_one
    (count_gt (X := X)))⟩

noncomputable def weight (x : X) (v : V) : ℝ := by
  classical
  exact (∑ z : seeds (X := X), if sample D h₃ e z = (x,v) then (1 : ℝ) else 0) /
    (2 ^ Nat.clog 2 (count (X := X)) : ℝ)

theorem weight_nonneg (x : X) (v : V) : 0 ≤ weight D h₃ e x v := by
  classical
  unfold weight
  exact div_nonneg (Finset.sum_nonneg fun z _ => by split <;> norm_num) (by positivity)

theorem weight_normalized : (∑ x, ∑ v, weight D h₃ e x v) = 1 := by
  classical
  unfold weight
  simp only [← Finset.sum_div]
  have hswap (x : X) : (∑ v, ∑ z : seeds (X := X),
      if sample D h₃ e z = (x,v) then (1 : ℝ) else 0) =
      ∑ z : seeds (X := X), ∑ v,
      if sample D h₃ e z = (x,v) then (1 : ℝ) else 0 := Finset.sum_comm
  simp only [hswap]
  rw [show (∑ x, ∑ z : seeds (X := X),
      ∑ v, if sample D h₃ e z = (x,v) then (1 : ℝ) else 0) =
      ∑ z : seeds (X := X), ∑ x,
      ∑ v, if sample D h₃ e z = (x,v) then (1 : ℝ) else 0 from Finset.sum_comm]
  have hi (z : seeds (X := X)) :
      (∑ x, ∑ v, if sample D h₃ e z = (x,v) then (1 : ℝ) else 0) = 1 := by
    rcases h : sample D h₃ e z with ⟨x,v⟩
    have hv (u : X) : (∑ w : V, if (x,v) = (u,w) then (1 : ℝ) else 0) =
        if x = u then 1 else 0 := by
      by_cases hx : x = u
      · simp [Prod.mk.injEq,hx,Finset.filter_eq',Finset.filter_eq]
      · simp [Prod.mk.injEq,hx,Finset.filter_eq',Finset.filter_eq]
    simp only [hv]
    simp [Finset.filter_eq',Finset.filter_eq]
  simp only [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, Nat.cast_pow, Nat.cast_ofNat]
  exact div_self (by positivity)

theorem weight_lower (x : X) (j : Fin 3) :
    (1 : ℝ) / (2 * (count (X := X) : ℝ)) ≤
      weight D h₃ e x (CompactAffineTransport.slot D h₃ x j) := by
  classical
  let i : Fin (count (X := X)) := finProdFinEquiv (e x,j)
  refine (NativeCorollaryModulo.fairBits_mass_lower (count_gt (X := X)) i).trans ?_
  unfold weight
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  apply Finset.sum_le_sum
  intro z _
  by_cases h : z.val % count (X := X) = i.val
  · have hi : (⟨z.val % count (X := X), Nat.mod_lt _ (lt_trans Nat.zero_lt_one
        (count_gt (X := X)))⟩ : Fin (count (X := X))) = i := Fin.ext h
    have hz : sample D h₃ e z = (x,CompactAffineTransport.slot D h₃ x j) := by
      unfold sample
      rw [hi]
      simp [incidence,i]
    simp [h,hz]
  · simp only [h, ite_false]; split <;> norm_num

noncomputable def fairGame :
    Game X V (Fin 2 → ZMod 2) (Fin 1 → ZMod 2) where
  questionWeight := weight D h₃ e
  weight_nonneg := weight_nonneg D h₃ e
  weight_normalized := weight_normalized D h₃ e
  predicate := (CompactAffineTransport.compact D h₃).predicate

theorem compact_weight_le (x : X) (v : V) :
    (CompactAffineTransport.compact D h₃).questionWeight x v / 2 ≤
      (fairGame D h₃ e).questionWeight x v := by
  by_cases hp : v ∈ D.support x
  · obtain ⟨j,hj,_⟩ := CompactAffineTransport.unique_slot_of_supported D h₃ x hp
    rw [← hj]
    change ((BaseAffineData.data D).weight x (CompactAffineTransport.slot D h₃ x j) : ℝ) / 2 ≤ weight D h₃ e x (CompactAffineTransport.slot D h₃ x j)
    rw [CompactAffineTransport.mass_at_slot]
    convert weight_lower D h₃ e x j using 1
    push_cast
    rw [inv_eq_one_div, div_div, mul_comm 2]
  · change (BaseGame.mass D x v : ℝ) / 2 ≤ weight D h₃ e x v
    rw [BaseGame.mass_real, ite_eq_right hp, zero_div]
    exact weight_nonneg D h₃ e x v

theorem positive_supported (x : X) (v : V)
    (h : 0 < (fairGame D h₃ e).questionWeight x v) :
    0 < (CompactAffineTransport.compact D h₃).questionWeight x v := by
  classical
  by_cases hp : v ∈ D.support x
  · change 0 < (BaseGame.mass D x v : ℝ)
    rw [BaseGame.mass_real, ite_eq_left hp, h₃ x]
    have hc : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
    positivity
  · exfalso
    have hz (z : seeds (X := X)) : sample D h₃ e z ≠ (x,v) := by
      intro hEq
      unfold sample incidence at hEq
      obtain ⟨a,b⟩ := Prod.mk.inj hEq
      apply hp
      rw [←a,←b]
      exact CompactAffineTransport.slot_mem D h₃ _ _
    change 0 < weight D h₃ e x v at h
    simp [weight,hz] at h

end HaltingLCS.NativeCorollarySampler

#print axioms HaltingLCS.NativeCorollarySampler.fairGame

#print axioms HaltingLCS.NativeCorollarySampler.weight_lower

#print axioms HaltingLCS.NativeCorollarySampler.compact_weight_le

#print axioms HaltingLCS.NativeCorollarySampler.positive_supported
