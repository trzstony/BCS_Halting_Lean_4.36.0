import BinaryFourierTransport
import Papers.LowTotalDegree.BCSHalting.HilbertSubgroupProjection
import Mathlib.Tactic

/-! The detecting-law comparison of §6.2 follows from the exact
Hilbert Fourier shift inequality for the orbit function. -/

noncomputable section

namespace HaltingLCS.SpectralRoots

open HaltingLCS.DetectingSupport
open Papers.LowTotalDegree.BCSHalting.HilbertSubgroupProjection
open Finset
open scoped BigOperators

variable {V Ω H : Type*} [Fintype Ω] [Fintype V]
variable [AddCommGroup V] [Module (ZMod 2) V]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Halting-LCS (6.2), with any detecting finite seed law and the
original finite vector space as arguments. -/
theorem displacement_detecting {d : ℕ} (b : Module.Basis (Fin d) (ZMod 2) V)
    (ρ : Multiplicative V →* H ≃ₗᵢ[ℝ] H) (v : H)
    (s : Ω → V) (p : ℝ) (hp : 0 < p) (hd : Detecting p s) (a : V) :
    ‖ρ (Multiplicative.ofAdd a) v - v‖ ^ 2 ≤
      p⁻¹ * (𝔼 z : Ω, ‖ρ (Multiplicative.ofAdd (s z)) v - v‖ ^ 2) := by
  let F := fun x : V => ρ (Multiplicative.ofAdd x) v
  have h (a x : V) : ‖F (x+a) - F x‖ = ‖F a - v‖ := by
    change ‖ρ (Multiplicative.ofAdd x * Multiplicative.ofAdd a) v -
      ρ (Multiplicative.ofAdd x) v‖ = _
    rw [act_mul, ← map_sub, (ρ _).norm_map]
  have hh := hilbert_shift_detecting_basis b s p hp hd F a
  simpa only [h, Fintype.expect_const, F] using hh

open Classical in
/-- Exactly half the uniform vectors detect any fixed nonzero functional. -/
theorem uniform_detecting : Detecting (Ω := V) (1/2) (id : V → V) := by
  intro L hL
  have h₁ : ∃ x, L x = 1 := by
    by_contra! h
    apply hL
    apply LinearMap.ext
    intro x
    change L x = 0
    have hb (z : ZMod 2) : z = 0 ∨ z = 1 := by
      fin_cases z <;> first | exact Or.inl rfl | exact Or.inr rfl
    exact (hb _).resolve_right (h x)
  obtain ⟨t,ht⟩ := h₁
  have h (x : V) : hit (L (x+t)) = 1 - hit (L x) := by
    rw [map_add, ht]
    have hb (z : ZMod 2) : z = 0 ∨ z = 1 := by
      fin_cases z <;> first | exact Or.inl rfl | exact Or.inr rfl
    rcases hb (L x) with h | h <;> rw [h] <;> norm_num [hit,
      show (1 : ZMod 2) + 1 = 0 by decide, show (0 : ZMod 2) ≠ 1 by decide, show (2 : ZMod 2) ≠ 1 by decide]
  have he := Fintype.expect_equiv (Equiv.addRight t)
    (fun x : V => hit (L (x+t))) (fun x : V => hit (L x)) (fun _ => rfl)
  simp_rw [h] at he
  rw [expect_sub_distrib, Fintype.expect_const] at he
  change (1/2 : ℝ) ≤ 𝔼 x : V, hit (L x)
  linarith

end HaltingLCS.SpectralRoots
