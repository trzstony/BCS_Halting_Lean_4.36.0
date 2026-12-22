import NativeFinalLegalValue

/-! Counting the fair-bit sampler's incidence fibers without identifying
repeated row occurrences. -/
namespace HaltingLCS.NativeCorollaryModulo

theorem fiber_nonempty {s N : ℕ} (_hs : 0 < s) (h : s ≤ N) (j : Fin s) :
    ∃ x : Fin N, x.val % s = j.val := by
  exact ⟨⟨j.val, lt_of_lt_of_le j.isLt h⟩, Nat.mod_eq_of_lt j.isLt⟩

theorem fiber_mass_lower {s N : ℕ} (hs : 0 < s) (h₁ : s ≤ N) (h₂ : N ≤ 2*s)
    (j : Fin s) :
    (1 : ℝ) / (2*s) ≤
      ((Finset.univ.filter (fun x : Fin N => x.val % s = j.val)).card : ℝ) / N := by
  obtain ⟨x,hx⟩ := fiber_nonempty hs h₁ j
  have hp : 0 < (Finset.univ.filter (fun x : Fin N => x.val % s = j.val)).card :=
    Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N from lt_of_lt_of_le hs h₁)
  have ht : (N : ℝ) ≤ 2*(s : ℝ) := by exact_mod_cast h₂
  have hph : (1 : ℝ) ≤
      ((Finset.univ.filter (fun x : Fin N => x.val % s = j.val)).card : ℝ) := by
    exact_mod_cast hp
  calc
    (1 : ℝ) / (2*s) ≤ 1/N := one_div_le_one_div_of_le hn ht
    _ ≤ _ := div_le_div_of_nonneg_right hph hn.le

theorem fairBits_mass_lower {s : ℕ} (hs : 1 < s) (j : Fin s) :
    (1 : ℝ) / (2*s) ≤
      ((Finset.univ.filter (fun x : Fin (2 ^ Nat.clog 2 s) => x.val % s = j.val)).card : ℝ)
        / (2 ^ Nat.clog 2 s : ℝ) := by
  have h₁ := Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) s
  have hp := Nat.pow_pred_clog_lt_self 2 hs
  have hc : 0 < Nat.clog 2 s := Nat.clog_pos (by decide) hs
  have he : (Nat.clog 2 s).pred + 1 = Nat.clog 2 s := Nat.succ_pred_eq_of_pos hc
  have h₂ : 2 ^ Nat.clog 2 s ≤ 2*s := by
    rw [← he, pow_succ]
    omega
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    fiber_mass_lower (lt_trans Nat.zero_lt_one hs) h₁ h₂ j

open scoped BigOperators in
theorem fairBits_weighted_loss {s : ℕ} (hs : 1 < s) (loss : Fin s → ℝ)
    (hn : ∀ j, 0 ≤ loss j) :
    (∑ j, loss j / (s : ℝ)) / 2 ≤
      ∑ j, (((Finset.univ.filter
        (fun x : Fin (2 ^ Nat.clog 2 s) => x.val % s = j.val)).card : ℝ)
        / (2 ^ Nat.clog 2 s : ℝ)) * loss j := by
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro j _
  calc
    loss j / (s : ℝ) / 2 = (1 / (2*(s : ℝ))) * loss j := by rw [div_div, mul_comm (s : ℝ) 2, one_div_mul_eq_div]
    _ ≤ _ := mul_le_mul_of_nonneg_right (fairBits_mass_lower hs j) (hn j)

end HaltingLCS.NativeCorollaryModulo

#print axioms HaltingLCS.NativeCorollaryModulo.fiber_mass_lower

#print axioms HaltingLCS.NativeCorollaryModulo.fairBits_mass_lower

#print axioms HaltingLCS.NativeCorollaryModulo.fairBits_weighted_loss
