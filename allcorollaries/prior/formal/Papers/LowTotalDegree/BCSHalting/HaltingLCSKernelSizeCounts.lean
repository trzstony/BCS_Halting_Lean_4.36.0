module

public import Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelSize
public import Papers.LowTotalDegree.BCSHalting.CVYBitResources
import Mathlib.Tactic

/-! Polynomial bounds on the actual finite types used by the two-layer
kernel tester. These count the raw tests, so in particular they bound
the support even when the input law has zero-probability slots. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelSampler.Chosen

open CVY HaltingLCSCodeView

set_option exponentiation.threshold 4096

def sizeBase (n : ℕ) := 2 * scale n

theorem sizeBase_ge_two (n : ℕ) : 2 ≤ sizeBase n := by
  have h : 16 ≤ scale n := le_max_left _ _
  unfold sizeBase
  omega

theorem length_le_base (n : ℕ) : n ≤ sizeBase n := by
  have h : n ≤ scale n := le_max_right _ _
  unfold sizeBase
  omega

private theorem gridLog_le_gridSide (n : ℕ) : gridLog n ≤ gridSide n :=
  (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le

private theorem fieldRank_le_ten_side (n : ℕ) : fieldRank n ≤ 10 * gridSide n := by
  have he := fieldRank_upper n
  have hg := gridLog_ge_two n
  have hh := gridLog_le_gridSide n
  omega

theorem field_ambient_size (n : ℕ) :
    Fintype.card (Field n) ^ (gridDimension n + gridDimension n + 2) ≤ sizeBase n ^ 80 := by
  have h₁ := fieldRank_grid n
  have h₂ := fieldRank_le_ten_side n
  have he : fieldRank n * (gridDimension n + gridDimension n + 2) ≤ gridSide n * 80 := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm (fieldRank n) 2, two_mul]
    omega
  rw [fieldCard, ← pow_mul]
  calc
    _ ≤ 2 ^ (gridSide n * 80) := Nat.pow_le_pow_right (by decide) he
    _ = (2 ^ gridSide n) ^ 80 := pow_mul _ _ _
    _ ≤ _ := Nat.pow_le_pow_left (cvyTwoPowGridSide_le n) _

theorem aux_card_le (n : ℕ) : Fintype.card (Aux n) ≤ sizeBase n ^ 80 := by
  change Fintype.card (Pt (Field n) (gridDimension n + gridDimension n + 1) × Field n) ≤ _
  rw [Fintype.card_prod, Fintype.card_pi_const, ← pow_succ]
  exact field_ambient_size n

private theorem pow_sum_le_next (N a b c : ℕ) (hN : 2 ≤ N) (ha : a ≤ c) (hb : b ≤ c) :
    N ^ a + N ^ b ≤ N ^ (c + 1) := by
  have hpos : 0 < N := by omega
  calc
    _ ≤ N ^ c + N ^ c := Nat.add_le_add (Nat.pow_le_pow_right hpos ha)
      (Nat.pow_le_pow_right hpos hb)
    _ = 2 * N ^ c := by ring
    _ ≤ _ := by rw [pow_succ']; exact Nat.mul_le_mul_right _ hN

theorem names_card_le (n : ℕ) : Fintype.card (Names n) ≤ sizeBase n ^ 81 := by
  change Fintype.card (Fin n ⊕ Aux n) ≤ _
  rw [Fintype.card_sum, Fintype.card_fin]
  calc
    _ ≤ sizeBase n ^ 1 + sizeBase n ^ 80 :=
      Nat.add_le_add (by simpa only [pow_one] using length_le_base n) (aux_card_le n)
    _ ≤ _ := pow_sum_le_next _ _ _ _ (sizeBase_ge_two n) (by decide) (by decide)

theorem tests_card_le (n : ℕ) : Fintype.card (Tests n) ≤ sizeBase n ^ 162 := by
  let d := gridDimension n + gridDimension n + 1
  let p := Fintype.card (Field n)
  let M := sizeBase n
  have hM : 2 ≤ M := sizeBase_ge_two n
  have hp : 0 < p := Fintype.card_pos
  have hPd : p ^ d ≤ M ^ 80 := (Nat.pow_le_pow_right hp (Nat.le_succ d)).trans
    (field_ambient_size n)
  have hPi : p ^ (gridDimension n + gridDimension n) ≤ M ^ 80 :=
    (Nat.pow_le_pow_right hp (Nat.le_succ _)).trans hPd
  have hline : Fintype.card (Line (Field n) d) ≤ M ^ 160 := by
    refine (bitLineCount_le d).trans ?_
    rw [two_mul, pow_add]
    exact (Nat.mul_le_mul hPd hPd).trans_eq (pow_add M 80 80).symm
  have hpart : p ^ (gridDimension n + gridDimension n) * p ^ d ≤ M ^ 160 :=
    (Nat.mul_le_mul hPi hPd).trans_eq (pow_add M 80 80).symm
  have hn : n ≤ M ^ 1 := by simpa only [pow_one] using length_le_base n
  have hlink : n * p ^ d ≤ M ^ 81 :=
    (Nat.mul_le_mul hn hPd).trans_eq (pow_add M 1 80).symm
  change Fintype.card (Line (Field n) d ⊕
    (Pt (Field n) (gridDimension n + gridDimension n) × Pt (Field n) d) ⊕
    (Fin n × Pt (Field n) d)) ≤ M ^ 162
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi_const]
  calc
    _ ≤ M ^ 160 + (M ^ 160 + M ^ 81) := Nat.add_le_add hline (Nat.add_le_add hpart hlink)
    _ ≤ M ^ 160 + M ^ 161 := Nat.add_le_add_left
      (pow_sum_le_next M 160 81 160 hM (by decide) (by decide)) _
    _ ≤ _ := pow_sum_le_next M 160 161 161 hM (by decide) (by decide)

variable {n : ℕ} (C : Submodule Bit (Word n))

theorem inner_base_le (r : Tests n) :
    sizeBase ((views C).width r) ≤ sizeBase n ^ 19 := by
  have hh := gridSide_ge_four n
  have hg := gridLog_le_gridSide n
  have hw := inner_gridSide_le C r
  have h : gridSide ((views C).width r) + 1 ≤ gridSide n * 19 := by omega
  unfold sizeBase at ⊢
  calc
    _ ≤ 2 * 2 ^ gridSide ((views C).width r) :=
      Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide : 1 < 2) _)
    _ = 2 ^ (gridSide ((views C).width r) + 1) := (pow_succ' (2 : ℕ) _).symm
    _ ≤ 2 ^ (gridSide n * 19) := Nat.pow_le_pow_right (by decide) h
    _ = (2 ^ gridSide n) ^ 19 := pow_mul _ _ _
    _ ≤ _ := Nat.pow_le_pow_left (cvyTwoPowGridSide_le n) _

theorem kernelCard_sigma_le {A : Type} [Fintype A] {B : A → Type}
    [∀ a, Fintype (B a)] (k : ℕ) (h : ∀ a, Fintype.card (B a) ≤ k) :
    Fintype.card (Sigma B) ≤ Fintype.card A * k := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _a : A, k := Finset.sum_le_sum fun a _ => h a
    _ = _ := by simp

theorem shortTests_card_le :
    Fintype.card (Σ r : Tests n, Tests ((views C).width r)) ≤ sizeBase n ^ 3240 := by
  have hinner (r : Tests n) : Fintype.card (Tests ((views C).width r)) ≤ sizeBase n ^ 3078 := by
    refine (tests_card_le _).trans ?_
    simpa only [← pow_mul] using Nat.pow_le_pow_left (inner_base_le C r) 162
  refine (kernelCard_sigma_le _ hinner).trans ?_
  exact (Nat.mul_le_mul_right _ (tests_card_le n)).trans_eq (pow_add (sizeBase n) 162 3078).symm

theorem allNames_card_le : Fintype.card (AllNames C) ≤ sizeBase n ^ 1683 := by
  have hinner (r : Tests n) : Fintype.card (Aux ((views C).width r)) ≤ sizeBase n ^ 1520 := by
    refine (aux_card_le _).trans ?_
    simpa only [← pow_mul] using Nat.pow_le_pow_left (inner_base_le C r) 80
  change Fintype.card (Fin (Fintype.card (Names n)) ⊕
    (Σ r : Tests n, Aux ((views C).width r))) ≤ _
  rw [Fintype.card_sum, Fintype.card_fin]
  have htail : Fintype.card (Σ r : Tests n, Aux ((views C).width r)) ≤ sizeBase n ^ 1682 := by
    refine (kernelCard_sigma_le _ hinner).trans ?_
    exact (Nat.mul_le_mul_right _ (tests_card_le n)).trans_eq (pow_add (sizeBase n) 162 1520).symm
  exact (Nat.add_le_add (names_card_le n) htail).trans
    (pow_sum_le_next _ _ _ _ (sizeBase_ge_two n) (by decide) (by decide))

end Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelSampler.Chosen
