import AdditiveRootAverage
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Trace
import Papers.LowTotalDegree.BCSHalting.PolarCornerError

set_option autoImplicit false

namespace HaltingLCS.CenterWalk

open Papers.LowTotalDegree.BCSHalting
open Matrix Finset SlofstraSixRows
open scoped BigOperators Matrix.Norms.Frobenius

noncomputable section

variable {n S V : Type} [Fintype n] [DecidableEq n]
  [Fintype S] [DecidableEq S] [Fintype V]

/-- One unitary, not a tuple with one item per coefficient. -/
def blocks (U : S → unitary (Matrix n n ℂ)) : unitary (Matrix (n × S) (n × S) ℂ) :=
  ⟨blockDiagonal fun s => (U s : Matrix n n ℂ), by
    constructor
    · change (blockDiagonal (fun s => (U s : Matrix n n ℂ)))ᴴ *
        blockDiagonal (fun s => (U s : Matrix n n ℂ)) = 1
      rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul]
      have h (s : S) : ((U s : Matrix n n ℂ)ᴴ) * (U s : Matrix n n ℂ) = 1 :=
        Unitary.coe_star_mul_self (U s)
      simp_rw [h]
      exact blockDiagonal_one
    · change blockDiagonal (fun s => (U s : Matrix n n ℂ)) *
        (blockDiagonal (fun s => (U s : Matrix n n ℂ)))ᴴ = 1
      rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul]
      have h (s : S) : (U s : Matrix n n ℂ) * ((U s : Matrix n n ℂ)ᴴ) = 1 :=
        Unitary.coe_mul_star_self (U s)
      simp_rw [h]
      exact blockDiagonal_one⟩

def embed (X : Matrix n n ℂ) : Matrix (n × S) (n × S) ℂ :=
  blockDiagonal fun _ : S => X

theorem frobenius_sq_blocks (X : S → Matrix n n ℂ) :
    ‖blockDiagonal X‖ ^ 2 = ∑ s, ‖X s‖ ^ 2 := by
  simp only [PolarCornerError.norm_sq_gram, blockDiagonal_conjTranspose,
    ← blockDiagonal_mul, trace_blockDiagonal, Complex.re_sum]

theorem blocks_energy (U : S → unitary (Matrix n n ℂ)) (X : Matrix n n ℂ) :
    rootEnergy (blocks U) (embed (S := S) X) = 𝔼 s, rootEnergy (U s) X := by
  have hd :
      (blocks U : Matrix (n × S) (n × S) ℂ) * embed X -
        embed X * (blocks U : Matrix (n × S) (n × S) ℂ) =
        blockDiagonal (fun s => (U s : Matrix n n ℂ) * X - X * (U s : Matrix n n ℂ)) := by
    change blockDiagonal (fun s => (U s : Matrix n n ℂ)) * blockDiagonal (fun _ : S => X) -
      blockDiagonal (fun _ : S => X) * blockDiagonal (fun s => (U s : Matrix n n ℂ)) = _
    rw [← blockDiagonal_mul, ← blockDiagonal_mul, ← blockDiagonal_sub]; rfl
  unfold rootEnergy
  rw [hd, div_pow, frobenius_sq_blocks]
  simp only [Fintype.card_prod, Nat.cast_mul, Real.sq_sqrt (by positivity : 0 ≤ (Fintype.card n : ℝ)),
    Real.sq_sqrt (by positivity : 0 ≤ (Fintype.card n : ℝ) * Fintype.card S),
    Fintype.expect_eq_sum_div_card, div_pow, ← Finset.sum_div, div_div]

omit [DecidableEq S] in
theorem gravitate_to_encoder [Nonempty V] [Nonempty S] [DecidableEq V] (label : S → V)
    (hweight : ∀ a, (1 : ℝ) / (2 * (Fintype.card V : ℝ)) ≤
      (#{s ∈ (Finset.univ : Finset S) | label s = a} : ℝ) / (Fintype.card S : ℝ))
    (e : V → ℝ) (he : ∀ a, 0 ≤ e a) :
    (𝔼 a, e a) ≤ 2 * (𝔼 s, e (label s)) := by
  have hsum : (∑ s, e (label s)) =
      ∑ a : V, (#{s ∈ (Finset.univ : Finset S) | label s = a} : ℝ) * e a := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset S))
      (t := (Finset.univ : Finset V)) (g := label)
      (fun s _ => Finset.mem_univ (label s)) (fun s => e (label s))]
    apply Finset.sum_congr rfl
    intro a _
    have hf (s : S) (hs : s ∈ (Finset.univ.filter fun s => label s = a)) :
        e (label s) = e a := by rw [(Finset.mem_filter.1 hs).2]
    simp_rw [Finset.sum_congr rfl hf, Finset.sum_const, nsmul_eq_mul]
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, hsum, Finset.sum_div,
    Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  have hV : (Fintype.card V : ℝ) ≠ 0 := by positivity
  calc
    _ = 2 * ((1 / (2 * (Fintype.card V : ℝ))) * e a) := by field_simp
    _ ≤ 2 * (((#{s ∈ (Finset.univ : Finset S) | label s = a} : ℝ) /
          (Fintype.card S : ℝ)) * e a) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hweight a) (he a)) (by norm_num)
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- The particular square-root bound used by Step 2: the coefficient
supremum is at most twice the encoder displacement in the normalized norm. -/
theorem encoder_worst_root {d : ℕ} [AddCommGroup V] [Module (ZMod 2) V]
    [Nonempty S] [DecidableEq V] (b : Module.Basis (Fin d) (ZMod 2) V) (label : S → V)
    (hweight : ∀ a, (1 : ℝ) / (2 * (Fintype.card V : ℝ)) ≤
      (#{s ∈ (Finset.univ : Finset S) | label s = a} : ℝ) / (Fintype.card S : ℝ))
    (T : V →+ Additive (unitary (Matrix n n ℂ))) (X : Matrix n n ℂ) (a : V) :
    rootEnergy (T a).toMul X ≤
      4 * rootEnergy (blocks (fun s => (T (label s)).toMul)) (embed (S := S) X) := by
  rw [blocks_energy]
  have h := gravitate_to_encoder label hweight (fun z => rootEnergy (T z).toMul X)
    (fun z => rootEnergy_nonneg (T z).toMul X)
  linarith only [h, rootEnergy_uniform b T X a]

end

end HaltingLCS.CenterWalk
