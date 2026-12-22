import ComplexRootSpectral
import DetectingDisplacement
import Papers.LowTotalDegree.BCSHalting.MatrixConjugationRepresentation
import Mathlib.Tactic

set_option autoImplicit false

namespace HaltingLCS.CenterWalk

open HaltingLCS.DetectingSupport HaltingLCS.SpectralRoots
open Papers.LowTotalDegree.BCSHalting
open EffectiveMatrixSOS MatrixConjugationRepresentation Filter
open scoped BigOperators Matrix.Norms.Frobenius Topology

noncomputable section

variable {V Ω n : Type} [Fintype V] [AddCommGroup V] [Module (ZMod 2) V]
  [Fintype Ω] [Fintype n] [DecidableEq n]

def rootEnergy (U : unitary (Matrix n n ℂ)) (X : Matrix n n ℂ) : ℝ :=
  (‖(U : Matrix n n ℂ) * X - X * (U : Matrix n n ℂ)‖ /
    Real.sqrt (Fintype.card n : ℝ)) ^ 2

theorem rootEnergy_nonneg (U : unitary (Matrix n n ℂ)) (X : Matrix n n ℂ) :
    0 ≤ rootEnergy U X := sq_nonneg _

/-- Exactly the normalized Hilbert–Schmidt energy. This comparison is
pointwise in the unsampled coefficient and valid for complex matrices. -/
theorem rootEnergy_detecting {d : ℕ} (b : Module.Basis (Fin d) (ZMod 2) V)
    (T : V →+ Additive (unitary (Matrix n n ℂ))) (X : Matrix n n ℂ)
    (s : Ω → V) (p : ℝ) (hp : 0 < p) (hd : Detecting p s) (a : V) :
    rootEnergy (T a).toMul X ≤ p⁻¹ * (𝔼 z : Ω, rootEnergy (T (s z)).toMul X) := by
  let _ := InnerProductSpace.rclikeToReal ℂ (HS n)
  let U := realRootAction (rep.comp T.toMultiplicativeLeft)
  have ht (x : V) :
      ‖U (Multiplicative.ofAdd x) (normalizedVec X) - normalizedVec X‖ ^ 2 =
        rootEnergy (T x).toMul X := by
    rw [show U (Multiplicative.ofAdd x) (normalizedVec X) =
      rep (T x).toMul (normalizedVec X) from rfl, norm_rep_displacement]
    rfl
  simpa only [ht] using displacement_detecting b U (normalizedVec X) s p hp hd a

theorem rootEnergy_uniform {d : ℕ} (b : Module.Basis (Fin d) (ZMod 2) V)
    (T : V →+ Additive (unitary (Matrix n n ℂ))) (X : Matrix n n ℂ) (a : V) :
    rootEnergy (T a).toMul X ≤ 2 * (𝔼 z : V, rootEnergy (T z).toMul X) := by
  simpa only [id_eq, show ((1 / 2 : ℝ)⁻¹) = 2 by norm_num] using
    rootEnergy_detecting b T X id (1/2) (by norm_num) uniform_detecting a

variable {ι : Type} (l : Filter ι)

/-- Choosing a maximizer at each finite index proves the converse for a
growing family; neither bounded dimension nor a fixed root list is used. -/
theorem all_sections_iff_mean_null (V₀ : ι → Type)
    [∀ i, Fintype (V₀ i)] [∀ i, Nonempty (V₀ i)]
    (e : ∀ i, V₀ i → ℝ) (hn : ∀ i a, 0 ≤ e i a)
    (hc : ∀ i a, e i a ≤ 2 * (𝔼 z : V₀ i, e i z)) :
    (∀ a : ∀ i, V₀ i, Tendsto (fun i => e i (a i)) l (𝓝 0)) ↔
      Tendsto (fun i => 𝔼 z : V₀ i, e i z) l (𝓝 0) := by
  constructor
  · intro h
    classical
    have chooseMax (i : ι) : ∃ a : V₀ i, ∀ b, e i b ≤ e i a := by
      obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ (e i) Finset.univ_nonempty
      exact ⟨a, fun b => ha b (Finset.mem_univ b)⟩
    choose maxPos hmax using chooseMax
    apply tendsto_const_nhds.squeeze (h maxPos)
    · exact fun i => Finset.expect_nonneg (fun a _ => hn i a)
    · intro i
      have hle := Finset.expect_le_expect
        (s := (Finset.univ : Finset (V₀ i))) (fun a _ => hmax i a)
      simpa only [Fintype.expect_const] using hle
  · intro h a
    have hle := h.const_mul 2
    rw [mul_zero] at hle
    exact tendsto_const_nhds.squeeze hle (fun i => hn i (a i)) (fun i => hc i (a i))

end

end HaltingLCS.CenterWalk
