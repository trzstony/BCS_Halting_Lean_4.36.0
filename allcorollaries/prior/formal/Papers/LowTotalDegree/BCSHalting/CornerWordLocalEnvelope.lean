module
public import Papers.LowTotalDegree.BCSHalting.CornerBasisTransfer
public import Papers.LowTotalDegree.BCSHalting.CornerWordTable
public import Papers.LowTotalDegree.BCSHalting.ALTProjectionTrace
import Mathlib.Tactic

/-! The global sum bound gives one normalized, rank-weighted local
squared error envelope on the actual polar corner unitaries. -/
@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.CornerWordLocalEnvelope
open Matrix Finset SlofstraSixRows CornerWordTransport CornerBasisTransfer
open UniformWordProjections
open scoped BigOperators Matrix.Norms.Frobenius ComplexOrder
variable {n Y A R : Type} [Fintype n] [DecidableEq n] [Nonempty n]
  [Fintype Y] [Fintype R]
local notation "M" => Matrix n n ℂ

noncomputable def mass (Q : M) : ℝ := Q.trace.re / (Fintype.card n : ℝ)

omit [DecidableEq n] in
theorem mass_pos {Q : M} (hq : Q.IsHermitian) (hid : Q * Q = Q) (hn : Q ≠ 0) :
    0 < mass Q := by
  classical
  obtain ⟨B⟩ := exists_basis Q hq hid hn
  have htrace : (CornerTraceScaling.coordProj B.mask).trace = Q.trace := by
    rw [← B.coord]
    rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      show star ((star B.W : unitary M) : M) * ((star B.W : unitary M) : M) = 1 from
        Unitary.coe_star_mul_self (star B.W), one_mul]
  have := B.nonempty
  rw [mass, ← htrace, CornerTraceScaling.trace_coordProj]
  positivity

theorem exists_normalized_envelope {q : Y → M} (hq : Partition q)
    (hn : ∀ y, q y ≠ 0) (U : A → unitary M)
    (V : ∀ y, A → CornerUnitary (q y)) (u v : R → List A)
    (b : Y → ℝ) (hb : ∀ y, 0 ≤ b y)
    (hc : ∀ y a, ‖(U a : M) * q y - (V y a).val‖ ≤ b y)
    (l : ℕ) (hlen : ∀ r, (u r).length + (v r).length ≤ l) :
    ∃ (B : ∀ y, CornerCoordinates (q y)) (e : Y → ℝ), (∀ y, 0 ≤ e y) ∧
      (∀ y r, hsDistance ((u r |>.map (fun a => cornerUnitary (B y) (V y a))).prod)
        ((v r |>.map (fun a => cornerUnitary (B y) (V y a))).prod) ^ 2 ≤ e y) ∧
      (∑ y, mass (q y) * e y) =
        (2 * (l : ℝ) ^ 2 * (∑ y, b y ^ 2) +
          2 * ∑ r, ‖((u r |>.map U).prod : M) - ((v r |>.map U).prod : M)‖ ^ 2) /
          (Fintype.card n : ℝ) := by
  classical
  let B (y : Y) := Classical.choice (exists_basis (q y) (hq.pos y).isHermitian (hq.idem y) (hn y))
  obtain ⟨e, he, hbound, hsum⟩ := CornerWordTable.exists_envelope hq U V u v b hb hc l hlen
  let c := (Fintype.card n : ℝ)
  let e' (y : Y) := e y / c / mass (q y)
  have hp (y : Y) : 0 < mass (q y) := mass_pos (hq.pos y).isHermitian (hq.idem y) (hn y)
  refine ⟨B, e', fun y => div_nonneg (div_nonneg (he y) (by positivity)) (hp y).le, ?_, ?_⟩
  · intro y r
    change _ ≤ e y / c / mass (q y)
    rw [le_div_iff₀ (hp y), mul_comm,
      ← unitary_word (B y) (hq.pos y).isHermitian (hq.idem y),
      ← unitary_word (B y) (hq.pos y).isHermitian (hq.idem y)]
    rw [mass, mass_distance]
    exact div_le_div_of_nonneg_right (hbound y r) (by positivity)
  · calc
      _ = ∑ y, e y / c := by
        apply sum_congr rfl
        intro y _
        simp only [e']
        field_simp [(hp y).ne']
      _ = _ := by rw [← sum_div, hsum]

end Papers.LowTotalDegree.BCSHalting.CornerWordLocalEnvelope
