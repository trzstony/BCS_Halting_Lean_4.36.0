module

public import Papers.LowTotalDegree.Resolvent
public import Papers.LowTotalDegree.CycleSharpness
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Proposition 2.3: sharpness of the resolvent inequality on a finite cycle

Source: revised `label-free-final.tex`, Section 2.4, Proposition `prop:sharp` and its proof.

## The instance

Fix `k`, `w = 2k + 1`, a cycle `ℤ/N` and `b > 0`. Vertex `i` has the `w` neighbors `i + h − k`,
`0 ≤ h < w`. Atoms are the ordered neighbor pairs `(i, h)`, with value `b^{i + j}` (`j = i + h − k`,
representatives in `[0, N)`) and map
`Ψ_{(i,h)}(X) = (1/2w) (X_{jj} E_{ii} + X_{ii} E_{jj})`.

The source attaches one map to each value `r` of the sum `i + j`, summing over ordered pairs; here
each ordered pair carries the symmetrized half of its contribution, which makes every atom
self-adjoint as `ResolventData` requires. Splitting a spectral atom into atoms with the same
value changes neither the hypotheses' content nor `p(D₂/H)`, and the induced law is the one in
the source (uniform oriented middle edge, independent uniform neighbors at both ends).

## Main results

* `data` — the instance; it satisfies all hypotheses of Lemma 2.2 (`ResolventData`).
* `middle_eq` — `p(D₂/H) = (N w³)⁻¹ ∑_{i,h,h₁,h₃} b^{i+j}/(b^{u+i} + b^{i+j} + b^{j+v})`.
* `middle_le` — `p(D₂/H) ≤ 1/6 + 1/(2w) + 1/(3w²) + 1/b + 4k/N` for `b > 1`.
* `prop_sharp` — **Proposition 2.3**: with `b = w`, `N = w²` (`k ≥ 1`),
  `p(D₂/H) → 1/6` and `p((D₂ + D₃)/H) → 7/12` as `k → ∞`.
-/

@[expose] public section

namespace Papers.LowTotalDegree

open Matrix Finset Filter Topology
open scoped ComplexOrder

namespace Cycle

variable (k N : ℕ) [NeZero N]

/-- The neighbor `i + (h − k)`. -/
def nb (i : ZMod N) (h : Fin (2 * k + 1)) : ZMod N := i + (((h : ℕ) : ℤ) - k : ℤ)

/-- The value `b^{x + y}` of an edge, using representatives in `[0, N)`. -/
noncomputable def val (b : ℝ) (x y : ZMod N) : ℝ := b ^ (x.val + y.val)

/-- The normalization `1/(2w)`. -/
noncomputable def cst : ℝ := 1 / (2 * (2 * k + 1))

variable {k N}

omit [NeZero N] in
lemma val_comm (b : ℝ) (x y : ZMod N) : val N b x y = val N b y x := by
  unfold val; rw [add_comm]

lemma rev_cast (h : Fin (2 * k + 1)) : (((Fin.rev h : ℕ) : ℤ)) = 2 * k - h := by
  have := h.isLt
  rw [Fin.val_rev]; omega

omit [NeZero N] in
lemma nb_rev (i : ZMod N) (h : Fin (2 * k + 1)) : nb k N (nb k N i h) (Fin.rev h) = i := by
  simp only [nb, rev_cast]; push_cast; ring

omit [NeZero N] in
lemma nb_eq_iff {i x : ZMod N} {h : Fin (2 * k + 1)} :
    nb k N i h = x ↔ i = nb k N x (Fin.rev h) := by
  constructor
  · rintro rfl; rw [nb_rev]
  · rintro rfl
    have := nb_rev (k := k) x (Fin.rev h)
    rwa [Fin.rev_rev] at this

lemma cst_mul : 2 * (2 * (k : ℝ) + 1) * cst k = 1 := by
  unfold cst; field_simp

lemma cst_nonneg : 0 ≤ cst k := by unfold cst; positivity

/-! ### The maps -/

/-- `X ↦ c (X_{yy} E_{xx} + X_{xx} E_{yy})`. -/
noncomputable def psi (x y : ZMod N) :
    Matrix (ZMod N) (ZMod N) ℂ →ₗ[ℂ] Matrix (ZMod N) (ZMod N) ℂ where
  toFun X := diagonal fun z =>
    ((cst k : ℝ) : ℂ) * ((if z = x then X y y else 0) + (if z = y then X x x else 0))
  map_add' X Y := by
    ext z z'
    simp only [diagonal_apply, Matrix.add_apply]
    split_ifs <;> ring
  map_smul' a X := by
    ext z z'
    simp only [diagonal_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

omit [NeZero N] in
lemma psi_pos (x y : ZMod N) : IsPositiveMap (psi (k := k) x y) := by
  intro X hX
  change (diagonal _).PosSemidef
  rw [posSemidef_diagonal_iff]
  intro z
  have hc : (0 : ℂ) ≤ ((cst k : ℝ) : ℂ) := Complex.zero_le_real.mpr cst_nonneg
  refine mul_nonneg hc (add_nonneg ?_ ?_)
  · split_ifs
    · exact hX.diag_nonneg
    · exact le_rfl
  · split_ifs
    · exact hX.diag_nonneg
    · exact le_rfl

lemma psi_selfAdj (x y : ZMod N) : IsHSSelfAdjoint (psi (k := k) x y) := by
  intro A C
  change (Aᴴ * diagonal _).trace = ((diagonal _)ᴴ * C).trace
  rw [diagonal_conjTranspose]
  have hs : ∀ (p : Prop) [Decidable p] (u : ℂ), star (if p then u else 0) =
      if p then star u else 0 := by
    intro p _ u; split_ifs <;> simp
  simp only [Matrix.trace, Matrix.diag, mul_diagonal, diagonal_mul, Pi.star_apply,
    conjTranspose_apply, star_mul', star_add, hs, Complex.star_def, Complex.conj_ofReal,
    mul_add, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

omit [NeZero N] in
lemma psi_diag (x y : ZMod N) (v : ZMod N → ℝ) :
    psi (k := k) x y (diagonal fun z => (v z : ℂ)) =
      diagonal fun z => ((cst k * ((if z = x then v y else 0) + (if z = y then v x else 0)) :
        ℝ) : ℂ) := by
  change diagonal _ = _
  congr 1; funext z
  simp only [diagonal_apply_eq]
  split_ifs <;> push_cast <;> ring

omit [NeZero N] in
lemma one_eq_diag : (1 : Matrix (ZMod N) (ZMod N) ℂ) = diagonal fun _ => ((1 : ℝ) : ℂ) := by
  rw [Complex.ofReal_one, diagonal_one]

/-! ### Averages over atoms -/

/-- The diagonal of `M_a = Ψ_a(I)`. -/
noncomputable def mv (a : ZMod N × Fin (2 * k + 1)) (z : ZMod N) : ℝ :=
  cst k * ((if z = a.1 then 1 else 0) + (if z = nb k N a.1 a.2 then 1 else 0))

/-- Summing an atom function against `M_a` at a vertex averages over the vertex's neighbors. -/
lemma sum_mv (b : ℝ) (x : ZMod N) (g : ℝ → ℝ) :
    ∑ a : ZMod N × Fin (2 * k + 1), mv a x * g (val N b a.1 (nb k N a.1 a.2)) =
      (1 / (2 * k + 1)) * ∑ h : Fin (2 * k + 1), g (val N b x (nb k N x h)) := by
  have h1 : ∑ a : ZMod N × Fin (2 * k + 1),
      (if x = a.1 then 1 else 0) * g (val N b a.1 (nb k N a.1 a.2)) =
        ∑ h : Fin (2 * k + 1), g (val N b x (nb k N x h)) := by
    rw [Fintype.sum_prod_type]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero]
    rw [Finset.sum_ite_eq]
    simp
  have h2 : ∑ a : ZMod N × Fin (2 * k + 1),
      (if x = nb k N a.1 a.2 then 1 else 0) * g (val N b a.1 (nb k N a.1 a.2)) =
        ∑ h : Fin (2 * k + 1), g (val N b x (nb k N x h)) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have : ∀ h : Fin (2 * k + 1), ∑ i : ZMod N,
        (if x = nb k N i h then 1 else 0) * g (val N b i (nb k N i h)) =
          g (val N b x (nb k N x (Fin.rev h))) := by
      intro h
      simp only [ite_mul, one_mul, zero_mul]
      simp_rw [eq_comm (a := x), nb_eq_iff]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ite_true]
      rw [val_comm]
      congr 2
      have := nb_rev (k := k) x (Fin.rev h)
      rw [Fin.rev_rev] at this
      exact this.symm ▸ rfl
    simp only [this]
    exact Equiv.sum_comp Fin.revPerm (fun h => g (val N b x (nb k N x h)))
  have hsplit : ∀ a : ZMod N × Fin (2 * k + 1), mv a x * g (val N b a.1 (nb k N a.1 a.2)) =
      cst k * ((if x = a.1 then 1 else 0) * g (val N b a.1 (nb k N a.1 a.2)) +
        (if x = nb k N a.1 a.2 then 1 else 0) * g (val N b a.1 (nb k N a.1 a.2))) := by
    intro a; unfold mv; ring
  simp only [hsplit]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, h1, h2]
  have e : cst k = 1 / (2 * (2 * (k : ℝ) + 1)) := rfl
  rw [e]; field_simp; ring

/-! ### The instance -/

lemma unital : ∑ a : ZMod N × Fin (2 * k + 1), psi (k := k) a.1 (nb k N a.1 a.2) 1 = 1 := by
  rw [one_eq_diag]
  simp only [psi_diag]
  ext z z'
  rw [Matrix.sum_apply]
  by_cases hz : z = z'
  · subst hz
    simp only [diagonal_apply_eq]
    have := sum_mv (k := k) (N := N) 1 z (fun _ => 1)
    simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      at this
    have hcast : ∑ a : ZMod N × Fin (2 * k + 1), (((cst k * ((if z = a.1 then (1 : ℝ) else 0) +
        (if z = nb k N a.1 a.2 then 1 else 0))) : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sum]
      congr 1
      have h' : ∀ a : ZMod N × Fin (2 * k + 1), cst k * ((if z = a.1 then (1 : ℝ) else 0) +
          (if z = nb k N a.1 a.2 then 1 else 0)) = mv a z := fun a => rfl
      simp only [h', this]
      push_cast
      field_simp
    simpa using hcast
  · simp [diagonal_apply_ne _ hz]

/-- **The cycle instance** of Lemma 2.2. -/
noncomputable def data (b : ℝ) (hb : 0 < b) :
    ResolventData (ZMod N) (ZMod N × Fin (2 * k + 1)) where
  Ψ a := psi (k := k) a.1 (nb k N a.1 a.2)
  d a := val N b a.1 (nb k N a.1 a.2)
  pos _ := psi_pos _ _
  selfAdj _ := psi_selfAdj _ _
  unital := unital
  d_pos _ := pow_pos hb _

/-! ### The induced law -/

variable (b : ℝ) (hb : 0 < b)

lemma M_eq (a : ZMod N × Fin (2 * k + 1)) :
    (data (k := k) (N := N) b hb).M a = diagonal fun z => ((mv a z : ℝ) : ℂ) := by
  change psi (k := k) a.1 (nb k N a.1 a.2) 1 = _
  rw [one_eq_diag, psi_diag]
  rfl

lemma d_eq (a : ZMod N × Fin (2 * k + 1)) :
    (data (k := k) (N := N) b hb).d a = val N b a.1 (nb k N a.1 a.2) := rfl

/-- `p(e_a ⊗ e_b ⊗ e_c) = (c/N)(M_a(b₁) M_c(b₂) + M_a(b₂) M_c(b₁))`. -/
lemma p_eq (a e c : ZMod N × Fin (2 * k + 1)) :
    (data (k := k) (N := N) b hb).p a e c =
      cst k / N * (mv a e.1 * mv c (nb k N e.1 e.2) + mv a (nb k N e.1 e.2) * mv c e.1) := by
  unfold ResolventData.p
  rw [M_eq, M_eq]
  change ((diagonal fun z => ((mv a z : ℝ) : ℂ)) *
    psi (k := k) e.1 (nb k N e.1 e.2) (diagonal fun z => ((mv c z : ℝ) : ℂ))).trace.re /
      Fintype.card (ZMod N) = _
  rw [psi_diag, diagonal_mul_diagonal, trace_diagonal, ZMod.card]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re]
  simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  ring

/-- Double neighbor average. -/
lemma sum_mv2 (x y : ZMod N) (F : ℝ → ℝ → ℝ) :
    ∑ a : ZMod N × Fin (2 * k + 1), ∑ c : ZMod N × Fin (2 * k + 1),
      mv a x * mv c y * F (val N b a.1 (nb k N a.1 a.2)) (val N b c.1 (nb k N c.1 c.2)) =
    (1 / (2 * k + 1)) ^ 2 * ∑ h₁ : Fin (2 * k + 1), ∑ h₃ : Fin (2 * k + 1),
      F (val N b x (nb k N x h₁)) (val N b y (nb k N y h₃)) := by
  have hin : ∀ a : ZMod N × Fin (2 * k + 1), ∑ c : ZMod N × Fin (2 * k + 1),
      mv a x * mv c y * F (val N b a.1 (nb k N a.1 a.2)) (val N b c.1 (nb k N c.1 c.2)) =
      mv a x * ((1 / (2 * k + 1)) * ∑ h₃ : Fin (2 * k + 1),
        F (val N b a.1 (nb k N a.1 a.2)) (val N b y (nb k N y h₃))) := by
    intro a
    rw [← sum_mv b y (fun t => F (val N b a.1 (nb k N a.1 a.2)) t), Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  simp only [hin]
  rw [sum_mv b x (fun s => (1 / (2 * k + 1)) * ∑ h₃ : Fin (2 * k + 1),
    F s (val N b y (nb k N y h₃)))]
  rw [← Finset.mul_sum, ← mul_assoc, sq]

/-- The middle fraction of one configuration `(i, h, h₁, h₃)`:
`b^{i+j}/(b^{u+i} + b^{i+j} + b^{j+v})` with `j = i+h−k`, `u = i+h₁−k`, `v = j+h₃−k`. -/
noncomputable def Fr (i : ZMod N) (h h₁ h₃ : Fin (2 * k + 1)) : ℝ :=
  val N b i (nb k N i h) / (val N b i (nb k N i h₁) + val N b i (nb k N i h) +
    val N b (nb k N i h) (nb k N (nb k N i h) h₃))

/-- **The induced law.** `p(D₂/H) = (N w³)⁻¹ ∑_{i,h,h₁,h₃} Fr`. -/
lemma middle_eq : (data (k := k) (N := N) b hb).middle =
    1 / (N * (2 * k + 1) ^ 3) * ∑ i : ZMod N, ∑ h : Fin (2 * k + 1), ∑ h₁ : Fin (2 * k + 1),
      ∑ h₃ : Fin (2 * k + 1), Fr (k := k) (N := N) b i h h₁ h₃ := by
  unfold ResolventData.middle
  simp only [p_eq, d_eq]
  rw [Finset.sum_comm]
  have hb' : ∀ e : ZMod N × Fin (2 * k + 1), ∑ a : ZMod N × Fin (2 * k + 1),
      ∑ c : ZMod N × Fin (2 * k + 1), cst k / N * (mv a e.1 * mv c (nb k N e.1 e.2) +
        mv a (nb k N e.1 e.2) * mv c e.1) * (val N b e.1 (nb k N e.1 e.2) /
          (val N b a.1 (nb k N a.1 a.2) + val N b e.1 (nb k N e.1 e.2) +
            val N b c.1 (nb k N c.1 c.2))) =
      1 / (N * (2 * k + 1) ^ 3) * ∑ h₁ : Fin (2 * k + 1), ∑ h₃ : Fin (2 * k + 1),
        Fr (k := k) (N := N) b e.1 e.2 h₁ h₃ := by
    intro e
    set j := nb k N e.1 e.2
    set D := val N b e.1 j
    set F : ℝ → ℝ → ℝ := fun s t => D / (s + D + t)
    have hsplit : ∀ a c : ZMod N × Fin (2 * k + 1), cst k / N * (mv a e.1 * mv c j +
        mv a j * mv c e.1) * (D / (val N b a.1 (nb k N a.1 a.2) + D +
          val N b c.1 (nb k N c.1 c.2))) =
        cst k / N * (mv a e.1 * mv c j * F (val N b a.1 (nb k N a.1 a.2))
          (val N b c.1 (nb k N c.1 c.2)) + mv a j * mv c e.1 *
            F (val N b a.1 (nb k N a.1 a.2)) (val N b c.1 (nb k N c.1 c.2))) := by
      intro a c; simp only [F]; ring
    simp only [hsplit, ← Finset.mul_sum, Finset.sum_add_distrib]
    rw [sum_mv2 b e.1 j F, sum_mv2 b j e.1 F]
    have hsym : ∑ h₁ : Fin (2 * k + 1), ∑ h₃ : Fin (2 * k + 1),
        F (val N b j (nb k N j h₁)) (val N b e.1 (nb k N e.1 h₃)) =
        ∑ h₁ : Fin (2 * k + 1), ∑ h₃ : Fin (2 * k + 1),
          F (val N b e.1 (nb k N e.1 h₁)) (val N b j (nb k N j h₃)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      simp only [F]; ring
    rw [hsym]
    have hFr : ∀ h₁ h₃ : Fin (2 * k + 1), F (val N b e.1 (nb k N e.1 h₁))
        (val N b j (nb k N j h₃)) = Fr (k := k) (N := N) b e.1 e.2 h₁ h₃ := fun _ _ => rfl
    simp only [hFr]
    have e1 : cst k = 1 / (2 * (2 * (k : ℝ) + 1)) := rfl
    rw [e1]
    have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
    field_simp
    ring
  rw [Finset.sum_congr rfl fun e _ => hb' e, ← Finset.mul_sum, Fintype.sum_prod_type]

/-! ### Bounds -/

omit [NeZero N] in
lemma Fr_le_one (hb : 0 < b) (i : ZMod N) (h h₁ h₃ : Fin (2 * k + 1)) :
    Fr (k := k) (N := N) b i h h₁ h₃ ≤ 1 := by
  unfold Fr val
  have h1 := pow_pos hb (i.val + (nb k N i h₁).val)
  have h2 := pow_pos hb (i.val + (nb k N i h).val)
  have h3 := pow_pos hb ((nb k N i h).val + (nb k N (nb k N i h) h₃).val)
  rw [div_le_one (by positivity)]
  linarith

lemma nb_val {i : ZMod N} {h : Fin (2 * k + 1)} (hI : k ≤ i.val + h.val)
    (hlt : i.val + h.val - k < N) : (nb k N i h).val = i.val + h.val - k := by
  have : nb k N i h = ((i.val + h.val - k : ℕ) : ZMod N) := by
    rw [nb, Nat.cast_sub hI]
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

omit [NeZero N] in
lemma frac_eq (hb : 0 < b) {e₁ e₂ e₃ : ℕ} :
    b ^ e₂ / (b ^ e₁ + b ^ e₂ + b ^ e₃) =
      1 / (1 + b ^ ((e₁ : ℤ) - e₂) + b ^ ((e₃ : ℤ) - e₂)) := by
  have hb0 : b ≠ 0 := hb.ne'
  rw [zpow_sub₀ hb0, zpow_sub₀ hb0, zpow_natCast, zpow_natCast, zpow_natCast]
  have := pow_pos hb e₂
  have := pow_pos hb e₁
  have := pow_pos hb e₃
  field_simp
  ring

/-- **The middle fraction, away from the wrap-around.** -/
lemma Fr_le_good (hb1 : 1 < b) {i : ZMod N} (hI : 2 * k ≤ i.val) (hI' : i.val + 2 * k < N)
    (h h₁ h₃ : Fin (2 * k + 1)) :
    Fr (k := k) (N := N) b i h h₁ h₃ ≤
      if (h₁ : ℕ) ≤ h ∧ (h : ℕ) + h₃ ≤ 2 * k then 1 else 1 / b := by
  have hh := h.isLt
  have hh₁ := h₁.isLt
  have hh₃ := h₃.isLt
  have hj : (nb k N i h).val = i.val + h.val - k := nb_val (by omega) (by omega)
  have hu : (nb k N i h₁).val = i.val + h₁.val - k := nb_val (by omega) (by omega)
  have hv : (nb k N (nb k N i h) h₃).val = i.val + h.val - k + h₃.val - k := by
    have hv0 := nb_val (k := k) (N := N) (i := nb k N i h) (h := h₃) (by omega) (by omega)
    rw [hv0, hj]
  split_ifs with hc
  · exact Fr_le_one b (by linarith) i h h₁ h₃
  · unfold Fr val
    rw [frac_eq b (by linarith), hj, hu, hv]
    have hnot : ¬ ((h₁ : ℤ) - k ≤ (h : ℤ) - k ∧ (h : ℤ) - k ≤ -((h₃ : ℤ) - k)) := by
      omega
    have key := middle_fraction_le_inv hb1 hnot
    have ex1 : (((i.val + (i.val + h₁.val - k) : ℕ) : ℤ) - ((i.val + (i.val + h.val - k) : ℕ) :
        ℤ)) = ((h₁ : ℤ) - k) - ((h : ℤ) - k) := by omega
    have ex2 : ((((i.val + h.val - k) + (i.val + h.val - k + h₃.val - k)) : ℕ) : ℤ) -
        ((i.val + (i.val + h.val - k) : ℕ) : ℤ) = ((h : ℤ) - k) + ((h₃ : ℤ) - k) := by omega
    rw [ex1, ex2]
    exact key

/-- The count of weakly increasing triples, as a real sum. -/
lemma sum_range_succ_mul (W : ℝ) (m : ℕ) :
    ∑ x ∈ range m, ((x : ℝ) + 1) * (W - x) =
      W * (m * (m + 1) / 2) - (m - 1) * m * (m + 1) / 3 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma count_eq :
    ∑ h : Fin (2 * k + 1), ∑ h₁ : Fin (2 * k + 1), ∑ h₃ : Fin (2 * k + 1),
      (if (h₁ : ℕ) ≤ h ∧ (h : ℕ) + h₃ ≤ 2 * k then (1 : ℝ) else 0) =
    (2 * k + 1) * (2 * k + 2) * (2 * k + 3) / 6 := by
  have hin : ∀ h : Fin (2 * k + 1), ∑ h₁ : Fin (2 * k + 1), ∑ h₃ : Fin (2 * k + 1),
      (if (h₁ : ℕ) ≤ h ∧ (h : ℕ) + h₃ ≤ 2 * k then (1 : ℝ) else 0) =
      ((h : ℝ) + 1) * ((2 * k + 1 : ℝ) - h) := by
    intro h
    have hh := h.isLt
    have hA : ∑ h₁ : Fin (2 * k + 1), (if (h₁ : ℕ) ≤ h then (1 : ℝ) else 0) = (h : ℝ) + 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun n => if n ≤ (h : ℕ) then (1 : ℝ) else 0),
        Finset.sum_boole]
      have : (range (2 * k + 1)).filter (fun n => n ≤ (h : ℕ)) = range (h + 1) := by
        ext n; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [this, card_range]; push_cast; ring
    have hB : ∑ h₃ : Fin (2 * k + 1), (if (h : ℕ) + h₃ ≤ 2 * k then (1 : ℝ) else 0) =
        (2 * k + 1 : ℝ) - h := by
      rw [Fin.sum_univ_eq_sum_range (fun n => if (h : ℕ) + n ≤ 2 * k then (1 : ℝ) else 0),
        Finset.sum_boole]
      have : (range (2 * k + 1)).filter (fun n => (h : ℕ) + n ≤ 2 * k) =
          range (2 * k - h + 1) := by
        ext n; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [this, card_range, Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
    rw [← hA, ← hB, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₃ _ => ?_
    rw [ite_zero_mul_ite_zero, one_mul]
  simp only [hin]
  rw [Fin.sum_univ_eq_sum_range (fun n => ((n : ℝ) + 1) * ((2 * k + 1 : ℝ) - n)),
    sum_range_succ_mul]
  push_cast
  ring

/-- At most `4k` vertices are near the wrap-around. -/
lemma bad_count :
    ∑ i : ZMod N, (if 2 * k ≤ i.val ∧ i.val + 2 * k < N then (0 : ℝ) else 1) ≤ 4 * k := by
  have h1 : ∑ i : ZMod N, (if 2 * k ≤ i.val ∧ i.val + 2 * k < N then (0 : ℝ) else 1) =
      ((Finset.univ.filter fun i : ZMod N => ¬ (2 * k ≤ i.val ∧ i.val + 2 * k < N)).card :
        ℝ) := by
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp_all
  rw [h1]
  have h2 : (Finset.univ.filter fun i : ZMod N => ¬ (2 * k ≤ i.val ∧ i.val + 2 * k < N)).card ≤
      (range (2 * k) ∪ Finset.Ico (N - 2 * k) N).card := by
    refine Finset.card_le_card_of_injOn ZMod.val (fun i hi => ?_)
      (fun x _ y _ hxy => ZMod.val_injective N hxy)
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi
    have := ZMod.val_lt i
    simp only [Finset.coe_union, Finset.coe_range, Finset.coe_Ico, Set.mem_union,
      Set.mem_Iio, Set.mem_Ico]
    omega
  have h3 : (range (2 * k) ∪ Finset.Ico (N - 2 * k) N).card ≤ 4 * k := by
    refine (Finset.card_union_le _ _).trans ?_
    rw [card_range, Nat.card_Ico]; omega
  exact_mod_cast h2.trans h3

/-- **The upper bound** `p(D₂/H) ≤ 1/6 + 1/(2w) + 1/(3w²) + 1/b + 4k/N`. -/
theorem middle_le (hb1 : 1 < b) :
    (data (k := k) (N := N) b (by linarith)).middle ≤
      1 / 6 + 1 / (2 * (2 * k + 1)) + 1 / (3 * (2 * k + 1) ^ 2) + 1 / b + 4 * k / N := by
  have hb0 : 0 < b := by linarith
  rw [middle_eq]
  set w : ℝ := 2 * k + 1 with hw
  have hw0 : 0 < w := by positivity
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  set E : ℝ := ∑ h : Fin (2 * k + 1), ∑ h₁ : Fin (2 * k + 1), ∑ h₃ : Fin (2 * k + 1),
    (if (h₁ : ℕ) ≤ h ∧ (h : ℕ) + h₃ ≤ 2 * k then (1 : ℝ) else 0) with hEdef
  have hE : E = w * (w + 1) * (w + 2) / 6 := by rw [hEdef, count_eq, hw]; ring
  have hcard : ∑ _h : Fin (2 * k + 1), ∑ _h₁ : Fin (2 * k + 1), ∑ _h₃ : Fin (2 * k + 1),
      (1 : ℝ) = w ^ 3 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [hw]; push_cast; ring
  -- per-vertex bound
  have hvert : ∀ i : ZMod N, ∑ h : Fin (2 * k + 1), ∑ h₁ : Fin (2 * k + 1),
      ∑ h₃ : Fin (2 * k + 1), Fr (k := k) (N := N) b i h h₁ h₃ ≤
        (E + w ^ 3 / b) + w ^ 3 *
          (if 2 * k ≤ i.val ∧ i.val + 2 * k < N then (0 : ℝ) else 1) := by
    intro i
    have hE0 : 0 ≤ E := by rw [hE]; positivity
    split_ifs with hgood
    · rw [mul_zero, add_zero]
      calc ∑ h : Fin (2 * k + 1), ∑ h₁ : Fin (2 * k + 1), ∑ h₃ : Fin (2 * k + 1),
            Fr (k := k) (N := N) b i h h₁ h₃
          ≤ ∑ h : Fin (2 * k + 1), ∑ h₁ : Fin (2 * k + 1), ∑ h₃ : Fin (2 * k + 1),
            ((if (h₁ : ℕ) ≤ h ∧ (h : ℕ) + h₃ ≤ 2 * k then (1 : ℝ) else 0) + 1 / b) := by
            refine Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun h₁ _ =>
              Finset.sum_le_sum fun h₃ _ => ?_
            refine (Fr_le_good b hb1 hgood.1 hgood.2 h h₁ h₃).trans ?_
            have : 0 < 1 / b := by positivity
            split_ifs <;> linarith
        _ = E + w ^ 3 / b := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
            rw [hEdef, hw]; push_cast; ring
    · rw [mul_one]
      have : ∑ h : Fin (2 * k + 1), ∑ h₁ : Fin (2 * k + 1), ∑ h₃ : Fin (2 * k + 1),
          Fr (k := k) (N := N) b i h h₁ h₃ ≤ w ^ 3 := by
        rw [← hcard]
        exact Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun h₁ _ =>
          Finset.sum_le_sum fun h₃ _ => Fr_le_one b hb0 i h h₁ h₃
      have : 0 ≤ w ^ 3 / b := by positivity
      linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hvert i
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    ← Finset.mul_sum] at hsum
  have hbad := bad_count (k := k) (N := N)
  have hfinal : ∑ i : ZMod N, ∑ h : Fin (2 * k + 1), ∑ h₁ : Fin (2 * k + 1),
      ∑ h₃ : Fin (2 * k + 1), Fr (k := k) (N := N) b i h h₁ h₃ ≤
        N * (E + w ^ 3 / b) + w ^ 3 * (4 * k) := by
    have := mul_le_mul_of_nonneg_left hbad (by positivity : (0 : ℝ) ≤ w ^ 3)
    linarith
  calc 1 / (N * w ^ 3) * ∑ i : ZMod N, ∑ h : Fin (2 * k + 1), ∑ h₁ : Fin (2 * k + 1),
        ∑ h₃ : Fin (2 * k + 1), Fr (k := k) (N := N) b i h h₁ h₃
      ≤ 1 / (N * w ^ 3) * (N * (E + w ^ 3 / b) + w ^ 3 * (4 * k)) :=
        mul_le_mul_of_nonneg_left hfinal (by positivity)
    _ = 1 / 6 + 1 / (2 * w) + 1 / (3 * w ^ 2) + 1 / b + 4 * k / N := by
        rw [hE]; field_simp; ring

/-! ### Proposition 2.3 -/

instance neZero_sq (k : ℕ) : NeZero ((2 * k + 1) ^ 2) := ⟨by positivity⟩

/-- The instance of Proposition 2.3 with `b = w = 2k + 1` and `N = w²`. -/
noncomputable def sharpData (k : ℕ) :
    ResolventData (ZMod ((2 * k + 1) ^ 2)) (ZMod ((2 * k + 1) ^ 2) × Fin (2 * k + 1)) :=
  data (k := k) (N := (2 * k + 1) ^ 2) (2 * k + 1) (by positivity)

/-- The quantitative form: `1/6 < p(D₂/H) ≤ 1/6 + 7/(2w)` for `k ≥ 1`. -/
theorem sharp_bounds {k : ℕ} (hk : 1 ≤ k) :
    1 / 6 < (sharpData k).middle ∧ (sharpData k).middle ≤ 1 / 6 + 7 / (2 * (2 * k + 1)) := by
  refine ⟨(sharpData k).resolvent_middle, ?_⟩
  have hb1 : (1 : ℝ) < 2 * k + 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have h := middle_le (k := k) (N := (2 * k + 1) ^ 2) (2 * k + 1) hb1
  have hex := excess_le (k := k)
  simp only at hex
  change (data (k := k) (N := (2 * k + 1) ^ 2) (2 * k + 1) _).middle ≤ _
  push_cast at h
  linarith

/-- **Proposition 2.3 (sharpness of Lemma 2.2).** Along the cycle instances,
`p(D₂/H) → 1/6` and `p((D₂+D₃)/H) → 7/12`. -/
theorem prop_sharp :
    Tendsto (fun k => (sharpData k).middle) atTop (𝓝 (1 / 6)) ∧
      Tendsto (fun k => (sharpData k).outer) atTop (𝓝 (7 / 12)) := by
  have hup : Tendsto (fun k : ℕ => (1 / 6 : ℝ) + 7 / (2 * (2 * k + 1))) atTop (𝓝 (1 / 6)) := by
    have hden : Tendsto (fun k : ℕ => (2 * (2 * (k : ℝ) + 1))) atTop atTop :=
      tendsto_atTop_mono (fun k => by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
        tendsto_natCast_atTop_atTop
    have := (tendsto_const_nhds (x := (7 : ℝ))).div_atTop hden
    simpa using this.const_add (1 / 6 : ℝ)
  have hmid : Tendsto (fun k => (sharpData k).middle) atTop (𝓝 (1 / 6)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with k hk
      exact (sharp_bounds hk).1.le
    · filter_upwards [eventually_ge_atTop 1] with k hk
      exact (sharp_bounds hk).2
  refine ⟨hmid, ?_⟩
  have hout : (fun k => (sharpData k).outer) = fun k => (1 + (sharpData k).middle) / 2 :=
    funext fun k => (sharpData k).resolvent_outer.1
  rw [hout]
  have := (hmid.const_add 1).div_const 2
  convert this using 2
  norm_num

end Cycle

end Papers.LowTotalDegree
