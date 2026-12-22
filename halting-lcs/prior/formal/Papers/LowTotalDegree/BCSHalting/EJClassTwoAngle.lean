module

public import Papers.LowTotalDegree.BCSHalting.HilbertSubgroupProjection
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Tactic

/-! A characteristic-two proof of the class-two angle bound used in
Ershov–Jaikin-Zapirain, Proposition 4.8 and Claim 5.6.  An involutory
central commutator splits the representation into two orthogonal
pieces. On its negative eigenspace one generator sends a fixed space
to an orthogonal copy. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.EJClassTwoAngle

open HilbertSubgroupProjection
open scoped InnerProductSpace

variable {G H : Type*} [Group G] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H]
variable (U : G →* H ≃ₗᵢ[ℝ] H)

def commutator (x y : G) : G := x * y * x⁻¹ * y⁻¹

omit [CompleteSpace H] in
private theorem inner_invariant (a : G) (v w : H) :
    ⟪U a v, U a w⟫_ℝ = ⟪v, w⟫_ℝ :=
  LinearIsometryEquiv.inner_map_map _ _ _

omit [CompleteSpace H] in
private theorem real_norm_sq_add (v w : H) (h : ⟪v, w⟫_ℝ = 0) :
    ‖v + w‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
  rw [norm_add_sq_real, h]
  ring

/-- On a negative central-character piece, a single commutator
already yields the squared-angle constant 1/2. -/
theorem norm_proj_sq_of_commutator_neg
    (Y : Subgroup G) (v : H) (x y : G) (hy : y ∈ Y)
    (hxv : U x v = v)
    (hzx : Commute (commutator x y) x)
    (hzNorm : commutator x y ∈ Subgroup.normalizer (Y : Set G))
    (hzv : U (commutator x y) v = -v) :
    2 * ‖expectation U Y v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  let w := expectation U Y v
  have hw : w ∈ fixed U Y := ((fixed U Y).orthogonalProjectionOnto v).property
  have hyw : U y w = w := hw _ hy
  have hzw : U (commutator x y) w = -w := by
    change U (commutator x y) (expectation U Y v) = _
    rw [expectation_normalizer U Y _ hzNorm, hzv, map_neg]
  have hyxw : U y (U x w) = - U x w := by
    rw [← act_mul]
    have hyx : y * x = (commutator x y)⁻¹ * x * y := by
      simp only [commutator]
      group
    rw [hyx, act_mul, act_mul, hyw]
    rw [← act_mul, hzx.inv_left.eq, act_mul]
    have hzinv : U (commutator x y)⁻¹ w = -w := by
      apply (U (commutator x y)).injective
      rw [← act_mul, mul_inv_cancel, map_one]
      change w = U (commutator x y) (-w)
      rw [map_neg, hzw, neg_neg]
    rw [hzinv, map_neg]
  have horth : ⟪w, U x w⟫_ℝ = 0 := by
    have h := inner_invariant U y w (U x w)
    rw [hyw, hyxw, inner_neg_right] at h
    linarith
  have hn : ‖w + U x w‖ ^ 2 = 2 * ‖w‖ ^ 2 := by
    rw [real_norm_sq_add w _ horth, (U x).norm_map]
    ring
  have hiw : ⟪v, w⟫_ℝ = ‖w‖ ^ 2 := by
    have he : ⟪v - w, w⟫_ℝ = 0 := Submodule.starProjection_inner_eq_zero v w hw
    rw [inner_sub_left, real_inner_self_eq_norm_sq] at he
    linarith
  have hip : ⟪v, w + U x w⟫_ℝ = 2 * ‖w‖ ^ 2 := by
    rw [inner_add_right, ← hxv, inner_invariant, hxv, hiw]
    ring
  have hc := real_inner_le_norm v (w + U x w)
  rw [hip] at hc
  have hc2 := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * ‖w‖ ^ 2) hc 2
  simp only [mul_pow, hn] at hc2
  change 2 * ‖w‖ ^ 2 ≤ _
  by_contra! hf
  have hp : 0 < 2 * ‖w‖ ^ 2 :=
    lt_of_le_of_lt (sq_nonneg _) hf
  have hh := mul_lt_mul_of_pos_right hf hp
  nlinarith only [hc2, hh]


private theorem commutes_normalizer (Y : Subgroup G) (z : G)
    (hz : ∀ y ∈ Y, Commute z y) : z ∈ Subgroup.normalizer (Y : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro y
  constructor
  · intro hy
    convert hy using 1
    rw [(hz y hy).eq, mul_assoc, mul_inv_cancel, mul_one]
  · intro h
    have he := (hz _ h).eq
    have he' : z * y * z⁻¹ = y := by
      apply mul_left_cancel (a := z)
      calc
        z * (z * y * z⁻¹) = (z * y * z⁻¹) * z := he
        _ = z * y := by group
    rwa [he'] at h

private def centralPiece {I : Type*} (z : I → G) (s : Finset I) : Subgroup G :=
  Subgroup.closure (z '' (s : Set I))

omit [CompleteSpace H] in
private theorem mem_piece {I : Type*} (z : I → G) (s : Finset I) (v : H) :
    v ∈ fixed U (centralPiece z s) ↔ ∀ i ∈ s, U (z i) v = v := by
  rw [centralPiece, fixed_closure]
  constructor
  · intro h i hi
    exact h _ ⟨i, hi, rfl⟩
  · rintro h _ ⟨i, hi, rfl⟩
    exact h i hi

private theorem normalizes_piece {I : Type*} (z : I → G) (s : Finset I) (g : G)
    (hc : ∀ i ∈ s, Commute g (z i)) :
    g ∈ Subgroup.normalizer (centralPiece z s : Set G) := by
  apply Subgroup.normalizer_le_normalizer_closure
  rw [Subgroup.mem_set_normalizer_iff]
  intro t
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨i, hi, ?_⟩
    rw [(hc i hi).eq, mul_assoc, mul_inv_cancel, mul_one]
  · rintro ⟨i, hi, he⟩
    refine ⟨i, hi, ?_⟩
    calc
      z i = g⁻¹ * (g * z i * g⁻¹) * g := by group
      _ = g⁻¹ * z i * g := by rw [(hc i hi).eq]; group
      _ = t := by rw [he]; group

private def pos (z : G) (v : H) : H := (1 / 2 : ℝ) • (v + U z v)
private def neg (z : G) (v : H) : H := (1 / 2 : ℝ) • (v - U z v)

omit [CompleteSpace H] in
private theorem pos_add_neg (z : G) (v : H) : pos U z v + neg U z v = v := by
  unfold pos neg
  module

omit [CompleteSpace H] in
private theorem invol_apply (z : G) (hz : z * z = 1) (v : H) : U z (U z v) = v := by
  rw [← act_mul, hz, map_one]
  rfl

omit [CompleteSpace H] in
private theorem pos_apply (z : G) (hz : z * z = 1) (v : H) :
    U z (pos U z v) = pos U z v := by
  unfold pos
  rw [map_smul, map_add, invol_apply U z hz, add_comm]

omit [CompleteSpace H] in
private theorem neg_apply (z : G) (hz : z * z = 1) (v : H) :
    U z (neg U z v) = -neg U z v := by
  unfold neg
  rw [map_smul, map_sub, invol_apply U z hz, ← smul_neg, neg_sub]

omit [CompleteSpace H] in
private theorem pos_inner (z : G) (hz : z * z = 1) (v w : H) :
    ⟪w, pos U z v⟫_ℝ = ⟪pos U z w, v⟫_ℝ := by
  have he : ⟪w, U z v⟫_ℝ = ⟪U z w, v⟫_ℝ := by
    conv_rhs => rw [← invol_apply U z hz v, inner_invariant]
  rw [pos, pos, real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right, he]

omit [CompleteSpace H] in
private theorem pos_neg_orth (z : G) {a b : H}
    (ha : U z a = a) (hb : U z b = -b) : ⟪a, b⟫_ℝ = 0 := by
  have he := inner_invariant U z a b
  rw [ha, hb, inner_neg_right] at he
  linarith

open scoped Topology
open Filter

/-- Finite central decompositions yield the same uniform angle bound
after taking the strong limit of the finite complementary projections. -/
theorem norm_proj_sq_of_central_commutators
    {ι : Type*} (X Y : Subgroup G) (x : ι → X) (y : ι → Y)
    (hzX : ∀ i g, g ∈ X → Commute (commutator (x i : G) (y i : G)) g)
    (hzY : ∀ i g, g ∈ Y → Commute (commutator (x i : G) (y i : G)) g)
    (hzz : ∀ i j, Commute (commutator (x i : G) (y i : G)) (commutator (x j : G) (y j : G)))
    (hz2 : ∀ i, commutator (x i : G) (y i : G) * commutator (x i : G) (y i : G) = 1)
    (v : H) (hvX : v ∈ fixed U X)
    (hvZ : v ∈ (fixed U (Subgroup.closure (Set.range (fun i : ι =>
      commutator (x i : G) (y i : G)))) )ᗮ) :
    2 * ‖expectation U Y v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  classical
  let z : ι → G := fun i => commutator (x i : G) (y i : G)
  let M (s : Finset ι) := (fixed U (centralPiece z s))ᗮ
  have hFin : ∀ s v, v ∈ fixed U X → v ∈ M s → 2 * ‖expectation U Y v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro a _ ha
      have he : fixed U (centralPiece z ∅) = ⊤ := by
        ext b
        simp [mem_piece]
      have : a = 0 := by
        simpa only [M, he, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] using ha
      simp [this]
    | @insert j s hj ih =>
      intro a haX ha
      let p := pos U (z j) a
      let q := neg U (z j) a
      have hpq : p + q = a := pos_add_neg U _ _
      have hp : U (z j) p = p := pos_apply U _ (hz2 j) _
      have hq : U (z j) q = -q := neg_apply U _ (hz2 j) _
      have hpX : p ∈ fixed U X := by
        intro g hg
        change U g ((1 / 2 : ℝ) • (a + U (z j) a)) = _
        rw [map_smul, map_add, haX g hg, ← act_mul, (hzX j g hg).symm.eq, act_mul, haX g hg]
        rfl
      have hpM : p ∈ M s := by
        apply (Submodule.mem_orthogonal _ _).2
        intro b hb
        have hb' : pos U (z j) b ∈ fixed U (centralPiece z (insert j s)) := by
          rw [mem_piece]
          intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hi
          · exact pos_apply U _ (hz2 _) _
          · have hb_i := (mem_piece U z s b).1 hb i hi
            unfold pos
            rw [map_smul, map_add, hb_i, ← act_mul, (hzz i j).eq, act_mul, hb_i]
        change ⟪b, pos U (z j) a⟫_ℝ = 0
        rw [pos_inner U _ (hz2 j)]
        exact (Submodule.mem_orthogonal _ _).1 ha _ hb'
      have hbP := ih p hpX hpM
      have hNorm := commutes_normalizer Y (z j) (hzY j)
      have hbQ := norm_proj_sq_of_commutator_neg U Y q (x j) (y j) (y j).property
        (by
          change U (x j : G) ((1 / 2 : ℝ) • (a - U (z j) a)) = _
          rw [map_smul, map_sub, haX _ (x j).property, ← act_mul,
            (hzX j _ (x j).property).symm.eq, act_mul, haX _ (x j).property]
          rfl)
        (hzX j _ (x j).property) hNorm hq
      have hpY : U (z j) (expectation U Y p) = expectation U Y p := by
        rw [expectation_normalizer U Y _ hNorm, hp]
      have hqY : U (z j) (expectation U Y q) = -expectation U Y q := by
        rw [expectation_normalizer U Y _ hNorm, hq, map_neg]
      have he : ‖a‖ ^ 2 = ‖p‖ ^ 2 + ‖q‖ ^ 2 := by
        conv_lhs => rw [← hpq]
        exact real_norm_sq_add _ _ (pos_neg_orth U _ hp hq)
      have hf : ‖expectation U Y a‖ ^ 2 =
          ‖expectation U Y p‖ ^ 2 + ‖expectation U Y q‖ ^ 2 := by
        conv_lhs => rw [← hpq, map_add]
        exact real_norm_sq_add _ _ (pos_neg_orth U _ hpY hqY)
      rw [he, hf]
      linarith only [hbP, hbQ]
  have hmMono : Monotone M := by
    intro s t hst
    apply Submodule.orthogonal_le
    exact fixed_anti U (Subgroup.closure_mono (Set.image_mono hst))
  have hP (s : Finset ι) : (M s).starProjection v ∈ fixed U X := by
    intro g hg
    have hgNorm := normalizes_piece z s g (fun i _ => (hzX i g hg).symm)
    have he : (M s).starProjection v =
        v - expectation U (centralPiece z s) v := by
      exact Submodule.starProjection_orthogonal_val _
    rw [he, map_sub, hvX g hg, expectation_normalizer U _ g hgNorm, hvX g hg]
  have hEq : (⨆ s, M s).topologicalClosure = (fixed U (Subgroup.closure (Set.range z)))ᗮ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure]
    congr 1
    apply le_antisymm
    · intro a ha
      rw [fixed_closure]
      rintro _ ⟨i, rfl⟩
      have ht : M {i} ≤ ⨆ s, M s := le_iSup M {i}
      have ha' := Submodule.orthogonal_le ht ha
      change a ∈ (fixed U (centralPiece z {i}))ᗮᗮ at ha'
      rw [Submodule.orthogonal_orthogonal] at ha'
      exact (mem_piece U z {i} a).1 ha' _ (Finset.mem_singleton_self i)
    · intro a ha
      rw [Submodule.mem_orthogonal]
      intro b hb
      have hs (s : Finset ι) : M s ≤ (fixed U (Subgroup.closure (Set.range z)))ᗮ := by
        apply Submodule.orthogonal_le
        apply fixed_anti U (Subgroup.closure_mono _)
        rintro _ ⟨i, _, rfl⟩
        exact ⟨i, rfl⟩
      have hb' := (iSup_le hs : (⨆ s, M s) ≤ _) hb
      have hh := (Submodule.mem_orthogonal _ _).1 hb' a ha
      rwa [real_inner_comm]
  have hlim := Submodule.starProjection_tendsto_closure_iSup M hmMono v
  have htarget : (⨆ s, M s).topologicalClosure.starProjection v = v := by
    apply Submodule.starProjection_eq_self_iff.mpr
    rwa [hEq]
  rw [htarget] at hlim
  have hlim_proj := ((expectation U Y).continuous.tendsto v).comp hlim
  have hL := tendsto_const_nhds (x := (2 : ℝ)).mul (hlim_proj.norm.pow 2)
  have hR := hlim.norm.pow 2
  exact le_of_tendsto_of_tendsto hL hR
    (Eventually.of_forall fun s => hFin s _ (hP s) ((M s).starProjection_apply_mem v))

end Papers.LowTotalDegree.BCSHalting.EJClassTwoAngle
