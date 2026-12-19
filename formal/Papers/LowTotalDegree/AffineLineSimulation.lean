module

public import Papers.LowTotalDegree.AffineSpaces
public import Papers.LowTotalDegree.RandomDecoding
import Mathlib.Tactic

/-! The pair-to-line sampler and deterministic decoding at the same classical constant. -/

@[expose] public section

namespace Papers.LowTotalDegree.AffineSpaces

open Finset EndToEnd Function

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {k m d : ℕ}

local notation "V" j => (Fin j → F)

/-- The conditional expectation over a uniform ordered pair of distinct block points. -/
noncomputable def pairAverage {X : Type*} [DecidableEq X] (S : Finset X) (f : X × X → ℝ) : ℝ :=
  (∑ p ∈ S.offDiag, f p) / ((S.card : ℝ) * ((S.card : ℝ) - 1))

lemma cast_card_offDiag {X : Type*} [DecidableEq X] (S : Finset X) :
    (S.offDiag.card : ℝ) = (S.card : ℝ) * ((S.card : ℝ) - 1) := by
  rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]
  push_cast
  ring

lemma pairAverage_congr {X : Type*} [DecidableEq X] {S : Finset X} {f g : X × X → ℝ}
    (h : ∀ p ∈ S.offDiag, f p = g p) : pairAverage S f = pairAverage S g :=
  congrArg (fun r : ℝ => r / ((S.card : ℝ) * ((S.card : ℝ) - 1))) (sum_congr rfl h)

lemma pairAverage_mono {X : Type*} [DecidableEq X] {S : Finset X} {f g : X × X → ℝ}
    (h : ∀ p ∈ S.offDiag, f p ≤ g p) : pairAverage S f ≤ pairAverage S g := by
  unfold pairAverage
  rw [← cast_card_offDiag]
  exact div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

lemma pairAverage_const {X : Type*} [DecidableEq X] {S : Finset X} (hS : 2 ≤ S.card) (c : ℝ) :
    pairAverage S (fun _ => c) = c := by
  unfold pairAverage
  have h : (0 : ℝ) < (S.card : ℝ) * (S.card - 1 : ℝ) := by
    have ht : (2 : ℝ) ≤ S.card := by exact_mod_cast hS
    exact mul_pos (by linarith) (by linarith)
  rw [sum_const, nsmul_eq_mul, cast_card_offDiag, mul_comm, mul_div_cancel_right₀ _ h.ne']

/-- For any exact pair law, first choosing the block and then its distinct pair is
equivalent to choosing a uniform distinct ambient pair. -/
lemma pairAverage_expect {X : Type*} [Fintype X] [DecidableEq X] {μ : Finset X → ℝ}
    (hμ : IsPairLaw μ) (f : X × X → ℝ) :
    ∑ S, μ S * pairAverage S f = pairAverage univ f := by
  have hf (S : Finset X) : S.offDiag = univ.filter (fun p : X × X =>
      p.1 ≠ p.2 ∧ p.1 ∈ S ∧ p.2 ∈ S) := by
    ext ⟨x,y⟩; simp [mem_offDiag, and_comm, and_left_comm]
  have he (p : X × X) :
      ∑ S : Finset X, ((μ S * (if p.1 ≠ p.2 ∧ p.1 ∈ S ∧ p.2 ∈ S then f p else 0)) /
        ((S.card : ℝ) * ((S.card : ℝ) - 1))) =
        if p.1 ≠ p.2 then pairProb μ p.1 p.2 * f p else 0 := by
    by_cases h : p.1 ≠ p.2
    · rw [ite_eq_left h, pairProb_def, sum_mul]
      refine sum_congr rfl fun S _ => ?_
      by_cases hs : p.1 ∈ S ∧ p.2 ∈ S
      · rw [ite_eq_left (And.intro h hs), ite_eq_left hs]
        ring
      · rw [ite_eq_right (fun ht => hs ht.2), ite_eq_right hs]
        simp
    · simp [h]
  simp only [pairAverage, hf, sum_filter, ← mul_div_assoc, mul_sum, sum_div]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [he]
  simp only [mem_univ, and_self, and_true, card_univ]
  by_cases h : p.1 ≠ p.2
  · rw [ite_eq_left h, ite_eq_left h, hμ.pair_uniform _ _ h]
    ring
  · simp [h]

/-- The distinct-pair sampler induces the uniform affine-line measure. -/
lemma line_average_eq_pairAverage (hm : 1 ≤ m) (f : Finset (V m) → ℝ) :
    ∑ S, (lineLaw S : ℝ) * f S = pairAverage univ (fun p => f (line p.1 (p.2 - p.1))) := by
  rw [← pairAverage_expect (lineLaw_isPairLaw hm)]
  refine sum_congr rfl fun S _ => ?_
  by_cases hs : lineLaw S = 0
  · simp [hs]
  have hS : S ∈ lines := by by_contra h; simp [lineLaw, h] at hs
  obtain ⟨a,v,hv,rfl⟩ := mem_lines.mp hS
  congr 1
  rw [← pairAverage_const (S := line a v) ((card_line hv).symm ▸ two_le_card_F) (f (line a v))]
  apply pairAverage_congr
  intro p hp
  obtain ⟨hx,hy,hxy⟩ := mem_offDiag.mp hp
  rw [line_eq hv hxy hx hy]

/-- The chart on an affine flat commutes with the line through two points. -/
lemma chart_line {a : (V m)} {L : (V k) →ₗ[F] (V m)} (x y : (V k)) :
    (line x (y - x)).image (fun z => a + L z) =
      line (a + L x) ((a + L y) - (a + L x)) := by
  classical
  have he (t : F) : a + L (x + t • (y - x)) = a + L x + t • ((a + L y) - (a + L x)) := by
    simp only [map_add, map_smul, map_sub, add_sub_add_left_eq_sub, add_assoc]
  ext w
  simp only [mem_image, mem_line]
  constructor
  · rintro ⟨u, ⟨t,rfl⟩, rfl⟩
    exact ⟨t, (he t).symm⟩
  · rintro ⟨t,rfl⟩
    exact ⟨_, ⟨t,rfl⟩, he t⟩

lemma line_subset_flat {a : (V m)} {L : (V k) →ₗ[F] (V m)} {x y : (V m)}
    (hx : x ∈ flat a L) (hy : y ∈ flat a L) : line x (y - x) ⊆ flat a L := by
  obtain ⟨u,rfl⟩ := mem_flat.mp hx
  obtain ⟨v,rfl⟩ := mem_flat.mp hy
  rw [← chart_line]
  exact image_subset_image (subset_univ _)

/-- Pulling both words back along an injective chart preserves relative disagreement. -/
lemma localError_image {X Y A : Type} [DecidableEq X] [DecidableEq Y] [DecidableEq A]
    (S : Finset X) (b : X → Y) (hb : Injective b) (g f : Y → A) :
    localError (S.image b) g f = localError S (g ∘ b) (f ∘ b) := by
  classical
  unfold localError
  rw [card_image_of_injective _ hb]
  have he : ((S.image b).filter fun x => g x ≠ f x) =
      (S.filter fun x => g (b x) ≠ f (b x)).image b := by
    ext y
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨⟨x,hx,rfl⟩, h⟩; exact ⟨x, ⟨hx,h⟩, rfl⟩
    · rintro ⟨x, ⟨hx,h⟩, rfl⟩; exact ⟨⟨x,hx,rfl⟩, h⟩
  rw [he, card_image_of_injective _ hb]
  rfl

/-- The off-diagonal pair set is carried along with both coordinates of an injective chart. -/
lemma offDiag_image {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (S : Finset X) (b : X ↪ Y) :
    (S.image b).offDiag = S.offDiag.map (b.prodMap b) := by
  classical
  ext ⟨x,y⟩
  simp only [mem_offDiag, mem_image, mem_map]
  constructor
  · rintro ⟨⟨u,hu,rfl⟩, ⟨v,hv,rfl⟩, huv⟩
    exact ⟨(u,v), ⟨hu,hv,fun h => huv (congrArg b h)⟩, rfl⟩
  · rintro ⟨⟨u,v⟩, ⟨hu,hv,huv⟩, he⟩
    change (b u, b v) = (x, y) at he
    injection he with h1 h2
    subst x; subst y
    exact ⟨⟨u,hu,rfl⟩, ⟨v,hv,rfl⟩, fun h => huv (b.injective h)⟩

/-- Conditional on the affine flat, drawing a distinct pair, using its line, then evaluating
at a uniform point on that line sees exactly the uniform point law on the flat. -/
theorem pairAverage_lineError_flat (hk : 1 ≤ k) {a : (V m)} {L : (V k) →ₗ[F] (V m)}
    (hL : Injective L) (g f : (V m) → F) :
    pairAverage (flat a L) (fun p => localError (line p.1 (p.2 - p.1)) g f) =
      localError (flat a L) g f := by
  classical
  let φ : (V k) ↪ (V m) := ⟨fun z => a + L z, flat_inj hL⟩
  let f' (T : Finset (V k)) := localError T (g ∘ φ) (f ∘ φ)
  have he : pairAverage (flat a L) (fun p => localError (line p.1 (p.2 - p.1)) g f) =
      pairAverage univ (fun p => f' (line p.1 (p.2 - p.1))) := by
    change pairAverage (univ.image φ) _ = _
    unfold pairAverage
    rw [offDiag_image, sum_map, card_image_of_injective _ φ.injective]
    congr 1
    refine sum_congr rfl fun p _ => ?_
    change localError (line (a + L p.1) ((a + L p.2) - (a + L p.1))) g f = _
    rw [← chart_line]
    exact localError_image _ φ φ.injective g f
  rw [he, ← line_average_eq_pairAverage hk, show (flat a L) = univ.image φ from rfl,
    localError_image _ φ φ.injective]
  simpa only [f', localError, card_univ] using
    average_localError_eq_uniform (lineLaw_isPairLaw hk) (g ∘ φ) (f ∘ φ)

/-- A deterministic best legal line answer cannot have more loss than the randomized
restriction induced from any choice of legal flat answers. -/
theorem classical_from_lines (hk : 1 ≤ k) (hkm : k ≤ m) {R : ℝ}
    (hR : 0 ≤ R) (hClass : Classical (EndToEnd.code F m d) lineLaw R) :
    Classical (EndToEnd.code F m d) (law F k m) R := by
  classical
  intro g hg f
  obtain ⟨p₀,hp₀⟩ := code_nonempty (F := F) (m := m) d
  have hmin (T : Finset (V m)) : ∃ u, Legal (EndToEnd.code F m d) T u ∧
      ∀ v, Legal (EndToEnd.code F m d) T v → localError T u f ≤ localError T v f := by
    let As := univ.filter (fun v : (V m) → F => Legal (EndToEnd.code F m d) T v)
    have hn : As.Nonempty := ⟨p₀, mem_filter.mpr ⟨mem_univ _, p₀, hp₀, fun _ _ => rfl⟩⟩
    obtain ⟨u, hu, h⟩ := exists_min_image As (fun v => localError T v f) hn
    exact ⟨u, (mem_filter.mp hu).2, fun v hv => h v (mem_filter.mpr ⟨mem_univ _,hv⟩)⟩
  choose lineAns hline using hmin
  obtain ⟨P,hP,hDist⟩ := hClass lineAns (fun T _ => (hline T).1) f
  refine ⟨P,hP,hDist.trans (mul_le_mul_of_nonneg_left ?_ hR)⟩
  change ∑ T, lineLaw T * localError T (lineAns T) f ≤ ∑ S, law F k m S * localError S (g S) f
  rw [line_average_eq_pairAverage (by omega : 1 ≤ m),
    ← pairAverage_expect (law_isPairLaw hk hkm)]
  refine sum_le_sum fun S _ => ?_
  by_cases hs : law F k m S = 0
  · simp [hs]
  apply mul_le_mul_of_nonneg_left _ (law_nonneg S)
  have hS : S ∈ flats F k m := by by_contra h; simp [law, h] at hs
  obtain ⟨a,L,hL,hSL⟩ := mem_flats.mp hS
  rw [← hSL, ← pairAverage_lineError_flat hk hL]
  apply pairAverage_mono
  intro p hp
  have hsub := line_subset_flat (mem_offDiag.mp hp).1 (mem_offDiag.mp hp).2.1
  have hlegal : Legal (EndToEnd.code F m d) (line p.1 (p.2 - p.1)) (g (flat a L)) := by
    obtain ⟨u,hu,he⟩ := hg S hs
    exact ⟨u, hu, fun x hx => by rw [hSL]; exact he x (hSL ▸ hsub hx)⟩
  exact (hline _).2 _ hlegal

end Papers.LowTotalDegree.AffineSpaces
