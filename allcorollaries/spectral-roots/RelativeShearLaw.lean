import FiniteShearModel
import Mathlib.Tactic

/-! The exact displacement controls on each finite character cutoff,
derived for the actual two Steinberg column entries and named shears. -/

noncomputable section
namespace HaltingLCS.SpectralRoots.RelativeShearLaw

open WordCutoff RootShearCutoffs LinearShearDegrees FiniteColumnSpectrum FiniteShearModel
open Papers.LowTotalDegree.BCSHalting.HilbertSubgroupProjection
open scoped HaltingLCS.SpectralRoots.FiniteColumnSpectrum Topology

set_option linter.unusedSectionVars false

variable {I A G : Type} [Ring A] [CharP A 2] [Algebra (ZMod 2) A]
variable [Group G] [RootSystem I A G]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (U : G →* H ≃ₗᵢ[ℝ] H)
variable (i k j : I) (hi : i ≠ j) (hk : k ≠ j)
variable (D : Submodule (ZMod 2) A) [Fintype D]

local instance cutoffFintype (n : ℕ) : Fintype (level D n) := Fintype.ofFinite _

abbrev restriction (n : ℕ) : Action (level D n × level D n) H :=
  (U.comp (column i k j hi hk)).comp
    (AddMonoidHom.toMultiplicative (pairIncl D n).toAddMonoidHom)

abbrev large (n : ℕ) : Action (Large D n × Large D n) H :=
  restriction U i k j hi hk D (n+1)

abbrev mid (n : ℕ) (o : Bool) : Action (Mid D n) H :=
  restrictAction (large U i k j hi hk D n) (midIntoLarge D n o)

variable (hik : i ≠ k)

theorem mid_intertwine (n : ℕ) (o : Bool) (a : D) (b : Mid D n) (x : H) :
    mid U i k j hi hk D n o (Multiplicative.ofAdd (shearLin D n a b))
      (U (shearRoot i k hik o a.val) x) =
      U (shearRoot i k hik o a.val) (mid U i k j hi hk D n o (Multiplicative.ofAdd b) x) := by
  let s := shearRoot (G := G) i k hik o a.val
  have he (c : Mid D n) : pairIncl D (n+1) (midIntoLarge D n o c) = mixedLin D n o c := by
    cases o <;> rfl
  change U (column i k j hi hk (Multiplicative.ofAdd
        (pairIncl D (n+1) (midIntoLarge D n o (shearEquiv D n a b))))) (U s x) =
      U s (U (column i k j hi hk (Multiplicative.ofAdd
        (pairIncl D (n+1) (midIntoLarge D n o b)))) x)
  rw [he, he, shear_model, ← shear_conj i k j hi hk hik o a.val, ← act_mul, ← act_mul]
  congr 2
  dsimp only [s]
  group

theorem score_le (n : ℕ) (o : Bool) (a : D) (v : H) (hv : ‖v‖ = 1)
    (δ : ℝ) (hMove : ‖U (shearRoot i k hik o a.val) v - v‖ ≤ δ) :
    expect (large U i k j hi hk D n) v
      (fun l => orientationScore D n o a.val (fullPair D n l)) ≤ δ := by
  classical
  let J := mid U i k j hi hk D n o
  let f : Dual (Mid D n) → ℝ := fun l => orientationScore D n o a.val (orientPair D n o l)
  let P : Set (Dual (Mid D n)) := {l | f l = 1}
  let M : Set (Dual (Mid D n)) := {l | f l = -1}
  have hf (l : Dual (Mid D n)) :
      f l = (if l ∈ P then 1 else 0) - (if l ∈ M then 1 else 0) := by
    change f l = (if f l = 1 then 1 else 0) - (if f l = -1 then 1 else 0)
    unfold f orientationScore score
    split
    · norm_num
    · split <;> norm_num
  have he : {l | l.comp (shearLin D n a) ∈ P} = M := by
    ext l
    change f (l.comp (shearLin D n a)) = 1 ↔ f l = -1
    change orientationScore D n o a.val (orientPair D n o (l.comp (shearLin D n a))) = 1 ↔ _
    rw [orientationScore_anti]
    exact neg_eq_iff_eq_neg
  have h := abs_signed_drift_le J (shearLin D n a) (shearLin_involutive D n a)
    (U (shearRoot i k hik o a.val)) (mid_intertwine U i k j hi hk D hik n o a) v hv P M he
  have hx : expect J v f ≤ δ := by
    have heq : f = fun l => (if l ∈ P then 1 else 0) - (if l ∈ M then 1 else 0) := funext hf
    rw [heq]
    exact (le_abs_self _).trans (h.trans hMove)
  change expect (restrictAction (large U i k j hi hk D n) (midIntoLarge D n o)) v f ≤ δ at hx
  rw [expect_restriction] at hx
  simpa only [f, orientationScore_via_mid] using hx

theorem tie_push_le (n : ℕ) (o : Bool) (a : D) (v : H) (hv : ‖v‖ = 1)
    (δ : ℝ) (hMove : ‖U (shearRoot i k hik o a.val) v - v‖ ≤ δ) :
    mass (large U i k j hi hk D n) v
      {l | tied D n (orientedShear o a.val (fullPair D n l))} ≤
    mass (large U i k j hi hk D n) v {l | tied D n (fullPair D n l)} + δ := by
  classical
  let J := mid U i k j hi hk D n o
  let P : Set (Dual (Mid D n)) := {l | tied D n (orientPair D n o l)}
  have h := mass_pushforward_dist_le J (shearLin D n a) (shearLin_involutive D n a)
    (U (shearRoot i k hik o a.val)) (mid_intertwine U i k j hi hk D hik n o a) v hv P
  have hh := (abs_le.mp (h.trans hMove)).1
  change -δ ≤ mass J v P - mass J v {l | l.comp (shearLin D n a) ∈ P} at hh
  have h₁ : mass J v P = mass (large U i k j hi hk D n) v {l | tied D n (fullPair D n l)} := by
    change mass (restrictAction (large U i k j hi hk D n) (midIntoLarge D n o)) v P = _
    rw [mass_preimage]
    congr 1
    ext l
    exact tied_via_mid D n o l
  have h₂ : mass J v {l | l.comp (shearLin D n a) ∈ P} =
      mass (large U i k j hi hk D n) v {l | tied D n (orientedShear o a.val (fullPair D n l))} := by
    change mass (restrictAction (large U i k j hi hk D n) (midIntoLarge D n o)) v _ = _
    rw [mass_preimage]
    congr 1
    ext l
    exact tied_via_mid_after D n o a l
  rw [h₁,h₂] at hh
  linarith only [hh]

omit [Fintype D] in
theorem zero_event (n : ℕ) (l : Dual (Large D n × Large D n)) :
    pairLevel D n (fullPair D n l) = 0 ↔
      l (⟨1,one_mem_level D (n+1)⟩,0) = 1 ∨ l (0,⟨1,one_mem_level D (n+1)⟩) = 1 := by
  rw [pairLevel_eq_zero_iff]
  constructor <;> intro h
  · simpa only [← fst_pairExtension _ _ l ⟨1,one_mem_level D (n+1)⟩,
      ← snd_pairExtension _ _ l ⟨1,one_mem_level D (n+1)⟩] using h
  · simpa only [fst_pairExtension _ _ l ⟨1,one_mem_level D (n+1)⟩,
      snd_pairExtension _ _ l ⟨1,one_mem_level D (n+1)⟩] using h

theorem zero_mass_le (n : ℕ) (v : H) (δ : ℝ) (hδ : 0 ≤ δ)
    (hFirst : ‖U (RootSystem.root i j hi (1 : A)) v - v‖ ≤ δ)
    (hSecond : ‖U (RootSystem.root k j hk (1 : A)) v - v‖ ≤ δ) :
    mass (large U i k j hi hk D n) v {l | pairLevel D n (fullPair D n l) = 0} ≤ δ^2 / 2 := by
  classical
  let J := large U i k j hi hk D n
  let E₁ : Set (Dual (Large D n × Large D n)) := {l | l (⟨1,one_mem_level D (n+1)⟩,0) = 1}
  let E₂ : Set (Dual (Large D n × Large D n)) := {l | l (0,⟨1,one_mem_level D (n+1)⟩) = 1}
  let Z : Set (Dual (Large D n × Large D n)) := {l | pairLevel D n (fullPair D n l) = 0}
  have he : Z = E₁ ∪ (E₂ \ E₁) := by
    ext l
    change (l ∈ Z) ↔ (l ∈ E₁ ∨ l ∈ E₂ ∧ l ∉ E₁)
    rw [show l ∈ Z ↔ l ∈ E₁ ∨ l ∈ E₂ from zero_event D n l]
    tauto
  have hd : Disjoint E₁ (E₂ \ E₁) := Set.disjoint_left.2 fun _ h h' => h'.2 h
  have hh : mass J v Z ≤ mass J v E₁ + mass J v E₂ := by
    rw [he,mass_union_of_disjoint J v hd]
    exact add_le_add (le_refl _) (mass_mono J v Set.sdiff_subset)
  have h₁ : mass J v E₁ = ‖U (RootSystem.root i j hi (1 : A)) v - v‖ ^ 2 / 4 := by
    rw [show E₁ = {l | l (⟨1,one_mem_level D (n+1)⟩,0) = 1} from rfl,mass_translation]
    congr 3
    change U (RootSystem.root i j hi (1 : A) * RootSystem.root k j hk (0 : A)) v - v = _
    rw [RootSystem.root_zero,mul_one]
  have h₂ : mass J v E₂ = ‖U (RootSystem.root k j hk (1 : A)) v - v‖ ^ 2 / 4 := by
    rw [show E₂ = {l | l (0,⟨1,one_mem_level D (n+1)⟩) = 1} from rfl,mass_translation]
    congr 3
    change U (RootSystem.root i j hi (0 : A) * RootSystem.root k j hk (1 : A)) v - v = _
    rw [RootSystem.root_zero,one_mul]
  rw [h₁,h₂] at hh
  have hp := (sq_le_sq₀ (norm_nonneg _) hδ).2 hFirst
  have hq := (sq_le_sq₀ (norm_nonneg _) hδ).2 hSecond
  exact hh.trans (by linarith only [hp,hq])

end HaltingLCS.SpectralRoots.RelativeShearLaw
