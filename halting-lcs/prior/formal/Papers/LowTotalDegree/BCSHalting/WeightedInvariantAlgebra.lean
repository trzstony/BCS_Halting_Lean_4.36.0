module

public import Papers.LowTotalDegree.BCSHalting.WeightedInvariantEnergy
public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic

/-! The actual arbitrary-weight bounded-sequence algebra, its L²
null ideal, and the algebra of asymptotically invariant classes. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.WeightedInvariant

open Filter Set
open scoped BigOperators Topology

variable (X : ℕ → Type) [∀ i, Fintype (X i)]

abbrev Sequences := ∀ i, X i → ℂ

def UniformlyBounded (f : Sequences X) : Prop := ∃ K : ℝ, ∀ i x, ‖f i x‖ ≤ K

/-- The operator-norm bounded sequences in the varying finite
commutative algebras. -/
def boundedAlgebra : StarSubalgebra ℂ (Sequences X) where
  carrier := {f | UniformlyBounded X f}
  zero_mem' := ⟨0, fun _ _ => by simp⟩
  one_mem' := ⟨1, fun _ _ => by simp⟩
  add_mem' {f g} hf hg := by
    obtain ⟨A, hA⟩ := hf
    obtain ⟨B, hB⟩ := hg
    exact ⟨A + B, fun i x => (norm_add_le _ _).trans (add_le_add (hA i x) (hB i x))⟩
  mul_mem' {f g} hf hg := by
    obtain ⟨A, hA⟩ := hf
    obtain ⟨B, hB⟩ := hg
    refine ⟨max A 0 * max B 0, fun i x => ?_⟩
    change ‖f i x * g i x‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul ((hA i x).trans (le_max_left ..)) ((hB i x).trans (le_max_left ..))
      (norm_nonneg _) (le_max_right ..)
  algebraMap_mem' a := ⟨‖a‖, fun _ _ => le_rfl⟩
  star_mem' {f} hf := by
    obtain ⟨A, hA⟩ := hf
    exact ⟨A, fun i x => by
      change ‖star (f i x)‖ ≤ A
      rw [norm_star]
      exact hA i x⟩

abbrev BoundedSeq := ↥(boundedAlgebra X)

variable {X}

structure Reversible (μ : ∀ i, X i → ℝ) (w : ∀ i, X i → X i → ℝ) : Prop where
  mass_nonneg : ∀ i x, 0 ≤ μ i x
  edge_nonneg : ∀ i x y, 0 ≤ w i x y
  symmetric : ∀ i x y, w i x y = w i y x
  row_sum : ∀ i x, ∑ y, w i x y = μ i x

def L2Null (μ : ∀ i, X i → ℝ) (l : Filter ℕ) (f : BoundedSeq X) : Prop :=
  Tendsto (fun i => massSq (μ i) (f.val i)) l (𝓝 0)

def EnergyNull (w : ∀ i, X i → X i → ℝ) (l : Filter ℕ) (f : BoundedSeq X) : Prop :=
  Tendsto (fun i => dirichletSq (w i) (f.val i)) l (𝓝 0)

theorem null_add {μ : ∀ i, X i → ℝ} (hμ : ∀ i x, 0 ≤ μ i x) {l : Filter ℕ}
    {f g : BoundedSeq X} (hf : L2Null μ l f) (hg : L2Null μ l g) :
    L2Null μ l (f + g) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun i => 2 * (massSq (μ i) (f.val i) + massSq (μ i) (g.val i))) l (𝓝 0) by
      simpa only [add_zero, mul_zero] using (hf.add hg).const_mul 2)
  · exact fun i => massSq_nonneg (μ i) _ (hμ i)
  · exact fun i => massSq_add_le (μ i) _ _ (hμ i)

theorem null_mul {μ : ∀ i, X i → ℝ} (hμ : ∀ i x, 0 ≤ μ i x) {l : Filter ℕ}
    (f : BoundedSeq X) {g : BoundedSeq X} (hg : L2Null μ l g) :
    L2Null μ l (f * g) := by
  obtain ⟨A, hA⟩ := f.property
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun i => A ^ 2 * massSq (μ i) (g.val i)) l (𝓝 0) by
      simpa only [mul_zero] using hg.const_mul (A ^ 2))
  · exact fun i => massSq_nonneg (μ i) _ (hμ i)
  · exact fun i => massSq_mul_le_left (μ i) _ _ (hμ i) A (hA i)

theorem null_star {μ : ∀ i, X i → ℝ} {l : Filter ℕ}
    {f : BoundedSeq X} (hf : L2Null μ l f) : L2Null μ l (star f) :=
  hf.congr' (Eventually.of_forall fun i => (massSq_star (μ i) (f.val i)).symm)

/-- The two-sided null ideal of the weighted tracial equivalence. -/
def l2Ideal (μ : ∀ i, X i → ℝ) (hμ : ∀ i x, 0 ≤ μ i x) (l : Filter ℕ) :
    Ideal (BoundedSeq X) where
  carrier := {f | L2Null μ l f}
  zero_mem' := by
    change Tendsto (fun i => massSq (μ i) 0) l (𝓝 0)
    simp only [massSq_zero]
    exact tendsto_const_nhds
  add_mem' := fun hf hg => null_add hμ hf hg
  smul_mem' := fun a _ h => null_mul hμ a h

abbrev Quot (μ : ∀ i, X i → ℝ) (hμ : ∀ i x, 0 ≤ μ i x) (l : Filter ℕ) :=
  (BoundedSeq X) ⧸ l2Ideal μ hμ l

def mkClass (μ : ∀ i, X i → ℝ) (hμ : ∀ i x, 0 ≤ μ i x) (l : Filter ℕ) :
    BoundedSeq X →+* Quot μ hμ l :=
  Ideal.Quotient.mk _

theorem mkClass_eq_iff (μ : ∀ i, X i → ℝ) (hμ : ∀ i x, 0 ≤ μ i x) (l : Filter ℕ)
    (f g : BoundedSeq X) :
    mkClass μ hμ l f = mkClass μ hμ l g ↔ L2Null μ l (f - g) :=
  Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _

theorem energy_add {w : ∀ i, X i → X i → ℝ} (hw : ∀ i x y, 0 ≤ w i x y) {l : Filter ℕ}
    {f g : BoundedSeq X} (hf : EnergyNull w l f) (hg : EnergyNull w l g) :
    EnergyNull w l (f + g) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun i => 2 * (dirichletSq (w i) (f.val i) +
      dirichletSq (w i) (g.val i))) l (𝓝 0) by
      simpa only [add_zero, mul_zero] using (hf.add hg).const_mul 2)
  · exact fun i => dirichletSq_nonneg (w i) _ (hw i)
  · exact fun i => dirichletSq_add_le (w i) _ _ (hw i)

theorem energy_mul {w : ∀ i, X i → X i → ℝ} (hw : ∀ i x y, 0 ≤ w i x y) {l : Filter ℕ}
    {f g : BoundedSeq X} (hf : EnergyNull w l f) (hg : EnergyNull w l g) :
    EnergyNull w l (f * g) := by
  obtain ⟨A, hA⟩ := f.property
  obtain ⟨B, hB⟩ := g.property
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun i => 2 * (A ^ 2 * dirichletSq (w i) (g.val i) +
      B ^ 2 * dirichletSq (w i) (f.val i))) l (𝓝 0) by
      simpa only [mul_zero, add_zero] using
        ((hg.const_mul (A ^ 2)).add (hf.const_mul (B ^ 2))).const_mul 2)
  · exact fun i => dirichletSq_nonneg (w i) _ (hw i)
  · exact fun i => dirichletSq_mul_le (w i) _ _ (hw i) A B (hA i) (hB i)

theorem energy_star {w : ∀ i, X i → X i → ℝ} {l : Filter ℕ}
    {f : BoundedSeq X} (hf : EnergyNull w l f) : EnergyNull w l (star f) :=
  hf.congr' (Eventually.of_forall fun i => (dirichletSq_star (w i) (f.val i)).symm)

/-- Energy-zero sequences form a unital star algebra before quotienting. -/
def invariantSeqs (w : ∀ i, X i → X i → ℝ) (hw : ∀ i x y, 0 ≤ w i x y) (l : Filter ℕ) :
    StarSubalgebra ℂ (BoundedSeq X) where
  carrier := {f | EnergyNull w l f}
  zero_mem' := by
    change Tendsto (fun i => dirichletSq (w i) (fun _ => 0)) l (𝓝 0)
    simp only [dirichletSq_const]
    exact tendsto_const_nhds
  one_mem' := by
    change Tendsto (fun i => dirichletSq (w i) (fun _ => 1)) l (𝓝 0)
    simp only [dirichletSq_const]
    exact tendsto_const_nhds
  add_mem' := fun hf hg => energy_add hw hf hg
  mul_mem' := fun hf hg => energy_mul hw hf hg
  algebraMap_mem' c := by
    change Tendsto (fun i => dirichletSq (w i) (fun _ => c)) l (𝓝 0)
    simp only [dirichletSq_const]
    exact tendsto_const_nhds
  star_mem' := fun hf => energy_star hf

theorem l2Null_energyNull {μ : ∀ i, X i → ℝ} {w : ∀ i, X i → X i → ℝ}
    (hW : Reversible μ w) {l : Filter ℕ} {f : BoundedSeq X} (hf : L2Null μ l f) :
    EnergyNull w l f := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun i => 2 * massSq (μ i) (f.val i)) l (𝓝 0) by
      simpa only [mul_zero] using hf.const_mul 2)
  · exact fun i => dirichletSq_nonneg (w i) _ (hW.edge_nonneg i)
  · exact fun i => dirichletSq_le_massSq (w i) (μ i) _ (hW.edge_nonneg i)
      (hW.symmetric i) (hW.row_sum i)

/-- Energy-zero is independent of representative in the actual
weighted tracial quotient. -/
theorem energyNull_congr {μ : ∀ i, X i → ℝ} {w : ∀ i, X i → X i → ℝ} (hW : Reversible μ w)
    {l : Filter ℕ} {f g : BoundedSeq X} (h : L2Null μ l (f - g)) :
    EnergyNull w l f ↔ EnergyNull w l g := by
  have he : EnergyNull w l (f - g) := l2Null_energyNull hW h
  constructor
  · intro hf
    have hs : EnergyNull w l (-(f - g)) := by
      apply he.congr'
      apply Eventually.of_forall
      intro i
      change dirichletSq (w i) ((f - g).val i) = dirichletSq (w i) (-(f - g).val i)
      rw [← neg_one_smul ℂ ((f - g).val i), dirichletSq_smul, norm_neg, norm_one, one_pow, one_mul]
    have hsum : f + -(f - g) = g := by abel
    have hAdd := energy_add hW.edge_nonneg hf hs
    rwa [hsum] at hAdd
  · intro hg
    simpa only [sub_add_cancel] using energy_add hW.edge_nonneg he hg

section QuotientStar

variable (μ : ∀ i, X i → ℝ) (hμ : ∀ i x, 0 ≤ μ i x) (l : Filter ℕ)

def quotientStar : Quot μ hμ l → Quot μ hμ l :=
  Quotient.lift (fun f : BoundedSeq X => mkClass μ hμ l (star f)) (by
    intro f g h
    apply (mkClass_eq_iff μ hμ l _ _).2
    rw [show star f - star g = star (f - g) from (star_sub f g).symm]
    exact null_star ((Submodule.quotientRel_def _).1 h))

instance quotientStarRing : StarRing (Quot μ hμ l) where
  star := quotientStar μ hμ l
  star_involutive := by
    intro a
    refine Quotient.inductionOn' a ?_
    intro f
    change mkClass μ hμ l (star (star f)) = mkClass μ hμ l f
    rw [star_star]
  star_mul := by
    intro a b
    induction a using Quotient.inductionOn' with
    | _ f =>
      induction b using Quotient.inductionOn' with
      | _ g =>
        change mkClass μ hμ l (star (f * g)) = mkClass μ hμ l (star g) * mkClass μ hμ l (star f)
        rw [star_mul, map_mul]
  star_add := by
    intro a b
    induction a using Quotient.inductionOn' with
    | _ f =>
      induction b using Quotient.inductionOn' with
      | _ g =>
        change mkClass μ hμ l (star (f + g)) = mkClass μ hμ l (star f) + mkClass μ hμ l (star g)
        rw [star_add, map_add]

instance quotientStarModule : StarModule ℂ (Quot μ hμ l) where
  star_smul a x := by
    refine Quotient.inductionOn' x ?_
    intro f
    change mkClass μ hμ l (star (a • f)) = mkClass μ hμ l (star a • star f)
    rw [star_smul]

def starMk : BoundedSeq X →⋆ₐ[ℂ] Quot μ hμ l where
  __ := Ideal.Quotient.mkₐ ℂ (l2Ideal μ hμ l)
  map_star' _ := rfl

end QuotientStar

/-- The general invariant star algebra on the actual weighted quotient,
with no completion or ambient representation assumed. -/
def invariantAlgebra (μ : ∀ i, X i → ℝ) (w : ∀ i, X i → X i → ℝ)
    (hW : Reversible μ w) (l : Filter ℕ) :
    StarSubalgebra ℂ (Quot μ hW.mass_nonneg l) :=
  (invariantSeqs w hW.edge_nonneg l).map (starMk μ hW.mass_nonneg l)

theorem mem_invariantAlgebra_iff (μ : ∀ i, X i → ℝ) (w : ∀ i, X i → X i → ℝ)
    (hW : Reversible μ w) (l : Filter ℕ) (f : BoundedSeq X) :
    mkClass μ hW.mass_nonneg l f ∈ invariantAlgebra μ w hW l ↔ EnergyNull w l f := by
  rw [invariantAlgebra, StarSubalgebra.mem_map]
  constructor
  · rintro ⟨g, hg, hgf⟩
    have he : L2Null μ l (g - f) := (mkClass_eq_iff μ hW.mass_nonneg l g f).mp hgf
    exact (energyNull_congr hW he).mp hg
  · intro h
    exact ⟨f, h, rfl⟩

end Papers.LowTotalDegree.BCSHalting.WeightedInvariant
