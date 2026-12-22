import RootColumnShears
import Mathlib.Data.List.OfFn
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.Tactic

/-! Finite cylinder cutoffs for the relative shear estimate. Unlike the
old free-algebra cutoff, these subspaces preserve every linear relation
among words in the given algebra. -/

noncomputable section

namespace HaltingLCS.SpectralRoots.WordCutoff

open Papers.LowTotalDegree.BCSHalting
open HilbertSubgroupProjection Filter
open scoped Topology

variable {R : Type} [Ring R] [Algebra (ZMod 2) R]
variable (D : Submodule (ZMod 2) R)

abbrev BoundedWords (X : Type*) (n : ℕ) := {w : List X // w.length < n}

def boundedWordCode {X : Type*} {n : ℕ} (w : BoundedWords X n) :
    Σ k : Fin n, Fin k.val → X :=
  ⟨⟨w.val.length, w.property⟩, w.val.get⟩

instance {X : Type*} [Finite X] (n : ℕ) : Finite (BoundedWords X n) := by
  apply Finite.of_injective (boundedWordCode (X := X) (n := n))
  intro u v h
  have he := congrArg (fun w : Σ k : Fin n, Fin k.val → X => List.ofFn w.2) h
  change List.ofFn u.val.get = List.ofFn v.val.get at he
  exact Subtype.ext (by simpa only [List.ofFn_get] using he)

def words (n : ℕ) : Set R :=
  {a | ∃ w : List D, w.length ≤ n ∧ (w.map Subtype.val).prod = a}

def level (n : ℕ) : Submodule (ZMod 2) R :=
  Submodule.span (ZMod 2) (words D n)

theorem level_mono : Monotone (level D) := by
  intro m n hmn
  apply Submodule.span_mono
  rintro _ ⟨w,hw,rfl⟩
  exact ⟨w,hw.trans hmn,rfl⟩

theorem word_mem_level (w : List D) {n : ℕ} (hw : w.length ≤ n) :
    (w.map Subtype.val).prod ∈ level D n :=
  Submodule.subset_span ⟨w, hw, rfl⟩

theorem one_mem_level (n : ℕ) : (1 : R) ∈ level D n :=
  word_mem_level D [] (Nat.zero_le n)

theorem mul_mem_succ (a : D) {n : ℕ} {b : R} (hb : b ∈ level D n) :
    a.val * b ∈ level D (n+1) := by
  induction hb using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,hw,rfl⟩ := hx
    exact word_mem_level D (a::w) (Nat.succ_le_succ hw)
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ _ hx

theorem finite_words [Finite D] (n : ℕ) : (words D n).Finite := by
  have he : words D n = Set.range (fun w : BoundedWords D (n+1) =>
      (w.val.map Subtype.val).prod) := by
    ext a
    exact ⟨fun ⟨w,hw,e⟩ => ⟨⟨w,Nat.lt_succ_of_le hw⟩,e⟩,
      fun ⟨w,e⟩ => ⟨w.val,Nat.le_of_lt_succ w.property,e⟩⟩
  rw [he]
  exact Set.finite_range _

theorem finite_of_module (p : Submodule (ZMod 2) R) [FiniteDimensional (ZMod 2) p] :
    Finite p := by
  let b := Module.finBasis (ZMod 2) p
  exact Finite.of_equiv _ b.equivFun.toEquiv.symm

instance [Finite D] (n : ℕ) : Finite (level D n) := by
  let _ : FiniteDimensional (ZMod 2) (level D n) :=
    FiniteDimensional.span_of_finite (ZMod 2) (finite_words D n)
  exact finite_of_module (level D n)

theorem adjoin_le_levels :
    (Algebra.adjoin (ZMod 2) (D : Set R)).toSubmodule ≤ ⨆ n, level D n := by
  rw [Algebra.adjoin_eq_span]
  apply Submodule.span_le.mpr
  intro b hb
  have hWord : ∃ w : List D, (w.map Subtype.val).prod = b := by
    induction hb using Submonoid.closure_induction with
    | mem x hx =>
      exact ⟨[⟨x,hx⟩], by simp⟩
    | one => exact ⟨[],rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨u,hu⟩ := hx
      obtain ⟨v,hv⟩ := hy
      exact ⟨u++v, by rw [List.map_append,List.prod_append,hu,hv]⟩
  obtain ⟨w,rfl⟩ := hWord
  exact le_iSup (level D) w.length (word_mem_level D w le_rfl)

theorem mem_level_of_mem_adjoin {b : R} (hb : b ∈ Algebra.adjoin (ZMod 2) (D : Set R)) :
    ∃ n, b ∈ level D n := by
  have hh := adjoin_le_levels D hb
  exact (Submodule.mem_iSup_of_directed (level D) (level_mono D).directed_le).mp hh

def inclusion {m n : ℕ} (hmn : m ≤ n) : level D m →ₗ[ZMod 2] level D n :=
  Submodule.inclusion (level_mono D hmn)

def mulLeft (a : D) (n : ℕ) : level D n →ₗ[ZMod 2] level D (n+1) :=
  ((LinearMap.mulLeft (ZMod 2) a.val).comp (level D n).subtype).codRestrict _ fun b =>
    mul_mem_succ D a b.property

def pairIncl (n : ℕ) : level D n × level D n →ₗ[ZMod 2] R × R :=
  (level D n).subtype.prodMap (level D n).subtype

variable {G : Type} {H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (ρ : Multiplicative (R × R) →* G)

def translation (n : ℕ) : Subgroup G :=
  (ρ.comp (AddMonoidHom.toMultiplicative (pairIncl D n).toAddMonoidHom)).range

theorem translation_mono : Monotone (translation D ρ) := by
  intro m n hmn g hg
  obtain ⟨x,rfl⟩ := MonoidHom.mem_range.mp hg
  refine ⟨Multiplicative.ofAdd (inclusion D hmn x.toAdd.1, inclusion D hmn x.toAdd.2), rfl⟩

def fullTranslation : Subgroup G :=
  (ρ.comp (AddMonoidHom.toMultiplicative
    (((Algebra.adjoin (ZMod 2) (D : Set R)).toSubmodule.subtype.prodMap
      (Algebra.adjoin (ZMod 2) (D : Set R)).toSubmodule.subtype).toAddMonoidHom))).range

theorem level_le_adjoin (n : ℕ) :
    level D n ≤ (Algebra.adjoin (ZMod 2) (D : Set R)).toSubmodule := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w, hw, rfl⟩
  clear hw
  induction w with
  | nil => exact Subalgebra.one_mem _
  | cons a w ih => exact Subalgebra.mul_mem _ (Algebra.subset_adjoin a.property) ih

theorem translation_le_full (n : ℕ) : translation D ρ n ≤ fullTranslation D ρ := by
  rintro _ ⟨a,rfl⟩
  exact ⟨Multiplicative.ofAdd (⟨a.toAdd.1.val,level_le_adjoin D n a.toAdd.1.property⟩,
    ⟨a.toAdd.2.val,level_le_adjoin D n a.toAdd.2.property⟩), rfl⟩

theorem mem_translation_of_full {g : G} (hg : g ∈ fullTranslation D ρ) :
    ∃ n, g ∈ translation D ρ n := by
  obtain ⟨a,rfl⟩ := hg
  obtain ⟨p,hp⟩ := mem_level_of_mem_adjoin D a.toAdd.1.property
  obtain ⟨q,hq⟩ := mem_level_of_mem_adjoin D a.toAdd.2.property
  exact ⟨max p q, Multiplicative.ofAdd
    (⟨a.toAdd.1.val,level_mono D (le_max_left p q) hp⟩,
    ⟨a.toAdd.2.val,level_mono D (le_max_right p q) hq⟩), rfl⟩

variable [CompleteSpace H]

theorem residual_tendsto (U : G →* H ≃ₗᵢ[ℝ] H) (v : H) :
    Tendsto (fun n : ℕ => (fixed U (translation D ρ n))ᗮ.starProjection v) atTop
      (𝓝 ((fixed U (fullTranslation D ρ))ᗮ.starProjection v)) := by
  let M (n : ℕ) := (fixed U (translation D ρ n))ᗮ
  have hM : Monotone M := fun _ _ h => Submodule.orthogonal_le (fixed_anti U (translation_mono D ρ h))
  have hEq : (⨆ n, M n).topologicalClosure = (fixed U (fullTranslation D ρ))ᗮ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure]
    congr 1
    apply le_antisymm
    · intro x hx g hg
      obtain ⟨n,hn⟩ := mem_translation_of_full D ρ hg
      have hh := Submodule.orthogonal_le (le_iSup M n) hx
      change x ∈ (fixed U (translation D ρ n))ᗮᗮ at hh
      rw [Submodule.orthogonal_orthogonal] at hh
      exact hh g hn
    · intro x hx
      apply (Submodule.mem_orthogonal _ _).2
      intro w hw
      have h : (⨆ n, M n) ≤ (fixed U (fullTranslation D ρ))ᗮ :=
        iSup_le (fun n => Submodule.orthogonal_le (fixed_anti U (translation_le_full D ρ n)))
      have hh := (Submodule.mem_orthogonal _ _).1 (h hw) x hx
      rwa [real_inner_comm]
  simpa only [hEq] using Submodule.starProjection_tendsto_closure_iSup M hM v

theorem fixed_tendsto (U : G →* H ≃ₗᵢ[ℝ] H) (v : H) :
    Tendsto (fun n : ℕ => (fixed U (translation D ρ n)).starProjection v) atTop
      (𝓝 ((fixed U (fullTranslation D ρ)).starProjection v)) := by
  have h := tendsto_const_nhds.sub (residual_tendsto D ρ U v)
    (f := fun _ : ℕ => v)
  simpa only [Submodule.starProjection_orthogonal_val, sub_sub_cancel] using h

end HaltingLCS.SpectralRoots.WordCutoff
