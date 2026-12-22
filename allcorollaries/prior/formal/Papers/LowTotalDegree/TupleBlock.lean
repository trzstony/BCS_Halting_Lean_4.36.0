module

public import Papers.LowTotalDegree.TupleClassical
public import Papers.LowTotalDegree.BCSHalting.SharpBlock
public import Papers.LowTotalDegree.MixedBlockSoundness
public import Papers.LowTotalDegree.MixedSeeded
import Mathlib.Tactic

/-! The actual simultaneous line-versus-point lemma of `main.tex`. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset EndToEnd Matrix Cslib.Quantum BCSHalting
open scoped ComplexOrder

variable {F I : Type} [Field F] [Fintype F] [DecidableEq F]
  [Fintype I] [DecidableEq I] {m d : ℕ}

local notation "Pt" => (Fin m → F)
local notation "Sym" => (I → F)

/-- The intended legal answer on an affine coordinate is exactly a tuple of univariates of
degree at most `d`. -/
theorem legal_tuple_iff_univariate {a v : Pt} (hv : v ≠ 0) (g : Pt → Sym) :
    Legal (tupleCode F I m d) (line a v) g ↔
      ∀ i, ∃ f : Polynomial F, f.natDegree ≤ d ∧ ∀ t : F, g (a + t • v) i = f.eval t := by
  refine ⟨?_, ?_⟩
  · rintro ⟨p, hp, h⟩ i
    exact (legal_iff_univariate hv (fun x => g x i)).mp
      ⟨_, (mem_tupleCode p).mp hp i, fun x hx => congrFun (h x hx) i⟩
  · intro h
    have hs (i : I) := (legal_iff_univariate hv (fun x => g x i)).mpr (h i)
    choose p hp he using hs
    exact ⟨fun x i => p i x, (mem_tupleCode _).mpr hp, fun x hx => funext fun i => he i x hx⟩

private theorem line_tuple_agree {a v : Pt} (hv : v ≠ 0) {g g' : Pt → Sym}
    (hg : Legal (tupleCode F I m d) (line a v) g)
    (hg' : Legal (tupleCode F I m d) (line a v) g')
    (he : ∃ x ∈ line a v, g x ≠ g' x) :
    ((line a v).filter fun x => g x = g' x).card ≤ d := by
  obtain ⟨x, hx, hd⟩ := he
  obtain ⟨i, hi⟩ : ∃ i, g x i ≠ g' x i := by
    by_contra! h
    exact hd (funext h)
  obtain ⟨P, hP, eP⟩ := hg
  obtain ⟨Q, hQ, eQ⟩ := hg'
  have hg₁ : Legal (EndToEnd.code F m d) (line a v) (fun x => g x i) :=
    ⟨_, (mem_tupleCode P).mp hP i, fun y hy => congrFun (eP y hy) i⟩
  have hg₂ : Legal (EndToEnd.code F m d) (line a v) (fun x => g' x i) :=
    ⟨_, (mem_tupleCode Q).mp hQ i, fun y hy => congrFun (eQ y hy) i⟩
  have hcard : ((line a v).filter fun x => g x = g' x).card ≤
      ((line a v).filter fun x => g x i = g' x i).card := by
    apply card_le_card
    intro y hy
    rw [mem_filter] at hy ⊢
    exact ⟨hy.1, congrFun hy.2 i⟩
  exact hcard.trans (line_agree_le hv hg₁ hg₂ ⟨x, hx, hi⟩)

theorem line_tuple_hyp (hm : 1 ≤ m) (hq : 2 * d + 1 ≤ Fintype.card F)
    {R : ℝ} (hR : 1 ≤ R) (hcl : EndToEnd.Classical (EndToEnd.code F m d) lineLaw R) :
    BlockHyp (tupleCode F I m d) lineLaw (chiLine F d) (6 * R) := by
  obtain ⟨p, hp⟩ := code_nonempty (F := F) (m := m) d
  have hq' : (2 : ℝ) ≤ Fintype.card F := by exact_mod_cast two_le_card_F (F := F)
  have hq₁ : 0 < (Fintype.card F : ℝ) - 1 := by linarith
  refine ⟨lineLaw_isPairLaw hm, ⟨fun x _ => p x, (mem_tupleCode _).mpr fun _ => hp⟩,
    div_nonneg (Nat.cast_nonneg _) hq₁.le, chi_le_half hq, ?_, by linarith, ?_⟩
  swap
  · exact classical_tuple (I := I) hq (by linarith) hcl
  intro s hs g h hg hh hne
  have hS : s ∈ (lines : Finset (Finset Pt)) := by
    by_contra h'
    exact hs (by simp [lineLaw, h'])
  obtain ⟨a, v, hv, rfl⟩ := mem_lines.mp hS
  rw [card_line hv, chiLine, div_mul_cancel₀ _ hq₁.ne']
  exact_mod_cast line_tuple_agree hv hg hh hne

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ

/-- The uniform line test for tuples, with all three comparisons on the unchanged state.
The constant `K_{6R}` is exactly the one of the revised block proof. -/
theorem simultaneous_total_degree (hm : 1 ≤ m) (hq : 2 * d + 1 ≤ Fintype.card F)
    {R : ℝ} (hR : 1 ≤ R) (hcl : EndToEnd.Classical (EndToEnd.code F m d) lineLaw R)
    {ρ : Density} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (Alice : Finset Pt → POVM (Pt → Sym) ι) (Bob : Pt → POVM Sym κ)
    (hLegal : ∀ s, lineLaw s ≠ 0 → ∀ g, ¬Legal (tupleCode F I m d) s g →
      (Alice s).effect g = 0) :
    MixedBlock.ThreeBounds ρ (tupleCode F I m d) lineLaw Alice Bob (sharpBlockConstant (6 * R))
      (MixedBlock.loss ρ lineLaw Alice Bob) :=
  sharp_block hρ hρ1 (MixedBlock.hyp_of_blockHyp (line_tuple_hyp hm hq hR hcl)) Alice Bob hLegal

variable {Seed : Type} [Fintype Seed]

/-- Retaining a finite seed, including the seed of the five-prediction verifier. -/
theorem simultaneous_total_degree_seeded (hm : 1 ≤ m) (hq : 2 * d + 1 ≤ Fintype.card F)
    {R : ℝ} (hR : 1 ≤ R) (hcl : EndToEnd.Classical (EndToEnd.code F m d) lineLaw R)
    (w : Seed → ℝ) (hw : ∀ u, 0 ≤ w u) (ρ : Seed → Density)
    (hρ : ∀ u, (ρ u).PosSemidef) (hρ1 : ∀ u, (ρ u).trace = 1)
    (Alice : Seed → Finset Pt → POVM (Pt → Sym) ι) (Bob : Seed → Pt → POVM Sym κ)
    (hLegal : ∀ u s, lineLaw s ≠ 0 → ∀ g, ¬Legal (tupleCode F I m d) s g →
      (Alice u s).effect g = 0) :
    MixedBlock.SeededBounds (tupleCode F I m d) lineLaw w ρ Alice Bob
      (sharpBlockConstant (6 * R)) :=
  MixedBlock.seeded_of_pointwise hw fun u =>
    simultaneous_total_degree hm hq hR hcl (hρ u) (hρ1 u) (Alice u) (Bob u) (hLegal u)

end Papers.LowTotalDegree.Tuple
