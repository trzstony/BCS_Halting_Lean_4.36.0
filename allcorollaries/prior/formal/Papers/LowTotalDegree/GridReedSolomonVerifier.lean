module

public import Papers.LowTotalDegree.GridRSUniform
public import Papers.LowTotalDegree.GridVerifierTransfer
public import Papers.LowTotalDegree.GridJNVWYVerifierLaw
import Mathlib.Tactic

/-! The exact Reed–Solomon specialization of the JNVWY tensor-code test. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset Comparison MixedRounding
open _root_.Papers.LowTotalDegree.Filter
open scoped BigOperators

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

open scoped Classical in
noncomputable def rsAxisCode (J : Finset K) (r : ℕ) : Finset (J → K) :=
  univ.filter (fun p => p ∈ Cslib.Code.reedSolomon Subtype.val (r + 1))

theorem rsAxisCode_eq (J : Finset K) (r : ℕ) (p : J → K) :
    p ∈ rsAxisCode J r ↔ p ∈ Cslib.Code.reedSolomon Subtype.val (r + 1) := by
  classical
  simp [rsAxisCode]

theorem rsAxisCode_nonempty (J : Finset K) (r : ℕ) : (rsAxisCode J r).Nonempty :=
  ⟨0, (rsAxisCode_eq J r 0).mpr (Submodule.zero_mem _)⟩

abbrev RSTensorWords (J : Finset K) (r m : ℕ) :=
  ↥(tensorGridSubmodule (Cslib.Code.reedSolomon (Subtype.val : J → K) (r + 1)) (Fin m))

open scoped Classical in
noncomputable instance (J : Finset K) (r m : ℕ) : Fintype (RSTensorWords J r m) :=
  Fintype.ofFinite _

theorem rs_code_min_distance (J : Finset K) (base : J) (r : ℕ) (f g : rsAxisCode J r)
    (hfg : f ≠ g) :
    1 - (r : ℝ) / J.card ≤ distance f.val g.val := by
  classical
  let C := Cslib.Code.reedSolomon (Subtype.val : J → K) (r + 1)
  have ha := grid_rs_agreement_card (Subtype.val : J → K) Subtype.val_injective r
    (⟨f.val, (rsAxisCode_eq J r f.val).mp f.property⟩ : C)
    (⟨g.val, (rsAxisCode_eq J r g.val).mp g.property⟩ : C)
    (fun h => hfg (Subtype.ext (congrArg (fun w : C => w.val) h)))
  have hn : 0 < (J.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨base.val, base.property⟩
  have hsum := card_filter_add_card_filter_not (s := (univ : Finset J))
    (p := fun x => f.val x = g.val x)
  rw [card_univ, Fintype.card_coe] at hsum
  rw [distance_count, Fintype.card_coe, le_div_iff₀ hn]
  have ha' : ((univ.filter fun x : J => f.val x = g.val x).card : ℝ) ≤ r := by exact_mod_cast ha
  have hs : ((univ.filter fun x : J => f.val x = g.val x).card : ℝ) +
      ((univ.filter fun x : J => f.val x ≠ g.val x).card : ℝ) = J.card := by exact_mod_cast hsum
  calc
    _ = (J.card : ℝ) - r := by field_simp
    _ ≤ _ := by linarith

variable {N H I : Type} [Fintype N] [DecidableEq N] [Fintype H] [DecidableEq H] [Fintype I]

open scoped Classical in
/-- All five role-sensitive comparisons have a single exact original-space
projective pair; the third comparison, between the two decoders, is shared
by both role assignments. The numerical bound is uniform in field size. -/
theorem reed_solomon_tensor_test (J : Finset K) (base : J) (r m : ℕ)
    (hm : 0 < m) (hr : 64 * m * r ≤ J.card)
    (Aax : Fin m → Point m J → rsAxisCode J r → Matrix N N ℂ) (hAax : ∀ i q, IsPOVM (Aax i q))
    (Bax : Fin m → Point m J → rsAxisCode J r → Matrix H H ℂ) (hBax : ∀ i q, IsPOVM (Bax i q))
    (Apt : Point m J → K → Matrix N N ℂ) (hApt : ∀ x, IsPOVM (Apt x))
    (Bpt : Point m J → K → Matrix H H ℂ) (hBpt : ∀ x, IsPOVM (Bpt x))
    (Apair : OrderedPoints m J → (K × K) → Matrix N N ℂ) (hApair : ∀ t, IsPOVM (Apair t))
    (Bpair : OrderedPoints m J → (K × K) → Matrix H H ℂ) (hBpair : ∀ t, IsPOVM (Bpair t))
    (Z : I → Matrix N H ℂ) (hZ : (rightDensity Z).trace = 1) :
    let ev : RSTensorWords J r m → Point m J → K := Subtype.val
    let δ := jnvwyFullRejection base (fun _ _ p => p.val) Z Aax Bax Apt Bpt Apair Bpair
    let E := (2 : ℝ) ^ 155 * (m : ℝ) ^ 9 * δ
    ∃ (P : RSTensorWords J r m → Matrix N N ℂ) (Q : RSTensorWords J r m → Matrix H H ℂ),
      IsProjMeas P ∧ IsProjMeas Q ∧
      (𝔼 x, lossSum Z (grp ev P x) (Bpt x)) ≤ E ∧ lossSum Z P Q ≤ E ∧
      wholeAxisLoss base Aax (fun _ _ g => g.val) ev Z Q ≤ E ∧
      (𝔼 x, lossSum Z (Apt x) (grp ev Q x)) ≤ E ∧
      wholeAxisLoss base Bax (fun _ _ g => g.val) ev (fun j => (Z j)ᴴ) P ≤ E := by
  classical
  let hJ : J.Nonempty := ⟨base.val, base.property⟩
  let : Nonempty J := ⟨base⟩
  let : Nonempty (RSTensorWords J r m) := ⟨⟨0, Submodule.zero_mem _⟩⟩
  let C := rsAxisCode J r
  let hc : C.Nonempty := rsAxisCode_nonempty J r
  let α := (r : ℝ) / J.card
  have hn : 0 < (J.card : ℝ) := by exact_mod_cast hJ.card_pos
  have hα : 0 ≤ α := by positivity
  have hSmall : 64 * (m : ℝ) * α ≤ 1 := by
    dsimp only [α]
    rw [← mul_div_assoc, div_le_one₀ hn]
    exact_mod_cast hr
  have hSep (f : J → K) (hf : f ∈ C) (g : J → K) (hg : g ∈ C) (hne : f ≠ g) :
      1 - α ≤ distance f g :=
    rs_code_min_distance J base r ⟨f,hf⟩ ⟨g,hg⟩ (fun h => hne (congrArg Subtype.val h))
  have hRob := grid_rs_robust_uniform J hJ r m hm hr C hc (rsAxisCode_eq J r)
  let ev : RSTensorWords J r m → Point m J → K := Subtype.val
  have hv (v : RSTensorWords J r m) :
      IsTensorWord (↑C : Set (J → K)) (ev v) := fun i x =>
    (rsAxisCode_eq J r _).mpr (v.property i x)
  have hUniform (f : Point m J → K) :
      ∃ v, distance (ev v) f ≤ (32 * (m : ℝ) ^ 8) * axisCodeDistance C hc f := by
    obtain ⟨v, hv, hd⟩ := hRob f
    refine ⟨⟨v,hv⟩, ?_⟩
    have he : distance v f = distance f v := by
      refine expect_congr rfl fun x _ => ?_
      by_cases hh : v x = f x
      · simp [hh]
      · rw [mismatch_of_ne hh, mismatch_of_ne (Ne.symm hh)]
    rw [he]
    exact hd
  obtain ⟨rest, hrest, hSplit⟩ := jnvwyFullRejection_split base (fun _ _ (p : C) => p.val)
    Z Aax Bax Apt Bpt Apair Bpair hm hAax hBax hApt hBpt hApair hBpair
  exact grid_verifier_transfer_roles hm base C hc hα hSmall hSep Aax hAax Apair hApair
    Bpt hBpt Apt hApt Bax hBax Z hZ ev Subtype.val_injective hv (by positivity) le_rfl
    hUniform hrest hSplit

end Papers.LowTotalDegree.Grid
