module

public import Papers.LowTotalDegree.BCSHalting.BaseRestrictionGap
public import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Tactic

/-! Finite normal-closure deductions for relations of any group presentation.
The certificates keep a relator index, a sign and a conjugating word for
every factor, so their lengths can be used for the manuscript's tolerance. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.BaseNormalClosureCertificate

open BaseRestrictionGap SlofstraSixRows

variable {G H K : Type} [Group G] [Group H]

structure Letter (G K : Type) where
  conjugator : G
  index : K
  inverse : Bool

def Letter.eval (R : K → G) (L : Letter G K) : G :=
  L.conjugator * (if L.inverse then (R L.index)⁻¹ else R L.index) * L.conjugator⁻¹

def Letter.flip (L : Letter G K) : Letter G K :=
  ⟨L.conjugator, L.index, !L.inverse⟩

theorem Letter.eval_flip (R : K → G) (L : Letter G K) :
    (L.flip).eval R = (L.eval R)⁻¹ := by
  obtain ⟨g, i, b⟩ := L
  cases b <;> simp [Letter.flip, Letter.eval, mul_inv_rev, mul_assoc]

def eval (R : K → G) (L : List (Letter G K)) : G := (L.map (Letter.eval R)).prod

/-- Every word in the normal closure is the product of a finite list of
explicit signed conjugates of the original relators. -/
theorem exists_certificate (R : K → G) {w : G} (hw : w ∈ Subgroup.normalClosure (Set.range R)) :
    ∃ L : List (Letter G K), eval R L = w := by
  refine Subgroup.closure_induction (p := fun g _ => ∃ L, eval R L = g)
    (fun w hw => ?_) ?_ (fun g h _ _ hg hh => ?_) (fun g _ hg => ?_) hw
  · obtain ⟨_, ⟨k, rfl⟩, he⟩ := Group.mem_conjugatesOfSet_iff.mp hw
    obtain ⟨u, hu⟩ := isConj_iff.mp he
    exact ⟨[⟨u, k, false⟩], by simpa [eval, Letter.eval] using hu⟩
  · exact ⟨[], rfl⟩
  · obtain ⟨L, hL⟩ := hg
    obtain ⟨M, hM⟩ := hh
    exact ⟨L ++ M, by simpa only [eval, List.map_append, List.prod_append] using
      (congrArg₂ (· * ·) hL hM)⟩
  · obtain ⟨L, hL⟩ := hg
    refine ⟨L.reverse.map Letter.flip, ?_⟩
    rw [← hL]
    simp only [eval, List.map_map, Function.comp_def, Letter.eval_flip, List.map_reverse]
    rw [List.prod_inv_reverse, List.map_map]
    rfl

/-- The certificate is available whenever the relevant identity holds in the
solution group, without adding a new group-theoretic assumption. -/
theorem exists_of_presented_eq_one {V : Type} (R : K → FreeGroup V) (w : FreeGroup V)
    (hw : PresentedGroup.mk (Set.range R) w = 1) :
    ∃ L : List (Letter (FreeGroup V) K), eval R L = w :=
  exists_certificate R ((QuotientGroup.eq_one_iff w).mp hw)

def Letter.map (φ : G →* H) (L : Letter G K) : Letter H K :=
  ⟨φ L.conjugator, L.index, L.inverse⟩

theorem Letter.eval_map (φ : G →* H) (R : K → G) (L : Letter G K) :
    (L.map φ).eval (fun k => φ (R k)) = φ (L.eval R) := by
  cases h : L.inverse <;> simp [Letter.map, Letter.eval, h]

theorem eval_map (φ : G →* H) (R : K → G) (L : List (Letter G K)) :
    eval (fun k => φ (R k)) (L.map (Letter.map φ)) = φ (eval R L) := by
  unfold eval
  rw [map_list_prod]
  rw [List.map_map, List.map_map]
  congr 1
  exact List.map_congr_left (fun l _ => Letter.eval_map φ R l)

variable {n : Type} [Fintype n] [DecidableEq n]

noncomputable def Letter.factor (R : K → U n) (L : Letter (U n) K) : Factor n :=
  ⟨L.conjugator, R L.index, L.inverse⟩

/-- A symbolic deduction in the defining free group bounds the numerical
defect after substituting arbitrary unitary matrices for the generators. -/
theorem hs_of_certificate (φ : G →* U n) (R : K → G) (L : List (Letter G K)) {w : G}
    (hw : eval R L = w) (δ : ℝ) (hδ : ∀ k, hsDistance (φ (R k)) 1 ≤ δ) :
    hsDistance (φ w) 1 ≤ L.length * δ := by
  let F := (L.map (Letter.map φ)).map (Letter.factor (fun k => φ (R k)))
  have hF : (F.map Factor.eval).prod = φ w := by
    rw [← hw, ← eval_map]
    simp only [F, eval, List.map_map]
    rfl
  have hBound := certificate_bound F δ (fun f hf => by
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hf
    exact hδ u.index)
  rw [hF] at hBound
  simpa only [F, List.length_map] using hBound

end Papers.LowTotalDegree.BCSHalting.BaseNormalClosureCertificate
