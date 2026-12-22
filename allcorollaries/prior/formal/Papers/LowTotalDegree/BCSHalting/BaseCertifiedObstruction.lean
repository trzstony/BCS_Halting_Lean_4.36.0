module

public import Papers.LowTotalDegree.BCSHalting.BaseNormalClosureCertificate
import Mathlib.Tactic

/-! Assemble the restriction argument with quantified old relators. A
compiler need only supply the exact identities in its solution quotient;
the certificates and the dimension-free numerical obstruction then follow. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.BaseNormalClosureCertificate

open Finset BaseRestrictionGap SlofstraSixRows

variable {G K C : Type} [Group G]

def markerComm (w a : G) : G := w * a * w⁻¹ * a⁻¹

def markerFlip (t j : G) : G := t * j * t⁻¹

/-- Relevant exact deductions in the compiled solution group, expressed as
word products lying in the defining normal closure. -/
structure Deductions (R : C → G) (Rold : K → G) (w a j t J : G) where
  old : ∀ k, Rold k ∈ Subgroup.normalClosure (Set.range R)
  marker : j * (markerComm w a)⁻¹ ∈ Subgroup.normalClosure (Set.range R)
  flip : markerFlip t j * (J * j)⁻¹ ∈ Subgroup.normalClosure (Set.range R)

variable {R : C → G} {Rold : K → G} {w a j t J : G}

structure Certificates (R : C → G) (Rold : K → G) (w a j t J : G) where
  old : K → List (Letter G C)
  marker : List (Letter G C)
  flip : List (Letter G C)
  old_ok : ∀ k, eval R (old k) = Rold k
  marker_ok : eval R marker = j * (markerComm w a)⁻¹
  flip_ok : eval R flip = markerFlip t j * (J * j)⁻¹

def Deductions.certificates (H : Deductions R Rold w a j t J) :
    Certificates R Rold w a j t J :=
  ⟨fun k => (exists_certificate R (H.old k)).choose,
    (exists_certificate R H.marker).choose, (exists_certificate R H.flip).choose,
    fun k => (exists_certificate R (H.old k)).choose_spec,
    (exists_certificate R H.marker).choose_spec, (exists_certificate R H.flip).choose_spec⟩

variable [Fintype K] (S : Certificates R Rold w a j t J)

/-- Maximal number of factors used in any of the finitely many deductions,
increased to at least one before it is used as the tolerance divisor. -/
def Certificates.depth : ℕ :=
  max 1 (max (Finset.univ.sup fun k => (S.old k).length) (max S.marker.length S.flip.length))

theorem Certificates.depth_pos : 0 < S.depth :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

theorem Certificates.old_le_depth (k : K) : (S.old k).length ≤ S.depth :=
  (Finset.le_sup (s := Finset.univ) (f := fun k => (S.old k).length) (Finset.mem_univ k))
    |>.trans <| (le_max_left _ _).trans (le_max_right _ _)

theorem Certificates.marker_le_depth : S.marker.length ≤ S.depth :=
  (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem Certificates.flip_le_depth : S.flip.length ≤ S.depth :=
  (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

variable {n : Type} [Fintype n] [DecidableEq n]

theorem hs_mul_inv_one (u v : U n) : hsDistance (u * v⁻¹) 1 = hsDistance u v := by
  have h := hsDistance_right v⁻¹ u v
  rwa [mul_inv_cancel] at h

/-- Dimension-free rejection certificate for a supplied quantified
nonhalting obstruction. This is Step 3 of the base compiler after exact
deductions. It does not assume that low-loss game strategies already yield
the unitary tuple, which is a separate Step 4. -/
theorem Certificates.excludes_approximation [Nonempty n] (φ : G →* U n)
    (d : ℝ) (hd : 0 ≤ d) (hJ : φ J = -1)
    (hOldNo : (∀ k, hsDistance (φ (Rold k)) 1 ≤ d) → hsDistance (φ w) 1 < 1 / 2)
    (hApprox : ∀ k, hsDistance (φ (R k)) 1 ≤ min d (1 / 4) / S.depth) : False := by
  let δ := min d (1 / 4) / (S.depth : ℝ)
  have hN : 0 < (S.depth : ℝ) := by exact_mod_cast S.depth_pos
  have hd₀ : 0 ≤ δ := div_nonneg (le_min hd (by norm_num)) hN.le
  have hb {q : G} (L : List (Letter G C)) (hL : eval R L = q) (hlen : L.length ≤ S.depth) :
      hsDistance (φ q) 1 ≤ min d (1 / 4) := by
    apply (hs_of_certificate φ R L hL δ hApprox).trans
    have hcast : (L.length : ℝ) ≤ S.depth := by exact_mod_cast hlen
    exact (mul_le_mul_of_nonneg_right hcast hd₀).trans_eq (by dsimp [δ]; field_simp)
  have hOld : ∀ k, hsDistance (φ (Rold k)) 1 ≤ d := fun k =>
    (hb _ (S.old_ok k) (S.old_le_depth k)).trans (min_le_left _ _)
  have hMarked := (hb _ S.marker_ok S.marker_le_depth).trans
    (min_le_right d (1 / 4 : ℝ))
  rw [map_mul, map_inv, hs_mul_inv_one] at hMarked
  have hFlipped := (hb _ S.flip_ok S.flip_le_depth).trans (min_le_right d (1 / 4 : ℝ))
  rw [map_mul, map_inv, hs_mul_inv_one, map_mul, hJ, neg_mul, one_mul] at hFlipped
  simp only [markerComm, map_mul, map_inv] at hMarked
  simp only [markerFlip, map_mul, map_inv] at hFlipped
  exact (not_lt_of_ge (word_survives_of_marker (φ w) (φ a) (φ j) (φ t)
    hMarked hFlipped).le) (hOldNo hOld)

end Papers.LowTotalDegree.BCSHalting.BaseNormalClosureCertificate
