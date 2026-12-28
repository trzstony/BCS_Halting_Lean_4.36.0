import NativeRevisionGroupWireSemantics
import Papers.LowTotalDegree.BCSHalting.BaseRestrictionGap

/-! Length-three conversion on the exact polynomial wire, independent of the
upstream machine/corner construction. The negative promise uses the prior
normalized Hilbert--Schmidt distance on finite-dimensional unitaries. -/
namespace HaltingLCS.NativeRevisionGroupSplit

open Papers.LowTotalDegree.BCSHalting
open SlofstraSixRows BaseRestrictionGap
open scoped Matrix.Norms.Frobenius
open Turing.MultiTapeTM ComputableInPolyTime

/-- The marker is one valid generator. All relation occurrences are retained. -/
def WireValid (k : ℕ) (p : Wire) : Prop :=
    (∀ r ∈ p.2.1, r.length ≤ k ∧ validNames p.1 r) ∧
    validNames p.1 p.2.2 ∧ (∃ j, p.2.2 = [(j,false)])

/-- Exact raw-wire finite group promise. All unused ordinal entries may be
assigned the identity; validNames ensures they do not affect the values. -/
def RawYes (k : ℕ) (p : Wire) : Prop :=
    WireValid k p ∧ finiteQuotient p.2.1 p.2.2

def RawObstruction (p : Wire) (α : ℚ) : Prop :=
    ∀ {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] (u : ℕ → U D),
      (∀ w ∈ p.2.1, hsDistance (ev u w) 1 ≤ (α : ℝ)) →
      hsDistance (ev u p.2.2) 1 < (1 : ℝ)/2

def RawNo (k : ℕ) (α : ℚ) (p : Wire) : Prop :=
    WireValid k p ∧ RawObstruction p α

theorem wireValid_three {p : Wire} (h : WireValid 5 p) :
    WireValid 3 (shortenWire p) := by
  obtain ⟨hR,hm,hj⟩ := h
  obtain ⟨hr,ht⟩ := shortenWire_short_valid p hR hm
  exact ⟨hr,ht,hj⟩

theorem raw_yes_three {p : Wire} (h : RawYes 5 p) :
    RawYes 3 (shortenWire p) := by
  obtain ⟨hvalid,hq⟩ := h
  exact ⟨wireValid_three hvalid,
    (wire_finiteQuotient_iff p (fun r hr => (hvalid.1 r hr).2) hvalid.2.1).mp hq⟩

theorem raw_obstruction_three {p : Wire} {α : ℚ} (hα : 0 ≤ α)
    (h : RawObstruction p α) : RawObstruction (shortenWire p) (α/3) := by
  intro D _ _ _ u hu
  apply h u
  let d : U D → ℝ := fun a => hsDistance a 1
  have h1 : d 1 = 0 := by simp [d,hsDistance]
  have hmul (a b : U D) : d (a*b) ≤ d a+d b := by
    simpa [d] using hs_mul_le a b 1 1
  intro r hr
  have hh := wire_pointwise d h1 hmul p u ((α/3 : ℚ) : ℝ)
    (by exact_mod_cast (show 0 ≤ α/3 by positivity)) hu r hr
  change hsDistance (ev u r) 1 ≤ 3 * ((α/3 : ℚ) : ℝ) at hh
  push_cast at hh
  linarith only [hh]

theorem raw_no_three {p : Wire} {α : ℚ} (hα : 0 ≤ α) (h : RawNo 5 α p) :
    RawNo 3 (α/3) (shortenWire p) :=
  ⟨wireValid_three h.1,raw_obstruction_three hα h.2⟩

/-- Genuine revised length-three marked-group reduction. This wrapper is
independent of whether its input construction used the earlier or the new
quadratic polynomial presentation. -/
theorem group_reduction_three_of_raw {X : Type} (enc : X ↪ List Bool)
    (P : X → Prop) (α : ℚ) (hα : 0 < α) (f : X → Wire)
    (hf : ComputableInPolyTime f enc encWire)
    (hs : ∀ x, (P x → RawYes 5 (f x)) ∧ (¬ P x → RawNo 5 α (f x))) :
    ComputableInPolyTime (shortenWire ∘ f) enc encWire ∧
      ∀ x, (P x → RawYes 3 ((shortenWire ∘ f) x)) ∧
        (¬ P x → RawNo 3 (α/3) ((shortenWire ∘ f) x)) := by
  exact ⟨shortenWire_polytime.comp hf, fun x =>
    ⟨fun h => raw_yes_three ((hs x).1 h), fun h => raw_no_three hα.le ((hs x).2 h)⟩⟩

#print axioms raw_yes_three
#print axioms raw_obstruction_three
#print axioms group_reduction_three_of_raw
end HaltingLCS.NativeRevisionGroupSplit
