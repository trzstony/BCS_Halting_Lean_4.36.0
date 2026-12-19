module

public import Papers.LowTotalDegree.BCSHalting.TracialMajorityWeakMass
import Mathlib.Tactic

/-! Trace union bounds for actual commuting events. They apply to a
masked parity failure even when the three predictions are correlated. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialEventUnion

open Filter TracialHilbertAction TracialSignIndicators TracialMajorityWeakMass

variable {ι : Type} (dim : ι → ℕ) (Ω : Ultrafilter ι)

theorem event_mass_mono {e f : E dim Ω} (he : IsEvent dim Ω e) (hf : IsEvent dim Ω f)
    (hComm : Commute e f) (h : e * f = e) : mass dim Ω e ≤ mass dim Ω f := by
  have hf' : f * e = e := hComm.eq.symm.trans h
  have hDiff : f - e = f * (1 - e) := by rw [mul_sub, mul_one, hf']
  have hNonneg := mass_nonneg dim Ω
    (event_mul dim Ω hf (event_complement dim Ω he) ((Commute.one_right f).sub_right hComm.symm))
  rw [← hDiff, mass_sub] at hNonneg
  linarith

theorem masked_event_le {m e f : E dim Ω} (hm : IsEvent dim Ω m)
    (he : IsEvent dim Ω e) (hf : IsEvent dim Ω f)
    (hme : Commute m e) (hmf : Commute m f) (hef : Commute e f) :
    mass dim Ω ((m * e) * f) ≤ mass dim Ω (m * f) := by
  have he' := event_mul dim Ω hm he hme
  have hf' := event_mul dim Ω hm hf hmf
  have ht := event_mul dim Ω he' hf (hmf.mul_left hef)
  have hSub : ((m * e) * f) * (m * f) = (m * e) * f := by
    calc
      _ = m * e * (f * m) * f := by noncomm_ring
      _ = m * (e * m) * (f * f) := by rw [← hmf.eq]; noncomm_ring
      _ = (m * m) * e * f := by rw [← hme.eq, hf.2]; noncomm_ring
      _ = _ := by rw [hm.2]
  have hComm' : Commute ((m * e) * f) (m * f) := by
    apply Commute.mul_left
    · apply Commute.mul_left
      · exact (Commute.refl m).mul_right hmf
      · exact hme.symm.mul_right hef
    · exact hmf.symm.mul_right (Commute.refl f)
  exact event_mass_mono dim Ω ht hf' hComm' hSub

set_option maxHeartbeats 1100000 in
-- The masked trace argument unfolds the noncommutative quotient operations.
/-- The mask is contained in the union of the three events if its
intersection with the three complements vanishes. -/
theorem masked_union3 {m e f g : E dim Ω}
    (hm : IsEvent dim Ω m) (he : IsEvent dim Ω e) (hf : IsEvent dim Ω f) (hg : IsEvent dim Ω g)
    (hme : Commute m e) (hmf : Commute m f) (hmg : Commute m g)
    (hef : Commute e f) (heg : Commute e g) (hfg : Commute f g)
    (hCover : ((m * (1 - e)) * (1 - f)) * (1 - g) = 0) :
    mass dim Ω m ≤ joint dim Ω m e + joint dim Ω m f + joint dim Ω m g := by
  let m' := m * (1 - e)
  let m'' := m' * (1 - f)
  have hec := event_complement dim Ω he
  have hfc := event_complement dim Ω hf
  have hmec := (Commute.one_right m).sub_right hme
  have hm' := event_mul dim Ω hm hec hmec
  have hm'f : Commute m' f :=
    hmf.mul_left ((Commute.one_left f).sub_left hef)
  have hm'g : Commute m' g :=
    hmg.mul_left ((Commute.one_left g).sub_left heg)
  have hf'g := (Commute.one_left g).sub_left hfg
  have hEq : m = m * e + m' * f + m'' * g := by
    change m'' * (1 - g) = 0 at hCover
    have hZero : m'' - m'' * g = 0 := by simpa only [mul_sub, mul_one] using hCover
    rw [← sub_eq_zero.mp hZero]
    change m = m * e + (m * (1 - e)) * f + ((m * (1 - e)) * (1 - f))
    noncomm_ring
  have h₁ := masked_event_le dim Ω hm hec hf hmec hmf ((Commute.one_left f).sub_left hef)
  have h₂aux := masked_event_le dim Ω hm' hfc hg
    ((Commute.one_right m').sub_right hm'f) hm'g hf'g
  have h₂ := h₂aux.trans
    (masked_event_le dim Ω hm hec hg hmec hmg ((Commute.one_left g).sub_left heg))
  have hEq' := congrArg (mass dim Ω) hEq
  rw [mass_add, mass_add] at hEq'
  unfold joint
  linarith

end Papers.LowTotalDegree.BCSHalting.TracialEventUnion
