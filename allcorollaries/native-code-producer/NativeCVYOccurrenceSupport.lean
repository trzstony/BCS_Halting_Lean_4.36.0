import NativeCVYDrawOccurrences

/-! Every finite CVY draw occurrence has strictly positive integer mass
fields when the input point law has positive denominators. Empty
ordinal ranges cause no exceptional zero-denominator rows. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option linter.unusedSimpArgs false

namespace HaltingLCS.NativeCVYOccurrenceSupport

open HaltingLCS.NativeCVYDrawOccurrences
open HaltingLCS.NativeRootMassArithmetic (Fraction)

def PositiveMass (p : Fraction) : Prop := 0 < p.1 ∧ 0 < p.2

theorem PositiveMass.mul {a b : Fraction} (ha : PositiveMass a) (hb : PositiveMass b) :
    PositiveMass (mul a b) :=
  ⟨Nat.mul_pos ha.1 hb.1,Nat.mul_pos ha.2 hb.2⟩

theorem positive_unit {n : ℕ} (h : 0 < n) : PositiveMass (unitMass n) := ⟨by change 0 < 1; decide,h⟩

theorem outer_positive (p : Input) (h : ∀ w ∈ p.2, 0 < w.2.2)
    (j : WeightedOuter) (hj : j ∈ outer p) : PositiveMass j.2 := by
  simp only [outer,List.mem_append,List.mem_flatMap,ordinaryOuter,List.mem_map,pointedAt,
    List.mem_filter,List.mem_range] at hj
  rcases hj with ⟨l,hl,rfl⟩ | ⟨w,⟨hw,hw'⟩,v,hv,rfl⟩
  · exact positive_unit (by omega)
  · exact PositiveMass.mul ⟨of_decide_eq_true hw',h w hw⟩ (positive_unit (by omega))

theorem parameter_positive (p : Context) (t : Parameter) (ht : t ∈ parameters p) :
    PositiveMass t.2 := by
  unfold parameters at ht
  split at ht
  · simp only [pointedParameters,nonzeroParameters,List.mem_cons,List.mem_map,List.mem_range] at ht
    rcases ht with rfl | ⟨i,hi,rfl⟩
    · exact positive_unit (by decide)
    · exact positive_unit (by omega)
  · simp only [allParameters,List.mem_map,List.mem_range] at ht
    obtain ⟨i,hi,rfl⟩ := ht
    exact positive_unit (by omega)

theorem hidden_positive (q : ℕ) (u : Hidden) (hu : u ∈ hidden q) : PositiveMass u.2 := by
  simp only [NativeCVYDrawOccurrences.hidden,nonzeroParameters,List.mem_cons,List.mem_map,List.mem_range] at hu
  rcases hu with rfl | ⟨_,⟨i,hi,rfl⟩,rfl⟩
  · exact positive_unit (by decide)
  · exact positive_unit (by omega)

theorem atOuter_positive (p : Context) (hp : PositiveMass p.2.2)
    (r : Occurrence) (hr : r ∈ atOuter p) : PositiveMass r.2 := by
  simp only [atOuter,List.mem_append,ordinary,ordinaryAt,List.mem_flatMap,List.mem_map,
    List.mem_range,probe,probeAt,options] at hr
  rcases hr with ⟨l,hl,u,hu,rfl⟩ | ⟨t,ht,z,hz,w,hw,rfl⟩
  · exact hp.mul (positive_unit (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)))
  · exact ((hp.mul (parameter_positive p t ht)).mul (positive_unit (by omega))).mul
      (hidden_positive _ w hw)

theorem draws_positive (p : Input) (hp : ∀ w ∈ p.2, 0 < w.2.2) (r : Occurrence)
    (hr : r ∈ draws p) : PositiveMass r.2 := by
  obtain ⟨j,hj,hrj⟩ := List.mem_flatMap.mp hr
  exact atOuter_positive _ (outer_positive p hp j hj) r hrj

end HaltingLCS.NativeCVYOccurrenceSupport

#print axioms HaltingLCS.NativeCVYOccurrenceSupport.draws_positive
