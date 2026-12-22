import Papers.LowTotalDegree.BCSHalting.CVYBitSamplerLaws
import Mathlib.Algebra.CharP.Lemmas

/-! Exact affine covariance of the actual CVY probe. The visible direction
and the hidden parameter are retained in the law; the latter is unchanged.
For pointed comparisons the affine change is a scaling, so the special
zero-parameter bit test and zero directions are preserved. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

namespace HaltingLCS.NativeCVYProbeTransport

open Papers.LowTotalDegree.BCSHalting
open CVY

noncomputable section

variable {F : Type} [Field F]
variable {k m s : ℕ}

def translate (a b : F) (z : Point F s) : Point F s :=
  fun i => a ^ (2 ^ i.val) * z i + b ^ (2 ^ i.val)

def scale (a : F) (z : Point F s) : Point F s :=
  fun i => a ^ (2 ^ i.val) * z i

def scaleEquiv (a : F) (ha : a ≠ 0) : Point F s ≃ Point F s where
  toFun := scale a
  invFun z := fun i => z i / a ^ (2 ^ i.val)
  left_inv z := by
    funext i
    change a ^ (2 ^ i.val) * z i / a ^ (2 ^ i.val) = z i
    field_simp [pow_ne_zero _ ha]
  right_inv z := by
    funext i
    change a ^ (2 ^ i.val) * (z i / a ^ (2 ^ i.val)) = z i
    field_simp [pow_ne_zero _ ha]

def scalarEquiv (a b : F) (ha : a ≠ 0) : F ≃ F where
  toFun t := a*t+b
  invFun t := (t-b)/a
  left_inv t := by
    change (a*t+b-b)/a = t
    field_simp [ha]
    ring
  right_inv t := by
    change a*((t-b)/a)+b = t
    field_simp [ha]
    ring

def nonzeroScale (a : F) (ha : a ≠ 0) : NonzeroParameter F ≃ NonzeroParameter F where
  toFun t := ⟨a*t.val, mul_ne_zero ha t.property⟩
  invFun t := ⟨a⁻¹*t.val, mul_ne_zero (inv_ne_zero ha) t.property⟩
  left_inv t := by
    apply Subtype.ext
    change a⁻¹*(a*t.val) = t.val
    rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  right_inv t := by
    apply Subtype.ext
    change a*(a⁻¹*t.val) = t.val
    rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]

theorem translate_line (a b u : F) (x z : Point F s) :
    translate a b (x + u • z) = translate a b x + u • scale a z := by
  funext i
  simp only [translate, scale, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

variable [CharP F 2]

theorem moment_reparameterize (a b t : F) :
    CVY.momentPoint s (a*t+b) = translate a b (CVY.momentPoint s t) := by
  funext i
  change (a*t+b) ^ (2 ^ i.val) = a ^ (2 ^ i.val) * t ^ (2 ^ i.val) + b ^ (2 ^ i.val)
  rw [add_pow_char_pow, mul_pow]

theorem actual_probe_reparameterize (a b t u : F) (z : Point F s) :
    translate a b (CVY.probePoint t z u) = CVY.probePoint (a*t+b) (scale a z) u := by
  unfold CVY.probePoint
  rw [translate_line, moment_reparameterize]

variable [Fintype F] [DecidableEq F]

def hiddenProbeLaw (t : F) : PMF (Point F s × NonzeroParameter F × Point F s) :=
  (bitUniform (Point F s)).bind (fun z =>
    (bitUniform (NonzeroParameter F)).map (fun u => (z,u,CVY.probePoint t z u.val)))

/-- The exact conditional hidden sampler, including the visible probe
direction, and not just its Bob marginal. -/
theorem hiddenProbeLaw_transport (a b t : F) (ha : a ≠ 0) :
    (hiddenProbeLaw (s := s) t).map (fun r =>
      (scale a r.1,r.2.1,translate a b r.2.2)) = hiddenProbeLaw (s := s) (a*t+b) := by
  unfold hiddenProbeLaw
  rw [PMF.map_bind]
  have he (z : Point F s) :
      ((bitUniform (NonzeroParameter F)).map (fun u => (z,u,CVY.probePoint t z u.val))).map
        (fun r => (scale a r.1,r.2.1,translate a b r.2.2)) =
      (bitUniform (NonzeroParameter F)).map (fun u =>
        (scale a z,u,CVY.probePoint (a*t+b) (scale a z) u.val)) := by
    rw [PMF.map_comp]
    apply congrArg ((bitUniform (NonzeroParameter F)).map)
    funext u
    exact Prod.ext rfl (Prod.ext rfl (actual_probe_reparameterize a b t u.val z))
  simp_rw [he]
  let next : Point F s → PMF (Point F s × NonzeroParameter F × Point F s) := fun z =>
    (bitUniform (NonzeroParameter F)).map (fun u => (z,u,CVY.probePoint (a*t+b) z u.val))
  change (bitUniform (Point F s)).bind (next ∘ scaleEquiv a ha) =
    (bitUniform (Point F s)).bind next
  rw [← PMF.bind_map, bitUniform_map_equiv]

theorem ordinary_parameter_transport (l : LocalVerifierSampler.Line F m) (a b : F) (ha : a ≠ 0) :
    (probeParameterLaw (.inl l : OuterQuestion F k m)).map (scalarEquiv a b ha) =
      probeParameterLaw (.inl l : OuterQuestion F k m) :=
  bitUniform_map_equiv _

theorem pointed_parameter_transport (i : Fin k) (v : Point F m) (a : F) (ha : a ≠ 0) :
    (probeParameterLaw (.inr (i,v))).map (scalarEquiv a 0 ha) = probeParameterLaw (.inr (i,v)) := by
  unfold probeParameterLaw
  rw [PMF.map_bind]
  apply congrArg ((bitUniform Bool).bind)
  funext atZero
  cases atZero
  · simp only [Bool.false_eq_true, ite_false, PMF.map_comp]
    have he : ((scalarEquiv a 0 ha : F → F) ∘ (Subtype.val : NonzeroParameter F → F)) =
        (Subtype.val ∘ (nonzeroScale a ha : NonzeroParameter F → NonzeroParameter F)) := by
      funext t
      change a*t.val+0 = a*t.val
      rw [add_zero]
    rw [he, ← PMF.map_comp, bitUniform_map_equiv]
  · simp only [ite_true, PMF.pure_map]
    change PMF.pure (a*0+0) = PMF.pure 0
    rw [mul_zero, add_zero]

end

end HaltingLCS.NativeCVYProbeTransport

#print axioms HaltingLCS.NativeCVYProbeTransport.hiddenProbeLaw_transport
#print axioms HaltingLCS.NativeCVYProbeTransport.ordinary_parameter_transport
#print axioms HaltingLCS.NativeCVYProbeTransport.pointed_parameter_transport
