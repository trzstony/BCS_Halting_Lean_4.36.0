import NativeSequentialRawScore

set_option autoImplicit false
set_option maxHeartbeats 570000
namespace HaltingLCS.NativeSequentialRawPath
open MIPRE.ValueApprox Matrix
open HaltingLCS.NativeSequentialUnitaryDensity (energy pathScore pathScore_rational_witness)
open NativeSequentialRawUnitary (isUnitaryRaw_iff)
noncomputable section

def HasWinAbove (D : ProgramData) (hD : valid D) (t : ℝ) : Prop :=
  ∃ U : Fin (historyCount D) → Matrix (Fin (localDim D)) (Fin (localDim D)) ℂ,
    (∀ j, U j ∈ Matrix.unitaryGroup _ ℂ) ∧
    ∃ ψ : Fin (globalDim D) → ℂ, ψ ≠ 0 ∧
      t < pathScore (typedHistory D hD.1) (lifts D) (acceptedBranches D) (U,ψ)

private theorem rawState_ne_zero_iff (D : ProgramData) (c : Candidate) (hk : c.1 ≠ 0) :
    rawState D c ≠ 0 ↔ PInt.Lt' PInt.zero (outputNorm (globalDim D) c.2.2) := by
  rw [PInt.lt'_iff,PInt.toInt_zero]
  have hK : (0 : ℝ) < (c.1 : ℝ)^2 := by positivity
  constructor
  · intro h
    have hh := HaltingLCS.NativeSequentialUnitaryDensity.energy_pos h
    rw [rawState_energy,div_pos_iff_of_pos_right hK] at hh
    exact_mod_cast hh
  · intro h hz
    have hh : (0 : ℝ) < ((outputNorm (globalDim D) c.2.2).toInt : ℝ) := by exact_mod_cast h
    have hbad := rawState_energy D c
    rw [hz, show energy (0 : Fin (globalDim D) → ℂ) = 0 from by simp [energy]] at hbad
    exact (div_pos hh hK).ne' hbad.symm

theorem valid_iff (D : ProgramData) (c : Candidate) :
    rawValid D c ↔ 0 < c.1 ∧ (∀ j, rawGates D c j ∈ Matrix.unitaryGroup _ ℂ) ∧
      rawState D c ≠ 0 := by
  have single (hk : c.1 ≠ 0) (j : Fin (historyCount D)) :
      NativeSequentialRawUnitary.IsUnitaryRaw (c.2.1.getD j.val []) (localDim D) c.1 ↔
        rawGates D c j ∈ Matrix.unitaryGroup (Fin (localDim D)) ℂ := by
    have h := isUnitaryRaw_iff (c.2.1.getD j.val []) (d := localDim D) (k := c.1) hk
    rw [Matrix.mem_unitaryGroup_iff',Matrix.star_eq_conjTranspose]
    exact h
  constructor
  · rintro ⟨hk,hU,hψ⟩
    exact ⟨hk,fun j => (single hk.ne' j).1 (hU j.val j.2),
      (rawState_ne_zero_iff D c hk.ne').2 hψ⟩
  · rintro ⟨hk,hU,hψ⟩
    exact ⟨hk,fun j hj => (single hk.ne' ⟨j,hj⟩).2 (hU ⟨j,hj⟩),
      (rawState_ne_zero_iff D c hk.ne').1 hψ⟩

theorem check_iff_score (D : ProgramData) (hD : valid D) (p q : ℕ) (hq : 0 < q)
    (c : Candidate) :
    check D p q c ↔ rawValid D c ∧ (p : ℝ)/q <
      pathScore (typedHistory D hD.1) (lifts D) (acceptedBranches D)
        (rawGates D c,rawState D c) := by
  unfold check
  apply and_congr_right
  intro h
  have hk := h.1
  have hnorm := h.2.2
  rw [PInt.lt'_iff,PInt.toInt_zero] at hnorm
  have hd : (0 : ℝ) < (seedCount D : ℝ) * (c.1 : ℝ)^(2*maxDepth D) *
      ((outputNorm (globalDim D) c.2.2).toInt : ℝ) := by
    have hnr : (0 : ℝ) < ((outputNorm (globalDim D) c.2.2).toInt : ℝ) := by exact_mod_cast hnorm
    have hsr : (0 : ℝ) < seedCount D := by exact_mod_cast hD.2.1
    positivity
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [pathScore_raw_eq D hD c hk.ne',lt_div_iff₀ hd,div_mul_eq_mul_div,div_lt_iff₀ hq',
    PInt.lt'_iff,PInt.toInt_mul,PInt.toInt_mul,PInt.toInt_ofNat,PInt.toInt_ofNat]
  push_cast
  constructor <;> intro hlt
  · have hh : (p : ℝ)*(seedCount D : ℝ)*(c.1 : ℝ)^(2*maxDepth D) *
        ((outputNorm (globalDim D) c.2.2).toInt : ℝ) <
        (q : ℝ)*((totalNumer (scoreCtx D c)).toInt : ℝ) := by exact_mod_cast hlt
    linear_combination hh
  · have hh : (p : ℝ)*(seedCount D : ℝ)*(c.1 : ℝ)^(2*maxDepth D) *
        ((outputNorm (globalDim D) c.2.2).toInt : ℝ) <
        (q : ℝ)*((totalNumer (scoreCtx D c)).toInt : ℝ) := by linear_combination hlt
    exact_mod_cast hh

theorem exists_check_iff (D : ProgramData) (hD : valid D) (p q : ℕ) (hq : 0 < q) :
    (∃ c, check D p q c) ↔ HasWinAbove D hD ((p : ℝ)/q) := by
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨hv,ht⟩ := (check_iff_score D hD p q hq c).1 hc
    exact ⟨_,((valid_iff D c).1 hv).2.1,_,((valid_iff D c).1 hv).2.2,ht⟩
  · rintro ⟨U,hU,ψ,hψ,ht⟩
    obtain ⟨V,v,hv,hV,hVG,hvG,hscore⟩ := pathScore_rational_witness
      (typedHistory D hD.1) (lifts D) (acceptedBranches D) U ψ hU hψ _ ht
    obtain ⟨k,hk,g,u,hg,hu⟩ := representation (historyCount D) (localDim D) (globalDim D) V v hVG hvG
    let c : Candidate := (k,g,u)
    have hcG : rawGates D c = V := funext hg
    have hcS : rawState D c = v := by
      rw [← hu]
      funext i
      change (k : ℂ)⁻¹ * (vget u i).toC = (vget u i).toC / k
      rw [div_eq_mul_inv,mul_comm]
    refine ⟨c,(check_iff_score D hD p q hq c).2 ⟨?_,?_⟩⟩
    · exact (valid_iff D c).2 ⟨hk,hcG.symm ▸ hV,hcS.symm ▸ hv⟩
    · rwa [hcG,hcS]

end
end HaltingLCS.NativeSequentialRawPath
#print axioms HaltingLCS.NativeSequentialRawPath.exists_check_iff
