import NativeSequentialRawPathSemantics
import NativeSequentialRawCheck
import NativeSequentialRawWitness

set_option autoImplicit false
set_option maxHeartbeats 600000
namespace HaltingLCS.NativeSequentialRawPath
open MIPRE.ValueApprox Matrix
open HaltingLCS.NativeSequentialUnitaryDensity (energy pathOp pathScore sparseLift)
open scoped BigOperators
noncomputable section

def typedHistory (D : ProgramData) (hD : 0 < historyCount D) (s : Step) :
    Fin (historyCount D) := ⟨s.1 % historyCount D, Nat.mod_lt _ hD⟩

def lifts (D : ProgramData) (s : Step) := sparseLift (select (globalDim D) (localDim D) s)

def acceptedBranches (D : ProgramData) : List (ℚ × Path) :=
  (paths D).map fun p => (((seedCount D : ℚ)⁻¹),p)

def valid (D : ProgramData) : Prop :=
  0 < historyCount D ∧ 0 < seedCount D ∧
    ∀ p ∈ paths D, p.length ≤ maxDepth D ∧
      ∀ s ∈ p, s.1 < historyCount D ∧ StepValid (globalDim D) (localDim D) s

def rawGates (D : ProgramData) (c : Candidate) :
    Fin (historyCount D) → Matrix (Fin (localDim D)) (Fin (localDim D)) ℂ :=
  fun i => mat (c.2.1.getD i []) (localDim D) c.1

def rawState (D : ProgramData) (c : Candidate) : Fin (globalDim D) → ℂ :=
  (c.1 : ℂ)⁻¹ • vector (globalDim D) c.2.2

theorem path_history (D : ProgramData) (hD : 0 < historyCount D) (c : Candidate)
    (p : Path) (h : ∀ s ∈ p, s.1 < historyCount D) :
    pathOp (typedHistory D hD) (lifts D) (rawGates D c) p =
      pathOp (fun s : Step => s.1) (lifts D)
        (fun i : ℕ => mat (c.2.1.getD i []) (localDim D) c.1) p := by
  induction p with
  | nil => rfl
  | cons s p ih =>
    simp only [pathOp,rawGates,typedHistory,Nat.mod_eq_of_lt (h s (List.mem_cons_self ..))]
    rw [ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem rawState_energy (D : ProgramData) (c : Candidate) :
    energy (rawState D c) = ((outputNorm (globalDim D) c.2.2).toInt : ℝ) / (c.1 : ℝ)^2 := by
  rw [rawState,energy_smul_any,vector_energy,norm_inv,Complex.norm_natCast,inv_pow,div_eq_mul_inv,mul_comm]

theorem scaled_branch_numer (D : ProgramData) (hD : valid D) (c : Candidate)
    (hk : c.1 ≠ 0) (p : Path) (hp : p ∈ paths D) :
    energy (pathOp (typedHistory D hD.1) (lifts D) (rawGates D c) p *ᵥ rawState D c) =
      ((pathNumer (scoreCtx D c) p).toInt : ℝ) / (c.1 : ℝ)^(2*(maxDepth D+1)) := by
  have hl := (hD.2.2 p hp).1
  have hh := (hD.2.2 p hp).2
  rw [path_history D hD.1 c p (fun s hs => (hh s hs).1)]
  unfold lifts rawState
  rw [energy_path (globalDim D) (localDim D) c.1 c.2.1 p c.2.2 (fun s hs => (hh s hs).2) hk]
  unfold pathNumer scoreCtx
  rw [PInt.toInt_mul,PInt.toInt_ofNat]
  push_cast
  have he : 2*(maxDepth D+1) =
      2*(maxDepth D-p.length) + 2*(p.length+1) := by omega
  rw [he,pow_add]
  have hk' : (c.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  field_simp

private theorem listMapSum_div (l : List Path) (f : Path → ℝ) (E : ℝ) :
    (l.map (fun p => f p / E)).sum = (l.map f).sum / E := by
  induction l with
  | nil => simp
  | cons b l ih => simp only [List.map_cons,List.sum_cons,ih,add_div]

theorem pathScore_raw_eq (D : ProgramData) (hD : valid D) (c : Candidate) (hk : c.1 ≠ 0) :
    pathScore (typedHistory D hD.1) (lifts D) (acceptedBranches D) (rawGates D c,rawState D c) =
      ((totalNumer (scoreCtx D c)).toInt : ℝ) /
        ((seedCount D : ℝ) * (c.1 : ℝ)^(2*maxDepth D) *
          ((outputNorm (globalDim D) c.2.2).toInt : ℝ)) := by
  unfold pathScore acceptedBranches
  rw [List.map_map,rawState_energy]
  have hsum :
      ((paths D).map (fun p =>
        (↑((↑(seedCount D) : ℚ)⁻¹) : ℝ) *
          energy (pathOp (typedHistory D hD.1) (lifts D) (rawGates D c) p *ᵥ rawState D c))).sum =
      ((totalNumer (scoreCtx D c)).toInt : ℝ) /
        ((seedCount D : ℝ)*(c.1 : ℝ)^(2*(maxDepth D+1))) := by
    have hmap : (paths D).map (fun p =>
        (↑((↑(seedCount D) : ℚ)⁻¹) : ℝ) *
          energy (pathOp (typedHistory D hD.1) (lifts D) (rawGates D c) p *ᵥ rawState D c)) =
      (paths D).map fun p => ((pathNumer (scoreCtx D c) p).toInt : ℝ) /
        ((seedCount D : ℝ)*(c.1 : ℝ)^(2*(maxDepth D+1))) := by
      apply List.map_congr_left
      intro p hp
      rw [scaled_branch_numer D hD c hk p hp]
      push_cast
      rw [inv_mul_eq_div,div_div,mul_comm (seedCount D : ℝ)]
    rw [hmap]
    unfold totalNumer
    rw [PInt.toInt_sum,Int.cast_list_sum]
    simp only [scoreCtx,List.map_map]
    exact listMapSum_div (paths D)
      (fun p => ((pathNumer (scoreCtx D c) p).toInt : ℝ)) _
  change ((paths D).map (fun p =>
      (↑((↑(seedCount D) : ℚ)⁻¹) : ℝ) *
        energy (pathOp (typedHistory D hD.1) (lifts D) (rawGates D c) p *ᵥ rawState D c))).sum /
      (((outputNorm (globalDim D) c.2.2).toInt : ℝ) / (c.1 : ℝ)^2) = _

  rw [hsum]
  have hk' : (c.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  rw [show 2*(maxDepth D+1) = 2*maxDepth D+2 by omega,pow_add]
  rw [div_div_eq_mul_div,div_mul_eq_mul_div,div_div]
  rw [show (seedCount D : ℝ) * ((c.1 : ℝ)^(2*maxDepth D) * (c.1 : ℝ)^2) *
      ((outputNorm (globalDim D) c.2.2).toInt : ℝ) =
      ((seedCount D : ℝ) * (c.1 : ℝ)^(2*maxDepth D) *
        ((outputNorm (globalDim D) c.2.2).toInt : ℝ)) * (c.1 : ℝ)^2 by ring]
  exact mul_div_mul_right _ _ (pow_ne_zero _ hk')
end
end HaltingLCS.NativeSequentialRawPath
#print axioms HaltingLCS.NativeSequentialRawPath.pathScore_raw_eq
