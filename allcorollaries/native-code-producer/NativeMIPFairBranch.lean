import NativeMIPFairGame

set_option autoImplicit false
set_option maxHeartbeats 280000
namespace HaltingLCS.NativeMIPFairGame
open HaltingGameValue (GameData)
open MIPRE MIPRE.ValueApprox
open scoped BigOperators
noncomputable section
theorem branch_weight (d : FairData) (b : Branch) (x y : ℕ) :
    (branchGameData d b).questionWeight x y =
      if x = xTag b.1 ∧ y = yTag b.2.1 then 1 else 0 := by
  change (([(xTag b.1,yTag b.2.1,1)].filter fun t =>
    decide (t.1 = x ∧ t.2.1 = y)).map fun t => t.2.2).sum = _
  by_cases h : x = xTag b.1 ∧ y = yTag b.2.1
  · have hh : xTag b.1 = x ∧ yTag b.2.1 = y := ⟨h.1.symm,h.2.symm⟩
    simp only [List.filter_cons,decide_eq_true hh,ite_true,List.filter_nil,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,add_zero,ite_eq_left h]
  · have hh : ¬ (xTag b.1 = x ∧ yTag b.2.1 = y) := fun hp => h ⟨hp.1.symm,hp.2.symm⟩
    simp only [List.filter_cons,decide_eq_false hh,Bool.false_eq_true,ite_false,List.filter_nil,List.map_nil,List.sum_nil,
      ite_eq_right h]

theorem branch_total (d : FairData) (b : Branch) :
    (branchGameData d b).totalWeight =
      if xTag b.1 < nX d+1 ∧ yTag b.2.1 < nX d+1 then 1 else 0 := by
  classical
  unfold GameData.totalWeight
  simp_rw [branch_weight]
  by_cases hx : xTag b.1 < nX d+1
  · by_cases hy : yTag b.2.1 < nX d+1
    · let a : Fin (nX d+1) := ⟨xTag b.1,hx⟩
      let c : Fin (nX d+1) := ⟨yTag b.2.1,hy⟩
      have he (x y : Fin (nX d+1)) :
          ((x : ℕ) = xTag b.1 ∧ (y : ℕ) = yTag b.2.1) ↔ x = a ∧ y = c :=
        ⟨fun h => ⟨Fin.ext h.1,Fin.ext h.2⟩,fun h => ⟨congrArg Fin.val h.1,congrArg Fin.val h.2⟩⟩
      simp_rw [he,ite_and]
      simp [hx,hy]
    · have he (y : Fin (nX d+1)) : (y : ℕ) ≠ yTag b.2.1 := fun h => hy (h ▸ y.isLt)
      simp [he,hy]
  · have he (x : Fin (nX d+1)) : (x : ℕ) ≠ xTag b.1 := fun h => hx (h ▸ x.isLt)
    simp [he,hx]

theorem branch_mu (d : FairData) (b : Branch)
    (h : xTag b.1 < nX d+1 ∧ yTag b.2.1 < nX d+1)
    (x y : Fin (nX d+1)) :
    (branchGameData d b).game.μ x y =
      if (x : ℕ) = xTag b.1 ∧ (y : ℕ) = yTag b.2.1 then 1 else 0 := by
  rw [GameData.game_μ,branch_total,ite_eq_left h,ite_eq_right (by decide),branch_weight]
  split <;> simp

theorem branch_D (d : FairData) (b : Branch)
    (x y : Fin (nX d+1)) (a c : Fin (nA d+1))
    (hx : (x : ℕ) = xTag b.1) (hy : (y : ℕ) = yTag b.2.1) :
    (branchGameData d b).game.D x y a c = decide ((a.val,c.val) ∈ b.2.2) := by
  rw [GameData.game_D]
  have hxy : x ≠ y := by
    intro he
    have hh := congrArg Fin.val he
    rw [hx,hy] at hh
    unfold xTag yTag at hh
    omega
  rw [ite_eq_right (fun h => hxy h.1)]
  apply Bool.eq_iff_iff.mpr
  simp [branchGameData,hx,hy,List.mem_map]


end
end HaltingLCS.NativeMIPFairGame
