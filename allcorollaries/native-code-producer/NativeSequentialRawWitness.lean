import NativeSequentialRawPath
import MIPRE.Foundations.ValueApprox.RawComplete

set_option autoImplicit false
set_option maxHeartbeats 440000
namespace HaltingLCS.NativeSequentialRawPath
open MIPRE.ValueApprox Matrix
noncomputable section

def scaledVector (n k : ℕ) (v : Vec) : Fin n → ℂ :=
  fun i => (vget v i).toC / k

theorem representation (J d n : ℕ) (U : Fin J → Matrix (Fin d) (Fin d) ℂ)
    (ψ : Fin n → ℂ) (hU : ∀ j i k, U j i k ∈ GaussianRat) (hψ : ∀ i, ψ i ∈ GaussianRat) :
    ∃ k : ℕ, 0 < k ∧ ∃ (g : Gates) (v : Vec),
      (∀ j : Fin J, mat (g.getD j []) d k = U j) ∧ scaledVector n k v = ψ := by
  classical
  let s : Finset ℂ := (Finset.univ.image fun q : Fin J × Fin d × Fin d =>
    U q.1 q.2.1 q.2.2) ∪ Finset.univ.image ψ
  have hS : ∀ z ∈ s, z ∈ GaussianRat := by
    intro z hz
    simp only [s,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and] at hz
    rcases hz with ⟨q,rfl⟩ | ⟨q,rfl⟩
    · exact hU q.1 q.2.1 q.2.2
    · exact hψ q
  obtain ⟨k,hk,hks⟩ := exists_common_den s hS
  have hM (j : Fin J) (i l : Fin d) : U j i l ∈ s :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(j,i,l),Finset.mem_univ _,rfl⟩)
  have hv (i : Fin n) : ψ i ∈ s :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  let g : Gates := List.ofFn fun j : Fin J =>
    List.ofFn fun i : Fin d => List.ofFn fun l : Fin d => Classical.choose (hks _ (hM j i l))
  let v : Vec := List.ofFn fun i : Fin n => Classical.choose (hks _ (hv i))
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  refine ⟨k,hk,g,v,?_,?_⟩
  · intro j
    ext i l
    simp only [g,mat,Matrix.of_apply,entry,getD_ofFn]
    rw [div_eq_iff hk']
    exact (Classical.choose_spec (hks _ (hM j i l))).symm.trans (mul_comm _ _)
  · funext i
    simp only [scaledVector,v,vget,getD_ofFn]
    rw [div_eq_iff hk']
    exact (Classical.choose_spec (hks _ (hv i))).symm.trans (mul_comm _ _)

end
end HaltingLCS.NativeSequentialRawPath
#print axioms HaltingLCS.NativeSequentialRawPath.representation
