import NativeRevisionConsequencesTraceAffineSigned
import Papers.LowTotalDegree.BCSHalting.AffineProjectorTensor

/-! Character observations of the actual repeated affine PVMs factor
into tensor products of signed base observations. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace HaltingLCS.NativeRevisionConsequencesTraceRepeatedSigned
open Classical Matrix QuantumParallelRepetition
open Papers.LowTotalDegree.BCSHalting
open AffineGameReuse AffineProjectorTensor RepeatedAffineData
open ProjectiveLegalRows HaltingLCSBinaryComparison
open NativeRevisionConsequencesTraceSignedPermutation NativeRevisionConsequencesTraceParity
open NativeRevisionConsequencesTraceAffineSigned
noncomputable section

private theorem observe_rename_tensor {K N M E : Type} [Fintype K] [Fintype N] [Fintype M]
    [Fintype E] [DecidableEq K] [DecidableEq N] [DecidableEq M] {B : K → Type} [∀ k,Fintype (B k)]
    (P : ∀ k, POVM (B k) N) (f : E ≃ (∀ k,B k)) (g : (K → N) ≃ M)
    (χ : ∀ k, B k → ℂ) :
    observe (rename (tensorPOVMDep P) f g) (fun e => ∏ k, χ k (f e k)) =
      (PerfectRepetition.tensor (fun k => observe (P k) (χ k))).submatrix g.symm g.symm := by
  ext i j
  simp only [observe,rename,Matrix.sum_apply,Matrix.smul_apply,Matrix.submatrix_apply,
      tensorPOVMDep,PerfectRepetition.tensor,smul_eq_mul]
  calc
    _ = ∑ a : ∀ k, B k, ∏ k, (χ k (a k) * (P k).effect (a k) (g.symm i k) (g.symm j k)) := by
      apply Fintype.sum_equiv f
      intro a
      rw [Finset.prod_mul_distrib]
      rfl
    _ = _ := (Fintype.prod_sum (fun (k : K) (a : B k) =>
      χ k a * (P k).effect a (g.symm i k) (g.symm j k))).symm

private theorem pad_dot {w b : ℕ} (hw : w ≤ b) (h : Fin b → ZMod 2)
    (a : Fin w → ZMod 2) :
    h ⬝ᵥ padBits (b := b) a = restrictBits hw h ⬝ᵥ a := by
  unfold dotProduct
  let e : Fin w ↪ Fin b := ⟨Fin.castLE hw,Fin.castLE_injective _⟩
  calc
    _ = ∑ j ∈ Finset.univ.map e, h j * padBits a j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro j _ hj
      have hn : ¬ j.val < w := fun hp =>
        hj (Finset.mem_map.mpr ⟨⟨j.val,hp⟩,Finset.mem_univ _,Fin.ext rfl⟩)
      simp [padBits,hn]
    _ = _ := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [e,padBits,restrictBits,i.isLt]

variable {X Y : Type} [Fintype X] [Fintype Y] {m k b : ℕ}
variable {D : Data X Y 1}

private def componentMask (xs : Fin k → X) (hb : (data D k).width xs ≤ b)
    (h : Fin b → ZMod 2) (i : Fin k) (j : Fin (D.width (xs i))) : ZMod 2 :=
  restrictBits hb h ((column D xs).symm ⟨i,j⟩)

private theorem split_mask_dot (xs : Fin k → X) (hb : (data D k).width xs ≤ b)
    (h : Fin b → ZMod 2) (a : Fin ((data D k).width xs) → ZMod 2) :
    h ⬝ᵥ padBits a = ∑ i, componentMask xs hb h i ⬝ᵥ unflatten D xs a i := by
  rw [pad_dot hb]
  unfold dotProduct
  change (∑ i : Fin (width D xs), restrictBits hb h i * a i) = _
  rw [Fintype.sum_equiv (column D xs) _
    (fun j => restrictBits hb h ((column D xs).symm j) * a ((column D xs).symm j))
      (fun i => by simp),Fintype.sum_sigma]
  rfl

theorem repeated_left_signed (P : ConcreteVerifierPerfect.AffineProjectors D m)
    (hP : ∀ x (h : Fin (D.width x) → ZMod 2),
      SignedPermutation (observe (P.left x) (fun a => bitPhase (h ⬝ᵥ a))))
    (xs : Fin k → X) (hb : (data D k).width xs ≤ b)
    (h : Fin b → ZMod 2) :
    SignedPermutation (observe ((repeatProjectors P k).left xs)
      (fun a => bitPhase (h ⬝ᵥ padBits a))) := by
  let f := unflatten D xs
  let g := basisEquiv m k
  let χ (i : Fin k) (a : Fin (D.width (xs i)) → ZMod 2) :=
    bitPhase (componentMask xs hb h i ⬝ᵥ a)
  have he (a : Fin ((data D k).width xs) → ZMod 2) :
      bitPhase (h ⬝ᵥ padBits a) = ∏ i, χ i (f a i) := by
    rw [split_mask_dot xs hb h a,bitPhase_sum]
  simp_rw [he]
  have ht := observe_rename_tensor (K := Fin k) (N := Fin m) (M := Fin (m ^ k))
    (fun i => P.left (xs i)) f g χ
  have hsign : SignedPermutation
      ((PerfectRepetition.tensor (fun i => observe (P.left (xs i)) (χ i))).submatrix g.symm g.symm) :=
    reindex_signed g (tensor_signed _ (fun i => hP (xs i) (componentMask xs hb h i)))
  rw [← ht] at hsign
  exact hsign

theorem repeated_right_signed (P : ConcreteVerifierPerfect.AffineProjectors D m)
    (hP : ∀ y (h : Fin 1 → ZMod 2),
      SignedPermutation (observe (P.right y) (fun a => bitPhase (h ⬝ᵥ a))))
    (ys : Fin k → Y) (s : Fin k → ZMod 2) :
    SignedPermutation (observe ((repeatProjectors P k).right ys)
      (fun a => bitPhase (s ⬝ᵥ a))) := by
  let f := outEquiv k
  let g := basisEquiv m k
  let χ (i : Fin k) (a : Fin 1 → ZMod 2) :=
    bitPhase ((fun _ : Fin 1 => s i) ⬝ᵥ a)
  have he (a : Fin k → ZMod 2) : bitPhase (s ⬝ᵥ a) = ∏ i, χ i (f a i) := by
    rw [dotProduct,bitPhase_sum]
    simp [χ,f,outEquiv,dotProduct]
  simp_rw [he]
  change SignedPermutation (observe (rename (tensorPOVMDep (fun i => P.right (ys i))) f g) _)
  rw [observe_rename_tensor (K := Fin k) (N := Fin m) (M := Fin (m ^ k)) _ f g χ]
  apply reindex_signed
  exact tensor_signed _ (fun i => hP (ys i) (fun _ => s i))

/-- The three exact reflection families used by the emitted comparison
rows all retain signed-permutation form after repetition. -/
theorem reflectionFamily_repeated_signed (P : ConcreteVerifierPerfect.AffineProjectors D m)
    (hP : ∀ x (h : Fin (D.width x) → ZMod 2),
      SignedPermutation (observe (P.left x) (fun a => bitPhase (h ⬝ᵥ a))))
    (hQ : ∀ y (h : Fin 1 → ZMod 2),
      SignedPermutation (observe (P.right y) (fun a => bitPhase (h ⬝ᵥ a))))
    (hb : ∀ xs, (data D k).width xs ≤ b)
    (v : ComparisonRowSampling.Key (Fin k → X) (Fin k → Y) (ZMod 2) b k) :
    SignedPermutation (reflectionFamily (repeatProjectors P k) v) := by
  rcases v with ⟨x,h⟩ | ⟨x,h⟩ | ⟨y,s⟩
  · exact repeated_left_signed P hP x (hb x) h
  · exact repeated_left_signed P hP x (hb x) h
  · exact repeated_right_signed P hQ y s

end
end HaltingLCS.NativeRevisionConsequencesTraceRepeatedSigned
#print axioms HaltingLCS.NativeRevisionConsequencesTraceRepeatedSigned.reflectionFamily_repeated_signed
