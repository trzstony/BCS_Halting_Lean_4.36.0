import NativeKernelDrawFaithful
import NativeKernelBranchImagesCore

/-! Exact occurrence indexing of the three-branch native draw list. In
particular the link occurrences are retained when their mass is zero. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 450000
namespace HaltingLCS.NativeKernelOrderedDraws

open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting CVY CVY.Weighted
open scoped BigOperators
open HaltingLCSKernelSampler ProjectionPCPFieldBitNativeCodec
open HaltingLCS.NativeFieldMasks HaltingLCS.NativeConcreteKernel HaltingLCS.NativeConcreteKernelSetup
open HaltingLCS.NativeKernelDrawSemantics HaltingLCS.NativeKernelDraws
open HaltingLCS.NativeKernelDrawFaithful (expose radix weightedNames_exact)
open HaltingLCS.NativeKernelResources (profile profile_exact)
open HaltingLCS.NativeCVYLines (ordinaryLines canonicalPair)
open HaltingLCS.NativeRootMassArithmetic (Fraction)
open HaltingLCS.NativeKernelBranchImagesCore (flatten_product)

noncomputable section
attribute [local instance] HaltingLCS.NativeConcreteKernel.nativeFintype
  HaltingLCS.NativeConcreteKernel.nativeDecEq

variable {n : ℕ} (S : Selected n)

local notation "k" => fieldWidth (kernelTarget n)
local notation "M" => S.modulus
local notation "F" => K M
local notation "D" => dimension (n := n)
local notation "R" => Query F (Pt F (D false)) (D true) n
local notation "ls" => ordinaryLines (profile (n,true))
local notation "P" => ((2^k) ^ D false)
local notation "W" => ((2^k) ^ D true)

local instance : Fact (Irreducible (Modulus M)) := ⟨S.irreducible⟩
local instance : Fact ((Modulus M).Monic) := ⟨S.monic⟩
local instance : Fact ((Modulus M).natDegree = k) := ⟨S.degree⟩

theorem pointList (b : Bool) : pointLabels (n,b) = List.ofFn
    (fun i : Fin ((2^k)^D b) => radix S ((CanonicalVerifierLines.pointLabel (label M)).symm i)) := by
  rw [pointLabels_exact,profile_exact _ S]
  change List.range (2 ^ (k * D b)) = _
  rw [pow_mul]
  apply List.ext_getElem (by simp)
  intro j hj hj'
  rw [List.getElem_range,List.getElem_ofFn]
  unfold radix
  rw [Equiv.apply_symm_apply]

abbrev layerCount (j : ℕ) :=
  let q := 2 ^ fieldWidth (kernelTarget j)
  (ordinaryLines (profile (j,true))).length +
    q ^ dimension (n := j) false * q ^ dimension (n := j) true +
    j * q ^ dimension (n := j) true

def ordinal : Fin (layerCount n) ≃ R :=
  let a := (ls).length
  let b := P*W
  let c := n*W
  let splitLeft : Fin (a+b) ≃ Fin a ⊕ Fin b := finSumFinEquiv.symm
  let splitMain : Fin (layerCount n) ≃ Fin (a+b) ⊕ Fin c := finSumFinEquiv.symm
  let ePartial : Fin b ≃ Pt F (D false) × Pt F (D true) :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr
      (CanonicalVerifierLines.pointLabel (label M)).symm
      (CanonicalVerifierLines.pointLabel (label M)).symm)
  let link : Fin c ≃ Fin n × Pt F (D true) :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr
      (Equiv.refl (Fin n)) (CanonicalVerifierLines.pointLabel (label M)).symm)
  (splitMain.trans (Equiv.sumCongr splitLeft (Equiv.refl (Fin c)))).trans
    ((Equiv.sumCongr (Equiv.sumCongr (lineEquiv S true) ePartial) link).trans
      (Equiv.sumAssoc _ _ _))

private theorem ofFn_sum {A : Type} {a b : ℕ} (f : Fin a ⊕ Fin b → A) :
    List.ofFn (f ∘ finSumFinEquiv.symm) =
      List.ofFn (f ∘ Sum.inl) ++ List.ofFn (f ∘ Sum.inr) := by
  rw [List.ofFn_add]
  congr 1
  · apply congrArg List.ofFn
    funext i
    exact congrArg f (finSumFinEquiv_symm_apply_castAdd i)
  · apply congrArg List.ofFn
    funext j
    exact congrArg f (finSumFinEquiv_symm_apply_natAdd j)

def occurrence (μs : Fin n → Fraction) : R → Occurrence
  | .inl l => (expose S (.inl l),(1,3*(ls).length))
  | .inr (.inl (z,w)) => (expose S (.inr (.inl (z,w))),(1,P*(3*W)))
  | .inr (.inr (i,w)) => (expose S (.inr (.inr (i,w))),((μs i).1,(μs i).2*(3*W)))

theorem occurrence_draw (μs : Fin n → Fraction) (q : R) :
    (occurrence S μs q).1 = expose S q := by
  rcases q with l | ⟨z,w⟩ | ⟨i,w⟩ <;> rfl

private theorem linesOf_exact (μs : Fin n → Fraction) :
    linesOf (n,List.ofFn μs) = List.ofFn
      (fun i : Fin (ls).length => occurrence S μs (.inl (lineEquiv S true i))) := by
  unfold linesOf sampleLines
  rw [← List.ofFn_getElem_eq_map]
  apply congrArg List.ofFn
  funext i
  change ((0,((ls).get i).1,((ls).get i).2),(1,3*(ls).length)) = _
  rw [line_index_exact S true i]
  rfl

private theorem partialOf_exact (μs : Fin n → Fraction) :
    partialOf (n,List.ofFn μs) =
      List.ofFn (fun t : Fin (P*W) =>
        let (i,j) := finProdFinEquiv.symm t
        occurrence S μs (.inr (.inl
          ((CanonicalVerifierLines.pointLabel (label M)).symm i,
            (CanonicalVerifierLines.pointLabel (label M)).symm j)))) := by
  unfold partialOf partialNames
  rw [pointList S true,pointList S false]
  simp only [List.length_ofFn,sampleBranch,sampleDirections,List.flatMap_def,List.map_ofFn,Function.comp_def]
  exact flatten_product (fun p : Fin P × Fin W => occurrence S μs (.inr (.inl
    ((CanonicalVerifierLines.pointLabel (label M)).symm p.1,
      (CanonicalVerifierLines.pointLabel (label M)).symm p.2))))

private theorem linkOf_exact (μs : Fin n → Fraction) :
    linkOf (n,List.ofFn μs) =
      List.ofFn (fun t : Fin (n*W) =>
        let (i,j) := finProdFinEquiv.symm t
        occurrence S μs (.inr (.inr (i,(CanonicalVerifierLines.pointLabel (label M)).symm j)))) := by
  unfold linkOf
  rw [weightedNames_exact,pointList S true]
  simp only [List.length_ofFn,sampleBranch,sampleDirections,List.flatMap_def,List.map_ofFn,Function.comp_def]
  exact flatten_product (fun p : Fin n × Fin W => occurrence S μs (.inr (.inr
    (p.1,(CanonicalVerifierLines.pointLabel (label M)).symm p.2))))

private theorem ordinal_split (t : Fin ((ls).length + P*W) ⊕ Fin (n*W))
    (μs : Fin n → Fraction) :
    occurrence S μs (ordinal S (finSumFinEquiv t)) =
      match t with
      | .inl a => Sum.elim (fun i => occurrence S μs (.inl (lineEquiv S true i)))
          (fun a => let (i,j) := finProdFinEquiv.symm a
            occurrence S μs (.inr (.inl
              ((CanonicalVerifierLines.pointLabel (label M)).symm i,
                (CanonicalVerifierLines.pointLabel (label M)).symm j))))
          (finSumFinEquiv.symm a)
      | .inr a => let (i,j) := finProdFinEquiv.symm a
          occurrence S μs (.inr (.inr (i,(CanonicalVerifierLines.pointLabel (label M)).symm j))) := by
  simp only [ordinal,Equiv.trans_apply,Equiv.symm_apply_apply]
  cases t with
  | inl a =>
    simp only [Equiv.sumCongr_apply,Sum.map_inl]
    generalize finSumFinEquiv.symm a = u
    cases u <;> rfl
  | inr a => rfl

private theorem match_eq_sumElim {A B C : Type} (l : A → C) (r : B → C) (t : A ⊕ B) :
    (match t with | .inl a => l a | .inr b => r b) = Sum.elim l r t := by
  cases t <;> rfl

private theorem list_concat_exact {A : Type} {a b c : ℕ}
    (fa : Fin a → A) (fb : Fin b → A) (fc : Fin c → A) (fOut : Fin (a+b+c) → A)
    (h : ∀ t : Fin (a+b) ⊕ Fin c, fOut (finSumFinEquiv t) =
      Sum.elim (fun j => Sum.elim fa fb (finSumFinEquiv.symm j)) fc t) :
    List.ofFn fa ++ List.ofFn fb ++ List.ofFn fc = List.ofFn fOut := by
  let g : Fin (a+b) ⊕ Fin c → A := Sum.elim (fun j => Sum.elim fa fb (finSumFinEquiv.symm j)) fc
  have he : fOut = g ∘ finSumFinEquiv.symm := by
    funext j
    have hj := h (finSumFinEquiv.symm j)
    rw [Equiv.apply_symm_apply] at hj
    exact hj
  rw [he,ofFn_sum]
  exact congrArg (fun a => a ++ List.ofFn fc) (ofFn_sum (Sum.elim fa fb)).symm

attribute [local irreducible] ordinal occurrence expose

theorem draws_exact (μs : Fin n → Fraction) :
    NativeKernelDraws.draws (n,List.ofFn μs) = List.ofFn (occurrence S μs ∘ ordinal S) := by
  rw [NativeKernelDraws.draws,linesOf_exact S,partialOf_exact S,linkOf_exact S]
  apply list_concat_exact (a := (ls).length) (b := P*W) (c := n*W)
  intro t
  refine (ordinal_split S t μs).trans ?_
  cases t <;> simp only [Sum.elim_inl, Sum.elim_inr]

theorem occurrence_mean (μs : Fin n → Fraction) (μ : PMF (Fin n))
    (hμ : ∀ i, NativeKernelRealDrawLaw.value (μs i) = (μ i).toReal) (g : R → ℝ) :
    (∑ q : R, NativeKernelRealDrawLaw.value (occurrence S μs q).2 * g q) =
      bitRealExpect (HaltingLCSKernelSampler.law (show 1 ≤ D true by simp [dimension]) μ : PMF R) g := by
  let eg := Function.extend (expose S) g (fun _ => 0)
  have he (q : R) : eg (expose S q) = g q :=
    (NativeKernelDrawFaithful.expose_injective S).extend_apply g (fun _ => 0) q
  have h := NativeKernelDrawFaithful.realLaw S eg μs μ hμ
  rw [show eg ∘ expose S = g from funext he,draws_exact S] at h
  unfold NativeKernelRealDrawLaw.expect at h
  simp only [List.map_ofFn,List.sum_ofFn,Function.comp_def,occurrence_draw,he] at h
  rw [← h]
  exact (Fintype.sum_equiv (ordinal S) _ _ (fun _ => rfl)).symm

private theorem collapse_unique {A : Type} [Fintype A] (w g : A → ℝ) (q : A)
    (h1 : g q = 1) (h0 : ∀ a, a ≠ q → g a = 0) : (∑ a, w a * g a) = w q := by
  classical
  rw [Finset.sum_eq_single q]
  · rw [h1,mul_one]
  · intro b _ hb
    rw [h0 b hb,mul_zero]
  · simp

theorem occurrence_mass (μs : Fin n → Fraction) (μ : PMF (Fin n))
    (hμ : ∀ i, NativeKernelRealDrawLaw.value (μs i) = (μ i).toReal) (q : R) :
    NativeKernelRealDrawLaw.value (occurrence S μs q).2 =
      ((HaltingLCSKernelSampler.law (show 1 ≤ D true by simp [dimension]) μ : PMF R) q).toReal := by
  classical
  let pp : PMF R := HaltingLCSKernelSampler.law (show 1 ≤ D true by simp [dimension]) μ
  let g (a : R) : ℝ := if a = q then 1 else 0
  have e := occurrence_mean S μs μ hμ g
  change (∑ a : R, NativeKernelRealDrawLaw.value (occurrence S μs a).2 * g a) =
      ∑ a : R, (pp a).toReal * g a at e
  change _ = (pp q).toReal
  have hg1 : g q = 1 := by simp [g]
  have hg0 : ∀ a, a ≠ q → g a = 0 := by intro a ha; simp [g,ha]
  exact (collapse_unique (A := R) (fun a => NativeKernelRealDrawLaw.value (occurrence S μs a).2) g q hg1 hg0).symm.trans
    (e.trans (collapse_unique (A := R) (fun a => (pp a).toReal) g q hg1 hg0))

end
end HaltingLCS.NativeKernelOrderedDraws

#print axioms HaltingLCS.NativeKernelOrderedDraws.draws_exact

#print axioms HaltingLCS.NativeKernelOrderedDraws.occurrence_mass
