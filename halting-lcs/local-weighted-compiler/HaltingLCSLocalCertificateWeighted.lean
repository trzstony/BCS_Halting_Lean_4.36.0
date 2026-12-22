import HaltingLCSLocalCertificateNumeric
import HaltingLCSLocalWeightedLaw

/-! The local defect charging step for the assembled layout and one
rounded assignment on its global variables. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace HaltingLCS.LocalWeighted

open Finset Papers.LowTotalDegree.BCSHalting
open BaseGame BaseRestrictionGap BaseNormalClosureCertificate LocalCertificates
open HaltingLCSWeightedRounding HaltingLCSLocalSystemWeights SlofstraSixRows
open HaltingGroupWitness (Word)

noncomputable section

variable {I R d : Type} [DecidableEq I] [DecidableEq R] [Fintype R]
  [Fintype d] [DecidableEq d]
variable (rels : R → Word I) (W : Word I)

abbrev LocalSlots :=
  ∀ (s : R ⊕ Bool) (x : localRow rels W s),
    Fin 3 ≃ {j // j ∈ (localLayout rels W s).support x}

variable (S : LocalSlots rels W)
variable (Z : GlobalVar rels W → U d)

def globalSlot (r : GlobalRow rels W) (k : Fin 3) : GlobalVar rels W :=
  localEmbedding rels W r.1 (S r.1 r.2 k).val

theorem globalSlot_mem (r : GlobalRow rels W) (k : Fin 3) :
    globalSlot rels W S r k ∈ (layout rels W).support r :=
  Finset.mem_map.mpr ⟨_, (S r.1 r.2 k).property, rfl⟩

theorem globalSlot_injective (r : GlobalRow rels W) :
    Function.Injective (globalSlot rels W S r) := fun _ _ h =>
  (S r.1 r.2).injective (Subtype.ext ((localEmbedding rels W r.1).injective h))

def restriction (s : R ⊕ Bool) : localVar rels W s → U d :=
  Z ∘ localEmbedding rels W s

def globalRowError (r : GlobalRow rels W) : ℝ :=
  ∑ k, hsDistance (rowRelator Z (globalSlot rels W S r) ((layout rels W).rhs r) k) 1 ^ 2

theorem globalRowError_nonneg (r : GlobalRow rels W) : 0 ≤ globalRowError rels W S Z r :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem localRowError_eq (s : R ⊕ Bool) (r : localRow rels W s) :
    rowError (localLayout rels W s) (S s) (restriction rels W Z s) r =
      globalRowError rels W S Z ⟨s, r⟩ := by
  unfold rowError globalRowError rowRelator
  apply Finset.sum_congr rfl
  intro k _
  have he : rowWord (globalSlot rels W S ⟨s, r⟩) k =
      (rowWord (rowName (localLayout rels W s) (S s) r) k).map (localEmbedding rels W s) := by
    fin_cases k <;> rfl
  rw [he, HaltingConjugacyWords.eval, HaltingConjugacyWords.eval, List.map_map]
  rfl

theorem systemError_eq (s : R ⊕ Bool) :
    (∑ r ∈ systemRows rels W s, globalRowError rels W S Z r) =
      ∑ r, rowError (localLayout rels W s) (S s) (restriction rels W Z s) r := by
  simp only [systemRows, Finset.sum_map, Function.Embedding.coeFn_mk, localRowError_eq]

def systemTarget (s : R ⊕ Bool) : F (localVar rels W s) :=
  match s with
  | .inl k => wordTarget rels W (.inl k)
  | .inr false => wordTarget rels W (.inr ())
  | .inr true => markerTarget

def systemDefect (s : R ⊕ Bool) : ℝ :=
  hsDistance (roundedEval (restriction rels W Z s) (systemTarget rels W s)) 1 ^ 2

def uniformBound (L₀ : ℕ) : ℕ :=
  Classical.choose (concrete_uniform_certificate_bound L₀)

theorem uniformBound_positive (L₀ : ℕ) : 1 ≤ uniformBound L₀ :=
  (Classical.choose_spec (concrete_uniform_certificate_bound L₀)).1

theorem local_cert_at_uniformBound (L₀ : ℕ) (hRel : ∀ k, (rels k).length ≤ L₀)
    (hW : W.length ≤ L₀) (s : R ⊕ Bool) :
      (systemRows rels W s).card ≤ uniformBound L₀ ∧
      ∃ C : List (Letter (F (localVar rels W s)) (Relator (localVar rels W s) (localRow rels W s))),
        BaseNormalClosureCertificate.eval (relator (localLayout rels W s) (S s)) C =
          systemTarget rels W s ∧ C.length ≤ uniformBound L₀ := by
  have ⟨hword, hmarker⟩ := (Classical.choose_spec (concrete_uniform_certificate_bound L₀)).2
  rw [card_systemRows]
  rcases s with k | (_ | _)
  · exact hword I R rels W hRel hW (.inl k) (S (.inl k))
  · exact hword I R rels W hRel hW (.inr ()) (S (.inr false))
  · exact hmarker (S (.inr true))

theorem local_cert_choice (L₀ : ℕ) (hRel : ∀ k, (rels k).length ≤ L₀) (hW : W.length ≤ L₀) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ s,
      (systemRows rels W s).card ≤ K ∧
      ∃ C : List (Letter (F (localVar rels W s)) (Relator (localVar rels W s) (localRow rels W s))),
        BaseNormalClosureCertificate.eval (relator (localLayout rels W s) (S s)) C =
          systemTarget rels W s ∧ C.length ≤ K :=
  ⟨uniformBound L₀, uniformBound_positive L₀, local_cert_at_uniformBound rels W S L₀ hRel hW⟩

theorem combined_certificate_error (ν : R → ℚ) (hν : ∀ r, 0 < ν r)
    (hZ : ∀ v, Z v * Z v = 1)
    (K : ℕ) (hSize : ∀ s, (systemRows rels W s).card ≤ K)
    (hCert : ∀ s, ∃ C : List (Letter (F (localVar rels W s))
        (Relator (localVar rels W s) (localRow rels W s))),
        BaseNormalClosureCertificate.eval (relator (localLayout rels W s) (S s)) C =
          systemTarget rels W s ∧ C.length ≤ K) :
    (∑ k, (ν k : ℝ) * systemDefect rels W Z (.inl k)) +
      systemDefect rels W Z (.inr false) + systemDefect rels W Z (.inr true) ≤
      4 * (K : ℝ) ^ 3 * ∑ r, (rowWeightRat rels W ν r : ℝ) * globalRowError rels W S Z r := by
  simp only [rowWeightRat_cast]
  have hp (r : R) : 0 ≤ (ν r : ℝ) := by exact_mod_cast (hν r).le
  have hz (s : R ⊕ Bool) : ((systemRows rels W s).card : ℝ) ≤ K := by exact_mod_cast hSize s
  have hd (s : R ⊕ Bool) : 0 ≤ systemDefect rels W Z s := sq_nonneg _
  have hlocal (s : R ⊕ Bool) :
      systemDefect rels W Z s ≤ (K : ℝ) ^ 2 * ∑ i ∈ systemRows rels W s,
        globalRowError rels W S Z i := by
    obtain ⟨C, hw, hK⟩ := hCert s
    rw [systemError_eq]
    exact certificate_error (localLayout rels W s) (S s) (restriction rels W Z s)
      (fun v => hZ (localEmbedding rels W s v)) K C hK (systemTarget rels W s) hw
  exact combined_defect_le (fun r => (ν r : ℝ)) hp
    (systemRows rels W) (systemRows_nonempty rels W) K hz
    (globalRowError rels W S Z) (globalRowError_nonneg rels W S Z)
    (systemDefect rels W Z) hd hlocal

end
end HaltingLCS.LocalWeighted
