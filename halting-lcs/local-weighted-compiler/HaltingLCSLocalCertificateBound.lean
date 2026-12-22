import HaltingLCSLocalCertificateTargets
import HaltingLCSLocalWeightedCount

/-! Bounded words and generators give a finite library of presentations,
even when the original alphabet and the number of relator occurrences vary. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace HaltingLCS.LocalCertificates

open Finset Papers.LowTotalDegree.BCSHalting
open BaseNormalClosureCertificate

abbrev Code (A : Type) (n : ℕ) := Σ k : Fin (n + 1), Fin k.val → A × Bool

def Code.word {A : Type} {n : ℕ} (c : Code A n) : List (A × Bool) :=
  List.ofFn c.2

def Code.value {A : Type} {n : ℕ} (c : Code A n) : FreeGroup A :=
  FreeGroup.mk c.word

def Code.encode {A : Type} {n : ℕ} (w : List (A × Bool)) (h : w.length ≤ n) : Code A n :=
  ⟨⟨w.length, Nat.lt_succ_of_le h⟩, w.get⟩

@[simp] theorem Code.word_encode {A : Type} {n : ℕ} (w : List (A × Bool))
    (h : w.length ≤ n) : (Code.encode w h).word = w :=
  List.ofFn_getElem

@[simp] theorem Code.value_encode {A : Type} {n : ℕ} (w : List (A × Bool))
    (h : w.length ≤ n) : (Code.encode w h).value = FreeGroup.mk w := by
  rw [Code.value, Code.word_encode]

def CertificateMap {G H J K : Type} [Group G] [Group H]
    (φ : G →* H) (i : J → K) (l : Letter G J) : Letter H K :=
  ⟨φ l.conjugator, i l.index, l.inverse⟩

theorem eval_certificateMap {G H J K : Type} [Group G] [Group H]
    (φ : G →* H) (i : J → K) (R : J → G) (S : K → H)
    (h : ∀ j, S (i j) = φ (R j)) (C : List (Letter G J)) :
    BaseNormalClosureCertificate.eval S (C.map (CertificateMap φ i)) =
      φ (BaseNormalClosureCertificate.eval R C) := by
  simp only [BaseNormalClosureCertificate.eval, map_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  intro l _
  cases e : l.inverse <;> simp [CertificateMap, Letter.eval, h, e]

theorem finite_code_bound (A : Type) [Fintype A] (d n : ℕ) :
    ∃ K : ℕ, 1 ≤ K ∧
      ∀ (S : Finset (Code A d)) (w : Code A n),
        (∃ C : List (Letter (FreeGroup A) ↥S),
          BaseNormalClosureCertificate.eval (fun z => z.val.value) C = w.value) →
        ∃ C : List (Letter (FreeGroup A) ↥S),
          BaseNormalClosureCertificate.eval (fun z => z.val.value) C = w.value ∧ C.length ≤ K := by
  classical
  let T := {p : Finset (Code A d) × Code A n //
    ∃ C : List (Letter (FreeGroup A) ↥p.1),
      BaseNormalClosureCertificate.eval (fun z => z.val.value) C = p.2.value}
  letI : Fintype T := Fintype.ofFinite _
  let C (p : T) := Classical.choose p.property
  let K := max 1 (univ.sup fun p : T => (C p).length)
  refine ⟨K, le_max_left _ _, fun S w h => ?_⟩
  let p : T := ⟨(S, w), h⟩
  exact ⟨C p, Classical.choose_spec p.property,
    (Finset.le_sup (f := fun p : T => (C p).length) (mem_univ p)).trans (le_max_right _ _)⟩

theorem uniform_word_certificate_bound (s d n : ℕ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ (A J : Type) [Fintype J] [Nonempty A],
      (A ↪ Fin s) → ∀ (r : J → List (A × Bool)) (w : List (A × Bool)),
      (∀ j, (r j).length ≤ d) → w.length ≤ n →
      (∃ C : List (Letter (FreeGroup A) J),
        BaseNormalClosureCertificate.eval (fun j => FreeGroup.mk (r j)) C = FreeGroup.mk w) →
      ∃ C : List (Letter (FreeGroup A) J),
        BaseNormalClosureCertificate.eval (fun j => FreeGroup.mk (r j)) C = FreeGroup.mk w ∧
        C.length ≤ K := by
  classical
  obtain ⟨K, hK, hbound⟩ := finite_code_bound (Fin s) d n
  refine ⟨K, hK, ?_⟩
  intro A J _ _ e r w hr hw hcert
  let p (v : List (A × Bool)) : List (Fin s × Bool) := v.map (fun z => (e z.1, z.2))
  have hpr (j : J) : (p (r j)).length ≤ d := by simpa [p] using hr j
  have hpw : (p w).length ≤ n := by simpa [p] using hw
  let cr (j : J) : Code (Fin s) d := Code.encode (p (r j)) (hpr j)
  let cw : Code (Fin s) n := Code.encode (p w) hpw
  let S := univ.image cr
  let idx (j : J) : ↥S := ⟨cr j, mem_image_of_mem cr (mem_univ j)⟩
  have hforward (j : J) : (idx j).val.value = FreeGroup.map e (FreeGroup.mk (r j)) := by
    change (Code.encode (p (r j)) (hpr j)).value = _
    rw [Code.value_encode, FreeGroup.map.mk]
  obtain ⟨C, hC⟩ := hcert
  have hC' : BaseNormalClosureCertificate.eval (fun z : ↥S => z.val.value)
      (C.map (CertificateMap (FreeGroup.map e) idx)) = cw.value := by
    rw [eval_certificateMap (FreeGroup.map e) idx (fun j => FreeGroup.mk (r j))
      (fun z : ↥S => z.val.value) hforward, hC]
    change _ = (Code.encode (p w) hpw).value
    rw [Code.value_encode, FreeGroup.map.mk]
  obtain ⟨C', hC', hlen⟩ := hbound S cw ⟨_, hC'⟩
  have hpre (z : ↥S) : ∃ j : J, cr j = z.val := by
    obtain ⟨j, _, h⟩ := mem_image.mp z.property
    exact ⟨j, h⟩
  let i (z : ↥S) := Classical.choose (hpre z)
  let back := Function.invFun e
  have hback : back ∘ e = id := funext (Function.leftInverse_invFun e.injective)
  have hcancel (g : FreeGroup A) : FreeGroup.map back (FreeGroup.map e g) = g := by
    rw [FreeGroup.map.comp, hback, FreeGroup.map.id]
  have hreverse (z : ↥S) : FreeGroup.mk (r (i z)) = FreeGroup.map back z.val.value := by
    have hz : cr (i z) = z.val := Classical.choose_spec (hpre z)
    rw [← hz]
    change _ = FreeGroup.map back (idx (i z)).val.value
    rw [hforward, hcancel]
  refine ⟨C'.map (CertificateMap (FreeGroup.map back) i), ?_, by simpa using hlen⟩
  rw [eval_certificateMap (FreeGroup.map back) i (fun z : ↥S => z.val.value)
    (fun j => FreeGroup.mk (r j)) hreverse, hC']
  change FreeGroup.map back ((Code.encode (p w) hpw).value) = _
  rw [Code.value_encode, ← FreeGroup.map.mk, hcancel]

end HaltingLCS.LocalCertificates
