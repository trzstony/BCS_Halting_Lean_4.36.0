import NativeNestedDenseEquiv
import Papers.LowTotalDegree.BCSHalting.HaltingLCSCodeViewCompose

/-! The exact dense-name test is the checked abstract two-layer kernel
test with the arithmetic name bijection. Its robustness uses actual
input addresses (allowing repetitions); its honest table can be
assembled without extending any original input assignments. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 520000
namespace HaltingLCS.NativeNestedDenseModel

open NativeNestedDenseEquiv
open Papers.LowTotalDegree.BCSHalting CVY HaltingLCSCodeView

noncomputable section

variable {N n : ℕ} {widths : List ℕ}
variable {T : Fin widths.length → Type} [∀ r, Fintype (T r)]
variable (V : Views N (Fin widths.length)) (slots : Fin widths.length → List ℕ)
variable (hindex : ∀ (r : Fin widths.length), (slots r).length = V.width r)
variable (hslot : ∀ (r : Fin widths.length) (j : Fin (slots r).length),
  (slots r).get j = (V.index r (Fin.cast (hindex r) j)).val)
variable (hin : ∀ (r : Fin widths.length) (i : ℕ), i ∈ slots r → i < N)

abbrev LocalSize (r : Fin widths.length) := (slots r).length + widths.get r

def inputName (r : Fin widths.length) (j : Fin (V.width r)) : Fin (LocalSize slots r) :=
  finSumFinEquiv (Sum.inl (Fin.cast (hindex r).symm j))

def outerName (j : Fin N) : Fin (N+widths.sum) := equiv N widths (.inl j)
def innerName (r : Fin widths.length) : Fin (LocalSize slots r) → Fin (N+widths.sum) :=
  liftName N widths (slots r) r (hin r)

include hslot in
theorem wire (r : Fin widths.length) (j : Fin (V.width r)) :
    innerName slots hin r (inputName V slots hindex r j) =
      outerName (widths := widths) (V.index r j) := by
  apply Fin.ext
  rw [inputName,innerName,liftName_input,outerName,equiv_input,hslot,Fin.cast_cast]
  rfl

variable (W : (r : Fin widths.length) → Views (LocalSize slots r) (T r))

include hslot in
theorem robust (p : PMF (Fin widths.length)) (q : (r : Fin widths.length) → PMF (T r)) (C : Submodule Bit (Word n))
    (μ : PMF (Fin n)) (input : Fin n → Fin N) {K J : ℝ} (hK : 0 ≤ K)
    (hOuter : Robust V p C μ input K)
    (hInner : ∀ r, Robust (W r) (q r) (V.legal r) (viewUniform V r) (inputName V slots hindex r) J) :
    Robust (flatViews W (innerName slots hin)) (flatLaw p q) C μ (outerName (widths := widths) ∘ input) (K*J) :=
  robust_flatViews V W p q C μ input (outerName (widths := widths)) (innerName slots hin)
    (inputName V slots hindex) (wire V slots hindex hslot hin) hK hOuter hInner

def glue (x : Word N) (ext : (r : Fin widths.length) → Word (LocalSize slots r)) : Word (N + widths.sum) :=
  Sum.elim x (fun a => ext a.1 (finSumFinEquiv (.inr a.2))) ∘ (equiv N widths).symm

theorem glue_outer (x : Word N) (ext : (r : Fin widths.length) → Word (LocalSize slots r)) (j : Fin N) :
    glue slots x ext (outerName (widths := widths) j) = x j := by simp [glue,outerName]

include hslot in
theorem glue_inner (x : Word N) (ext : (r : Fin widths.length) → Word (LocalSize slots r))
    (he : ∀ r j, ext r (inputName V slots hindex r j) = x (V.index r j))
    (r : Fin widths.length) (j : Fin (LocalSize slots r)) :
    glue slots x ext (innerName slots hin r j) = ext r j := by
  obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective j
  cases a with
  | inl a =>
    have h : finSumFinEquiv (.inl a : Fin (slots r).length ⊕ Fin (widths.get r)) =
        inputName V slots hindex r (Fin.cast (hindex r) a) := by
      simp [inputName]
    rw [h,wire V slots hindex hslot hin,glue_outer,he]
  | inr a =>
    simp [innerName,liftName,glue]

include hslot in
theorem glue_legal (x : Word N) (ext : (r : Fin widths.length) → Word (LocalSize slots r))
    (he : ∀ r j, ext r (inputName V slots hindex r j) = x (V.index r j))
    (hlegal : ∀ r t, restrict (W r) t (ext r) ∈ (W r).legal t) (t : Σ r, T r) :
    restrict (flatViews W (innerName slots hin)) t (glue slots x ext) ∈
      (flatViews W (innerName slots hin)).legal t := by
  change restrict (W t.1) t.2 (glue slots x ext ∘ innerName slots hin t.1) ∈ (W t.1).legal t.2
  have hg : glue slots x ext ∘ innerName slots hin t.1 = ext t.1 :=
    funext (glue_inner V slots hindex hslot hin x ext he t.1)
  rw [hg]
  exact hlegal t.1 t.2

end
end HaltingLCS.NativeNestedDenseModel

#print axioms HaltingLCS.NativeNestedDenseModel.robust
#print axioms HaltingLCS.NativeNestedDenseModel.glue_legal
