module

public import Papers.LowTotalDegree.BCSHalting.PrecisionFiniteCompiler
public import Papers.LowTotalDegree.BCSHalting.PrimitivePrecisionBudget
public import Papers.LowTotalDegree.BCSHalting.PrecisionWordComputability
public import Papers.LowTotalDegree.BCSHalting.ComputableListMap
import Mathlib.Tactic

/-! The final merging of the finite requests and the exact common
tolerance is computable on primitive wire data. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionOutputComputability

open MatrixMachineWitness MatrixGroupGeneration MatrixRationalSOSSearch
open MatrixSOSKazhdanInputs MatrixRationalSOSCandidate PrecisionFiniteCompiler
open PrecisionTransvectionLists MatrixSOSEffectiveCertificate MatrixSOSCompilerComputable
open PrimitivePrecisionBudget PrecisionWordComputability
open PrimitiveGaussianCodes (RatCode ratValue)
open HaltingGroupWitness (Word)

abbrev Code (n : ℕ) := List (Word (Letter n)) × RatCode

def decode {n : ℕ} (r : Code n) : Run n := (r.1, ratValue r.2)

def codeRuns {I : Type} [Encodable I] (n : ℕ) (label : I → Letter n)
    (S W : List (Word I)) (C β : RatCode) (hβ : 0 < ratValue β)
    (h : ∀ w, DisplacementBound n label S w C) : List (Code n) :=
  W.map fun w =>
    let r := compile n label S w C β hβ (h w)
    (r.1.map (relabel label), r.2)

theorem codeRuns_decode {I : Type} [Encodable I] (n : ℕ) (label : I → Letter n)
    (S W : List (Word I)) (C β : RatCode) (hβ : 0 < ratValue β)
    (h : ∀ w, DisplacementBound n label S w C) :
    (codeRuns n label S W C β hβ h).map decode = runs n label S W C β hβ h := by
  simp only [codeRuns, runs, List.map_map, Function.comp_def, decode]

def codedCertificateRuns {n k : ℕ} (hk : 0 < k) (s : Setup n) (h : Bounds n) :
    List (Code (n + 1)) :=
  let β := betaCode k s
  let hp := betaCode_pos hk s
  codeRuns (n + 1) (pLabel (n + 1)) (generators (n + 1)) s.top h.Cₚ β hp h.p ++
  codeRuns (n + 1) (pOneLabel (n + 1)) (pOneGenerators (n + 1)) s.pOne h.Cₚ₁ β hp h.pOne ++
  codeRuns (n + 1) (hLabel (n + 1)) (hGenerators (n + 1)) s.h h.Cₕ β hp h.h

theorem codedCertificateRuns_decode {n k : ℕ} (hk : 0 < k) (s : Setup n) (h : Bounds n) :
    (codedCertificateRuns hk s h).map decode = certificateRuns hk s h := by
  simp only [codedCertificateRuns, certificateRuns, List.map_append, codeRuns_decode]

def rawOutput {n k : ℕ} (hk : 0 < k) (s : Setup n) (h : Bounds n) : Code (n + 1) :=
  let R := codedCertificateRuns hk s h
  (s.directChecks ++ R.flatMap Prod.fst, toleranceCode k (count s) (R.map Prod.snd))

theorem rawOutput_exact {n k : ℕ} (hk : 0 < k) (s : Setup n) (h : Bounds n) :
    decode (rawOutput hk s h) = output hk s h := by
  simp only [rawOutput, output, decode, toleranceCode_spec hk]
  rw [← codedCertificateRuns_decode hk s h]
  simp only [List.flatMap_map, List.map_map, Function.comp_def, decode]

variable {A : Type} [Primcodable A]

theorem codeRuns_computable {I : Type} [Primcodable I] [Finite I]
    (n : ℕ) (label : I → Letter n) (S : List (Word I)) (W : A → List (Word I)) (C : RatCode)
    (β : A → RatCode) (hW : Computable W) (hβ : Primrec β) (hp : ∀ a, 0 < ratValue (β a))
    (h : ∀ w, DisplacementBound n label S w C) :
    Computable fun a => codeRuns n label S (W a) C (β a) (hp a) h := by
  have hcomp : Computable fun z : A × Word I =>
      compile n label S z.2 C (β z.1) (hp z.1) (h z.2) :=
    compile_computable n label (fun _ => S) Prod.snd (fun _ => C) (fun z => β z.1)
      (Primrec.const S) Primrec.snd (Primrec.const C) (hβ.comp Primrec.fst)
      (fun z => hp z.1) (fun z => h z.2)
  have hmap : Primrec fun r : List (Word I) × RatCode => (r.1.map (relabel label), r.2) :=
    (Primrec.list_map Primrec.fst ((relabel_rec label).comp Primrec.snd).to₂).pair Primrec.snd
  exact ComputableListMap.list_map W _ [] hW (hmap.to_comp.comp hcomp).to₂

private def combineWire {W : Type} (x : (ℕ × ℕ) × (List W × List (List W × RatCode))) :
    List W × RatCode :=
  (x.2.1 ++ x.2.2.flatMap Prod.fst, toleranceCode x.1.1 x.1.2 (x.2.2.map Prod.snd))

private theorem combineWire_rec {W : Type} [Primcodable W] :
    Primrec (combineWire (W := W)) := by
  have hfl : Primrec fun l : List (List W × RatCode) => l.flatMap Prod.fst :=
    Primrec.list_flatMap .id (Primrec.fst.comp Primrec.snd).to₂
  have hm : Primrec fun l : List (List W × RatCode) => l.map Prod.snd :=
    Primrec.list_map .id (Primrec.snd.comp Primrec.snd).to₂
  exact (Primrec.list_append.comp (Primrec.fst.comp Primrec.snd)
    (hfl.comp (Primrec.snd.comp Primrec.snd))).pair
    (toleranceCode_rec _ _ _ (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)
      (hm.comp (Primrec.snd.comp Primrec.snd)))

private theorem combine_computable {W : Type} [Primcodable W] (k N : A → ℕ)
    (direct : A → List W) (R : A → List (List W × RatCode))
    (hk : Primrec k) (hN : Primrec N) (hC : Computable direct) (hR : Computable R) :
    Computable fun a =>
      (direct a ++ (R a).flatMap Prod.fst, toleranceCode (k a) (N a) ((R a).map Prod.snd)) :=
  (combineWire_rec (W := W)).to_comp.comp ((hk.to_comp.pair hN.to_comp).pair (hC.pair hR))

theorem betaCode_rec {n : ℕ} (k : A → ℕ) (s : A → Setup n) (hk : ∀ a, 0 < k a)
    (hK : Primrec k) (hN : Primrec fun a => count (s a)) :
    Primrec fun a => betaCode (k a) (s a) :=
  (slackCode_rec.comp hK hN).of_eq fun a => slackCode_eq_ofRat (hk a) _

theorem codedCertificateRuns_computable {n : ℕ} (k : A → ℕ) (s : A → Setup n)
    (hk : ∀ a, 0 < k a) (h : Bounds n) (hβ : Primrec fun a => betaCode (k a) (s a))
    (hTop : Computable fun a => (s a).top) (hPOne : Computable fun a => (s a).pOne)
    (hH : Computable fun a => (s a).h) :
    Computable fun a => codedCertificateRuns (hk a) (s a) h := by
  let β := fun a => betaCode (k a) (s a)
  have hp (a : A) : 0 < ratValue (β a) := betaCode_pos (hk a) (s a)
  have hP := codeRuns_computable (A := A) (I := PLetter (n + 1))
    (n + 1) (pLabel (n + 1)) (generators (n + 1))
    (fun a => (s a).top) h.Cₚ β hTop hβ hp h.p
  have hP1 := codeRuns_computable (A := A) (I := POneLetter (n + 1))
    (n + 1) (pOneLabel (n + 1)) (pOneGenerators (n + 1))
    (fun a => (s a).pOne) h.Cₚ₁ β hPOne hβ hp h.pOne
  have hH' := codeRuns_computable (A := A) (I := HLetter (n + 1))
    (n + 1) (hLabel (n + 1)) (hGenerators (n + 1))
    (fun a => (s a).h) h.Cₕ β hH hβ hp h.h
  exact Computable.list_append.comp (Computable.list_append.comp hP hP1) hH'

theorem rawOutput_computable {n : ℕ} (k : A → ℕ) (s : A → Setup n)
    (hk : ∀ a, 0 < k a) (h : Bounds n)
    (hK : Primrec k) (hN : Primrec fun a => count (s a))
    (hTop : Computable fun a => (s a).top) (hPOne : Computable fun a => (s a).pOne)
    (hH : Computable fun a => (s a).h) (hDirect : Computable fun a => (s a).directChecks) :
    Computable fun a => rawOutput (hk a) (s a) h :=
  combine_computable k (fun a => count (s a)) (fun a => (s a).directChecks)
    (fun a => codedCertificateRuns (hk a) (s a) h) hK hN hDirect
    (codedCertificateRuns_computable k s hk h (betaCode_rec k s hk hK hN) hTop hPOne hH)

end Papers.LowTotalDegree.BCSHalting.PrecisionOutputComputability
