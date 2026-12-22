module

public import Papers.LowTotalDegree.BCSHalting.PrecisionOutputComputability
import Mathlib.Tactic

/-! The final compiler also accepts computable (not necessarily primitive
recursive) gate-list counts and request lists. A positive-default guard
makes the executable code total on unrestricted natural wire inputs. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionOutputClosure

open PrimitivePrecisionBudget PrimitiveGaussianCodes
open MatrixGroupGeneration
open MatrixMachineWitness MatrixSOSKazhdanInputs MatrixRationalSOSCandidate
open MatrixSOSEffectiveCertificate MatrixSOSCompilerComputable MatrixRationalSOSSearch
open PrecisionOutputComputability PrecisionWordComputability
open PrecisionFiniteCompiler PrecisionTransvectionLists
open HaltingGroupWitness (Word)

def positiveCode (β : RatCode) : RatCode := if ratLE β zeroCode then oneCode else β

theorem positiveCode_pos (β : RatCode) : 0 < ratValue (positiveCode β) := by
  unfold positiveCode
  split <;> rename_i h
  · simp
  · exact lt_of_not_ge fun hn => h ((ratLE_spec β zeroCode).mpr (by simpa using hn))

theorem positiveCode_eq (β : RatCode) (hβ : 0 < ratValue β) : positiveCode β = β := by
  unfold positiveCode
  apply ite_eq_right
  intro h
  exact hβ.not_ge (by simpa using (ratLE_spec β zeroCode).mp h)

theorem positiveCode_rec : Primrec positiveCode := by
  refine (Primrec.cond (ratLE_rec.comp Primrec.id (Primrec.const zeroCode))
    (Primrec.const oneCode) Primrec.id).of_eq fun β => ?_
  simp only [id_eq, positiveCode]
  cases ratLE β zeroCode <;> rfl

variable {A I : Type} [Primcodable A] [Primcodable I] [Finite I]

theorem compiledRequest_computable (n : ℕ) (label : I → Letter n)
    (S : List (Word I)) (C : RatCode) (h : ∀ w, DisplacementBound n label S w C)
    (w : A → Word I) (β : A → RatCode) (hw : Computable w) (hβ : Computable β)
    (hpos : ∀ a, 0 < ratValue (β a)) :
    Computable fun a => compile n label S (w a) C (β a) (hpos a) (h (w a)) := by
  have hc : Computable fun z : Word I × RatCode =>
      compile n label S z.1 C (positiveCode z.2) (positiveCode_pos z.2) (h z.1) :=
    compile_computable n label (fun _ => S) Prod.fst (fun _ => C) (fun z => positiveCode z.2)
      (Primrec.const S) Primrec.fst (Primrec.const C) (positiveCode_rec.comp Primrec.snd)
      (fun z => positiveCode_pos z.2) (fun z => h z.1)
  refine (hc.comp (hw.pair hβ)).of_eq fun a => ?_
  simp only [positiveCode_eq (β a) (hpos a)]

theorem codeRuns_computable_of_computable (n : ℕ) (label : I → Letter n)
    (S : List (Word I)) (W : A → List (Word I)) (C : RatCode)
    (β : A → RatCode) (hW : Computable W) (hβ : Computable β) (hp : ∀ a, 0 < ratValue (β a))
    (h : ∀ w, DisplacementBound n label S w C) :
    Computable fun a => codeRuns n label S (W a) C (β a) (hp a) h := by
  have hcomp := compiledRequest_computable n label S C h (A := A × Word I)
    Prod.snd (fun z => β z.1) Computable.snd (hβ.comp Computable.fst) (fun z => hp z.1)
  have hmap : Primrec fun r : List (Word I) × RatCode => (r.1.map (relabel label), r.2) :=
    (Primrec.list_map Primrec.fst ((relabel_rec label).comp Primrec.snd).to₂).pair Primrec.snd
  exact ComputableListMap.list_map W _ [] hW (hmap.to_comp.comp hcomp).to₂

private theorem length_computable {X : Type} [Primcodable X] (f : A → List X)
    (hf : Computable f) : Computable fun a => (f a).length :=
  Primrec.list_length.to_comp.comp hf

variable {n : ℕ}

theorem count_computable (s : A → Setup n)
    (hGates : Computable fun a => (s a).gates)
    (hDepth : Computable fun a => (s a).depth)
    (hTop : Computable fun a => (s a).top)
    (hPOne : Computable fun a => (s a).pOne)
    (hH : Computable fun a => (s a).h)
    (hDirect : Computable fun a => (s a).directChecks) :
    Computable fun a => count (s a) := by
  exact Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_add.to_comp.comp
          (Primrec.nat_add.to_comp.comp
            (Primrec.nat_add.to_comp.comp (Computable.const 1)
              (length_computable _ hGates))
            (length_computable _ hDepth))
          (length_computable _ hTop))
        (length_computable _ hPOne))
      (length_computable _ hH))
    (length_computable _ hDirect)

private def mergeCode {X : Type} (a : (ℕ × ℕ) × (List X × List (List X × RatCode))) :
    List X × RatCode :=
  (a.2.1 ++ a.2.2.flatMap Prod.fst, toleranceCode a.1.1 a.1.2 (a.2.2.map Prod.snd))

private theorem mergeCode_rec {X : Type} [Primcodable X] : Primrec (mergeCode (X := X)) := by
  have hfl : Primrec fun l : List (List X × RatCode) => l.flatMap Prod.fst :=
    Primrec.list_flatMap .id (Primrec.fst.comp Primrec.snd).to₂
  have hm : Primrec fun l : List (List X × RatCode) => l.map Prod.snd :=
    Primrec.list_map .id (Primrec.snd.comp Primrec.snd).to₂
  exact (Primrec.list_append.comp (Primrec.fst.comp Primrec.snd)
    (hfl.comp (Primrec.snd.comp Primrec.snd))).pair
    (toleranceCode_rec _ _ _ (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)
      (hm.comp (Primrec.snd.comp Primrec.snd)))

set_option maxHeartbeats 800000 in
-- The nested certificate instances elaborate separately for all three subgroups.
theorem rawOutput_computable_of_computable (k : A → ℕ) (s : A → Setup n)
    (hk : ∀ a, 0 < k a) (h : Bounds n) (hK : Computable k)
    (hN : Computable fun a => count (s a))
    (hTop : Computable fun a => (s a).top) (hPOne : Computable fun a => (s a).pOne)
    (hH : Computable fun a => (s a).h) (hDirect : Computable fun a => (s a).directChecks) :
    Computable fun a => rawOutput (hk a) (s a) h := by
  let β := fun a => betaCode (k a) (s a)
  have hβ' : Computable fun a => slackCode (k a) (count (s a)) :=
    slackCode_rec.to_comp.comp hK hN
  have hβ : Computable β := hβ'.of_eq fun a => slackCode_eq_ofRat (hk a) _
  have hp (a : A) : 0 < ratValue (β a) := betaCode_pos (hk a) (s a)
  have hP := codeRuns_computable_of_computable (A := A) (I := PLetter (n + 1))
    (n + 1) (pLabel (n + 1)) (PrecisionTransvectionLists.generators (n + 1))
    (fun a => (s a).top) h.Cₚ β hTop hβ hp h.p
  have hP1 := codeRuns_computable_of_computable (A := A) (I := POneLetter (n + 1))
    (n + 1) (pOneLabel (n + 1)) (pOneGenerators (n + 1))
    (fun a => (s a).pOne) h.Cₚ₁ β hPOne hβ hp h.pOne
  have hH' := codeRuns_computable_of_computable (A := A) (I := HLetter (n + 1))
    (n + 1) (hLabel (n + 1)) (hGenerators (n + 1))
    (fun a => (s a).h) h.Cₕ β hH hβ hp h.h
  have hr : Computable fun a => codedCertificateRuns (hk a) (s a) h :=
    Computable.list_append.comp (Computable.list_append.comp hP hP1) hH'
  exact mergeCode_rec.to_comp.comp ((hK.pair hN).pair (hDirect.pair hr))

end Papers.LowTotalDegree.BCSHalting.PrecisionOutputClosure
