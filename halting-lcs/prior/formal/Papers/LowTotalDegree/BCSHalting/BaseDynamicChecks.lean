module

public import Papers.LowTotalDegree.BCSHalting.BaseCodeRecognition
public import Papers.LowTotalDegree.BCSHalting.BaseCodeCanonical
public import Papers.LowTotalDegree.BCSHalting.BaseMachineCheckComputability
import Mathlib.Tactic

/-! Exact recognition of every row and generator relation, including
both distinct incidence variables in the support of the encoded row. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.BaseDynamicChecks

open Primrec Encodable BaseLayoutNumericCodes BaseCodeRecognition BaseCodeCanonical
open BaseGame BaseStrategyApproximationOrdered BaseSolutionPresentationOrdered

def member (L : List ℕ) (z : ℕ) : Bool := L.contains z

theorem member_rec : Primrec₂ member := by
  refine (list_any fst ((Primrec.beq.comp (snd.comp fst) snd).to₂)).to₂.of_eq ?_
  intro L z
  exact List.contains_eq_any_beq.symm

def incident (L : List ℕ) (v w : ℕ) : Bool :=
  L.contains v && L.contains w && !(v == w)

theorem incident_rec {A : Type} [Primcodable A] {L : A → List ℕ} {v w : A → ℕ}
    (hL : Primrec L) (hv : Primrec v) (hw : Primrec w) :
    Primrec fun z => incident (L z) (v z) (w z) :=
  Primrec.and.comp (Primrec.and.comp (member_rec.comp hL hv) (member_rec.comp hL hw))
    (Primrec.not.comp (Primrec.beq.comp hv hw))

def parts (z : ℕ) : ℕ × ℕ × ℕ := (z.unpair.1, z.unpair.2.unpair)

def testIncident (z : List ℕ × ℕ × ℕ) : Bool := incident z.1 z.2.1 z.2.2

def incidentArgs (s : ℕ → List ℕ) (z : ℕ) : List ℕ × ℕ × ℕ :=
  (s (parts z).1, (parts z).2)

def pairValid (vr vv : Validator) (support : ℕ → List ℕ) (z : ℕ) : Bool :=
  prod vr (prod vv vv) z && testIncident (incidentArgs support z)

def genValid (vv : Validator) : Validator := sum vv unit

def checkValid (vr vv : Validator) (support : ℕ → List ℕ) : Validator :=
  sum (sum vr (pairValid vr vv support)) (sum (genValid vv) vv)

private theorem sum_computable {A : Type} [Primcodable A] (p q : A → Validator)
    (hp : Computable₂ p) (hq : Computable₂ q) : Computable₂ fun a => sum (p a) (q a) := by
  have hLeft := hp.comp Computable.fst (nat_div2.to_comp.comp Computable.snd)
  have hRight := hq.comp Computable.fst (nat_div2.to_comp.comp Computable.snd)
  have hCond : Primrec (fun z : Bool × Bool × Bool => bif z.1 then z.2.1 else z.2.2) :=
    Primrec.cond fst (fst.comp snd) (snd.comp snd)
  exact hCond.to_comp.comp ((nat_bodd.to_comp.comp Computable.snd).pair
    (hRight.pair hLeft))

private theorem prod_computable {A : Type} [Primcodable A] (p q : A → Validator)
    (hp : Computable₂ p) (hq : Computable₂ q) : Computable₂ (fun a => prod (p a) (q a)) := by
  let X := A × ℕ
  have hA : Computable (fun z : X => z.1) := Computable.fst
  have hN : Computable (fun z : X => z.2.unpair) := Computable.unpair.comp Computable.snd
  have hP : Computable (fun z : X => p z.1 z.2.unpair.1) :=
    hp.comp hA (Computable.fst.comp hN)
  have hQ : Computable (fun z : X => q z.1 z.2.unpair.2) :=
    hq.comp hA (Computable.snd.comp hN)
  exact Primrec.and.to_comp.comp hP hQ

private theorem parts_computable : Computable parts := by
  have hFirst : Computable (fun z : ℕ => z.unpair.1) :=
    Computable.fst.comp Computable.unpair
  have hRest : Computable (fun z : ℕ => z.unpair.2.unpair) :=
    Computable.unpair.comp (Computable.snd.comp Computable.unpair)
  exact hFirst.pair hRest

private theorem testIncident_computable : Computable testIncident :=
  (incident_rec (L := Prod.fst) (v := fun z : List ℕ × ℕ × ℕ => z.2.1)
    (w := fun z : List ℕ × ℕ × ℕ => z.2.2) fst (fst.comp snd) (snd.comp snd)).to_comp

private theorem incidentArgs_computable {A : Type} [Primcodable A] (support : A → ℕ → List ℕ)
    (hS : Computable₂ support) : Computable₂ (fun a => incidentArgs (support a)) := by
  let U := A × ℕ
  have hParts : Computable (fun z : U => parts z.2) := parts_computable.comp Computable.snd
  have hIndex : Computable (fun z : U => (parts z.2).1) := Computable.fst.comp hParts
  have hPair : Computable (fun z : U => (parts z.2).2) := Computable.snd.comp hParts
  have hSupport : Computable (fun z : U => support z.1 (parts z.2).1) :=
    hS.comp Computable.fst hIndex
  exact hSupport.pair hPair

private theorem pairValid_computable {A : Type} [Primcodable A] (vr vv : A → Validator)
    (support : A → ℕ → List ℕ) (hr : Computable₂ vr) (hv : Computable₂ vv)
    (hS : Computable₂ support) :
    Computable₂ (fun a => pairValid (vr a) (vv a) (support a)) := by
  let U := A × ℕ
  have hP : Computable₂ (fun a => prod (vv a) (vv a)) := prod_computable vv vv hv hv
  have hQ : Computable (fun z : U => prod (vr z.1) (prod (vv z.1) (vv z.1)) z.2) :=
    prod_computable vr (fun a => prod (vv a) (vv a)) hr hP
  have hArgs : Computable (fun z : U => incidentArgs (support z.1) z.2) :=
    incidentArgs_computable support hS
  have hInc : Computable (fun z : U => testIncident (incidentArgs (support z.1) z.2)) :=
    testIncident_computable.comp hArgs
  exact Primrec.and.to_comp.comp hQ hInc

theorem checkValid_computable {A : Type} [Primcodable A] (vr vv : A → Validator)
    (support : A → ℕ → List ℕ) (hr : Computable₂ vr) (hv : Computable₂ vv)
    (hS : Computable₂ support) :
    Computable₂ (fun a => checkValid (vr a) (vv a) (support a)) :=
  sum_computable _ _ (sum_computable _ _ hr (pairValid_computable vr vv support hr hv hS))
    (sum_computable _ _ (sum_computable _ _ hv (unit_rec.to_comp.comp Computable.snd)) hv)

section Exact

variable {X V : Type} [Encodable X] [Encodable V] [DecidableEq V] (D : Layout X V)

local instance incEncodable : Encodable (IncPair D) :=
  inferInstanceAs (Encodable {p : X × V × V //
    p.2.1 ∈ D.support p.1 ∧ p.2.2 ∈ D.support p.1 ∧ p.2.1 ≠ p.2.2})

local instance incCanonical [Canonical X] [Canonical V] : Canonical (IncPair D) :=
  inferInstanceAs (Canonical {p : X × V × V //
    p.2.1 ∈ D.support p.1 ∧ p.2.2 ∈ D.support p.1 ∧ p.2.1 ≠ p.2.2})

theorem checkCanonical [Canonical X] [Canonical V] : Canonical (checkIdx D) := by
  dsimp only [checkIdx, Check, Gen]
  infer_instance

theorem pairValid_spec {vr vv : Validator} (hr : Recognizes vr X) (hv : Recognizes vv V)
    (s : ℕ → List ℕ) (hs : ∀ x v, encode v ∈ s (encode x) ↔ v ∈ D.support x) :
    Recognizes (pairValid vr vv s) (IncPair D) := by
  apply subtype_spec (P := fun p : X × V × V =>
    p.2.1 ∈ D.support p.1 ∧ p.2.2 ∈ D.support p.1 ∧ p.2.1 ≠ p.2.2) (prod_spec hr (prod_spec hv hv))
  rintro ⟨x, v, w⟩
  simp [testIncident, incidentArgs, parts, incident, Nat.unpair_pair, hs, encode_inj, and_assoc]

theorem checkValid_spec {vr vv : Validator} (hr : Recognizes vr X) (hv : Recognizes vv V)
    (s : ℕ → List ℕ) (hs : ∀ x v, encode v ∈ s (encode x) ↔ v ∈ D.support x) :
    Recognizes (checkValid vr vv s) (checkIdx D) :=
  sum_spec (sum_spec hr (pairValid_spec D hr hv s hs))
    (sum_spec (sum_spec hv unit_spec) hv)

end Exact

end Papers.LowTotalDegree.BCSHalting.BaseDynamicChecks
