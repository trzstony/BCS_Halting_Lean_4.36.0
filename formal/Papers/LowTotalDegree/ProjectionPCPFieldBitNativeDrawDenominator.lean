module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitTicketDenominators
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import Mathlib.Tactic

/-! Exact positive denominators for compact field draws, in terms of the
six native support counts. Branch and job tags preserve all mixtures. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitNativeDrawDenominator

open Turing.MultiTapeTM Finset ProjectionPCPFieldSampler ProjectionPCPFieldBitDraw
open ProjectionPCPFieldBitTicketDenominators ProjectionPCPCurves ProjectionPCPFieldBitDrawMass
open BCSHalting LocalVerifierSampler

abbrev Counts := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
abbrev Input := Counts × Bool

def countEncoding : Counts ↪ List Bool :=
  encPair encNat (encPair encNat (encPair encNat (encPair encNat (encPair encNat encNat))))

def inputEncoding : Input ↪ List Bool := encPair countEncoding encBool

def jobDen (p : Input) : ℕ := if p.2 then 2 * p.1.2.1 * p.1.2.2.1 else 2 * p.1.1
def outerCount (p : Input) : ℕ := p.1.2.2.2.1 - if p.2 then 3 else 0
def innerCount' (p : Input) : ℕ := p.1.2.2.2.1 - if p.2 then 4 else 1

def lineDen (p : Input) : ℕ := 3 * jobDen p * p.1.2.2.2.2.1 * p.1.2.2.2.1
def outerDen (p : Input) : ℕ := 3 * jobDen p * outerCount p * p.1.2.2.2.2.2
def innerDen (p : Input) : ℕ := outerDen p * innerCount' p

def onKind (p : Input × Fin 3) : ℕ :=
  if p.2 = 0 then lineDen p.1 else if p.2 = 1 then innerDen p.1 else outerDen p.1

theorem jobDen_polytime : ComputableInPolyTime jobDen inputEncoding encNat := by
  have h₀ : ComputableInPolyTime (fun p : Input => p.1.1) inputEncoding encNat := by
    unfold inputEncoding countEncoding
    fun_prop
  have h₁ : ComputableInPolyTime (fun p : Input => p.1.2.1) inputEncoding encNat := by
    unfold inputEncoding countEncoding
    fun_prop
  have h₂ : ComputableInPolyTime (fun p : Input => p.1.2.2.1) inputEncoding encNat := by
    unfold inputEncoding countEncoding
    fun_prop
  have hc : ComputableInPolyTime (fun _ : Input => 2) inputEncoding encNat := .const 2
  exact (ComputableInPolyTime.snd _ _).ite
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.binary_mul' hc h₁) h₂)
    (ComputableInPolyTime.binary_mul' hc h₀)

theorem outerCount_polytime : ComputableInPolyTime outerCount inputEncoding encNat := by
  have h₀ : ComputableInPolyTime (fun p : Input => p.1.2.2.2.1) inputEncoding encNat := by
    unfold inputEncoding countEncoding
    fun_prop
  exact ComputableInPolyTime.binary_sub' h₀
    ((ComputableInPolyTime.snd _ _).ite (.const 3) (.const 0))

theorem innerCount_polytime : ComputableInPolyTime innerCount' inputEncoding encNat := by
  have h₀ : ComputableInPolyTime (fun p : Input => p.1.2.2.2.1) inputEncoding encNat := by
    unfold inputEncoding countEncoding
    fun_prop
  exact ComputableInPolyTime.binary_sub' h₀
    ((ComputableInPolyTime.snd _ _).ite (.const 4) (.const 1))

theorem lineDen_polytime : ComputableInPolyTime lineDen inputEncoding encNat := by
  have hl : ComputableInPolyTime (fun p : Input => p.1.2.2.2.2.1) inputEncoding encNat := by
    unfold inputEncoding countEncoding
    fun_prop
  have ht : ComputableInPolyTime (fun p : Input => p.1.2.2.2.1) inputEncoding encNat := by
    unfold inputEncoding countEncoding
    fun_prop
  exact ComputableInPolyTime.binary_mul'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.binary_mul' (.const 3)
      jobDen_polytime) hl) ht

theorem outerDen_polytime : ComputableInPolyTime outerDen inputEncoding encNat := by
  have hw : ComputableInPolyTime (fun p : Input => p.1.2.2.2.2.2) inputEncoding encNat := by
    unfold inputEncoding countEncoding
    fun_prop
  exact ComputableInPolyTime.binary_mul'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.binary_mul' (.const 3)
      jobDen_polytime) outerCount_polytime) hw

theorem innerDen_polytime : ComputableInPolyTime innerDen inputEncoding encNat :=
  ComputableInPolyTime.binary_mul' outerDen_polytime innerCount_polytime

theorem onKind_polytime :
    ComputableInPolyTime onKind (encPair inputEncoding (encFinEnum (Fin 3))) encNat := by
  have h₀ := ComputableInPolyTime.of_finite (encIn := encFinEnum (Fin 3)) (encOut := encBool)
    (fun k => decide (k = 0))
  have h₁ := ComputableInPolyTime.of_finite (encIn := encFinEnum (Fin 3)) (encOut := encBool)
    (fun k => decide (k = 1))
  let hp := ComputableInPolyTime.fst inputEncoding (encFinEnum (Fin 3))
  have ha := lineDen_polytime.comp hp
  have hb := innerDen_polytime.comp hp
  have hc := outerDen_polytime.comp hp
  have ht := (h₀.comp (ComputableInPolyTime.snd inputEncoding (encFinEnum (Fin 3)))).ite ha
    ((h₁.comp (ComputableInPolyTime.snd inputEncoding (encFinEnum (Fin 3)))).ite hb hc)
  exact ht.of_enc_eq (fun p => by simp [onKind])

section Exact

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m ℓ q s : ℕ}

def actualCounts (_ : Config F m ℓ q) (s : ℕ) : Counts :=
  (Fintype.card (Line F m), ℓ, Fintype.card (Fin m → F), Fintype.card F,
    Fintype.card (Line F s), Fintype.card (Fin s → F))

def isClause : Job F m ℓ → Bool
  | .inl _ => false
  | .inr _ => true

def kind : Draw F m ℓ s → Fin 3
  | .line _ _ _ => 0
  | .inner _ _ _ _ => 1
  | .outer _ _ _ => 2

def job : Draw F m ℓ s → Job F m ℓ
  | .line j _ _ | .inner j _ _ _ | .outer j _ _ => j

variable (C : Config F m ℓ q)

theorem jobDen_exact (j : Job F m ℓ) :
    jobDen (actualCounts C s, isClause j) = jobDenominator j := by
  cases j <;> rfl

theorem outerCount_exact (j : Job F m ℓ) (t : F) (ht : t ∈ outerParameters C j) :
    outerCount (actualCounts C s, isClause j) = uniformDenominator (outerParameters C j) t := by
  rw [uniformDenominator, ite_eq_left ht]
  cases j
  · simp [outerCount, actualCounts, isClause, outerParameters]
  · simp [outerCount, actualCounts, isClause, outerParameters,
      card_outside C.outerNodes C.outerInjective]

theorem innerCount_exact (j : Job F m ℓ) (t : F) (ht : t ∈ innerAllowed C j) :
    innerCount' (actualCounts C s, isClause j) = uniformDenominator (innerAllowed C j) t := by
  rw [uniformDenominator, ite_eq_left ht, innerAllowed,
    card_outside _ (innerParameters_injective C j)]
  cases j <;> rfl

def allowed : Draw F m ℓ s → Prop
  | .line _ _ _ => True
  | .inner j t _ u => t ∈ outerParameters C j ∧ u ∈ innerAllowed C j
  | .outer j t _ => t ∈ outerParameters C j

theorem positiveDraw_allowed (r : Draw F m ℓ s) (hr : 0 < drawMass C r) : allowed C r := by
  cases r with
  | line => trivial
  | inner j t w u =>
    constructor
    · by_contra ht
      simp [drawMass, uniformMass, ht] at hr
    · by_contra hu
      simp [drawMass, uniformMass, hu] at hr
  | outer j t w =>
    change t ∈ outerParameters C j
    by_contra ht
    simp [drawMass, uniformMass, ht] at hr

theorem onKind_exact (r : Draw F m ℓ s) (hr : allowed C r) :
    onKind ((actualCounts C s, isClause (job r)), kind r) = drawDenominator C r := by
  cases r with
  | line j l t =>
    simp only [onKind, kind, job, ↓reduceIte, lineDen, drawDenominator]
    rw [jobDen_exact C (s := s) j]
    simp [actualCounts, uniformDenominator]
  | inner j t w u =>
    obtain ⟨ht, hu⟩ := hr
    simp only [onKind, kind, job, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte, innerDen,
      outerDen, drawDenominator]
    rw [jobDen_exact C (s := s) j, outerCount_exact C (s := s) j t ht,
      innerCount_exact C (s := s) j u hu]
    simp [actualCounts, uniformDenominator]
  | outer j t w =>
    change t ∈ outerParameters C j at hr
    simp only [onKind, kind, job, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide,
      ↓reduceIte, outerDen, drawDenominator]
    rw [jobDen_exact C (s := s) j, outerCount_exact C (s := s) j t hr]
    simp [actualCounts, uniformDenominator]

end Exact

end Papers.LowTotalDegree.ProjectionPCPFieldBitNativeDrawDenominator
