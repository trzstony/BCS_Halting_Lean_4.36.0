module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitDraw
public import Papers.LowTotalDegree.ProjectionPCPFieldBitLinePacking
public import Papers.LowTotalDegree.ProjectionPCPFieldBitCurvePacking
import Mathlib.Tactic

/-! Compact, injective names for the actual sampled field questions.
Private check labels and sampled parameters are not attached to a
visible question unless already present in the original question. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitNamePacking

open Polynomial ProjectionPCPFieldSampler ProjectionPCPFieldBitDraw
open ProjectionPCPFieldBitLinePacking ProjectionPCPFieldBitCurvePacking

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m ℓ q s : ℕ}

abbrev LineCode (q n : ℕ) := Fin (q ^ n) × Fin (q ^ n)

abbrev JobCode (F : Type) (m ℓ q : ℕ) :=
  LineCode q m ⊕ (Fin ℓ × (Fin m → F))

abbrev AC (F : Type) (m ℓ q s : ℕ) :=
  (JobCode F m ℓ q × LineCode q s) ⊕ (JobCode F m ℓ q × F × CurveCode F s)

abbrev BC (F : Type) (m ℓ q s : ℕ) :=
  (JobCode F m ℓ q × (Fin s → F)) ⊕ (Fin m → F)

abbrev NameCode (F : Type) (m ℓ q s : ℕ) := AC F m ℓ q s ⊕ BC F m ℓ q s

variable (e : F ≃ Fin q)

def jobCode : Job F m ℓ → JobCode F m ℓ q
  | .inl l => .inl (lineCode e l)
  | .inr p => .inr p

def decodeJob : JobCode F m ℓ q → Option (Job F m ℓ)
  | .inl c => (decodeLineCode e c).map Sum.inl
  | .inr p => some (.inr p)

theorem decode_jobCode (j : Job F m ℓ) : decodeJob e (jobCode e j) = some j := by
  cases j <;> simp [decodeJob, jobCode, decode_lineCode]

def nameCode : Name F m ℓ s → NameCode F m ℓ q s
  | .inl (.inl (j, l)) => .inl (.inl (jobCode e j, lineCode e l))
  | .inl (.inr (j, t, r)) => .inl (.inr (jobCode e j, t, curveCode r))
  | .inr (.inl (j, z)) => .inr (.inl (jobCode e j, z))
  | .inr (.inr z) => .inr (.inr z)

def decodeName : NameCode F m ℓ q s → Option (Name F m ℓ s)
  | .inl (.inl (j, l)) => do
    let j' ← decodeJob e j
    let l' ← decodeLineCode e l
    pure (.inl (.inl (j', l')))
  | .inl (.inr (j, t, r)) => do
    let j' ← decodeJob e j
    pure (.inl (.inr (j', t, decodeCurveCode r)))
  | .inr (.inl (j, z)) => do
    let j' ← decodeJob e j
    pure (.inr (.inl (j', z)))
  | .inr (.inr z) => some (.inr (.inr z))

def packable : Name F m ℓ s → Prop
  | .inl (.inr (_, _, r)) => ∀ i, (r i).natDegree ≤ 4
  | _ => True

theorem decode_nameCode (i : Name F m ℓ s) (hi : packable i) :
    decodeName e (nameCode e i) = some i := by
  rcases i with (_ | ⟨j, t, r⟩) | (_ | _)
  · simp [nameCode, decodeName, decode_jobCode, decode_lineCode]
  · have he := decode_curveCode r hi
    simp only [nameCode, decodeName, decode_jobCode, Pure.pure, he]
    rfl
  · simp [nameCode, decodeName, decode_jobCode]
  · rfl

theorem nameCode_inj (i j : Name F m ℓ s) (hi : packable i) (hj : packable j)
    (h : nameCode e i = nameCode e j) : i = j := by
  have he := congrArg (decodeName e) h
  rwa [decode_nameCode e i hi, decode_nameCode e j hj, Option.some.injEq] at he

theorem sampled_left_packable (C : Config F m ℓ q) (r : Draw F m ℓ s) : packable (left C r) := by
  cases r
  · trivial
  · exact innerCurve_degree C _ _ _
  · exact innerCurve_degree C _ _ _

theorem sampled_right_packable (C : Config F m ℓ q) (r : Draw F m ℓ s) : packable (right C r) := by
  cases r <;> trivial

end Papers.LowTotalDegree.ProjectionPCPFieldBitNamePacking

