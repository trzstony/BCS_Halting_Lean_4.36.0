module

public import Papers.LowTotalDegree.ProjectionPCPFoldNativeRows
public import Papers.LowTotalDegree.ProjectionPCPCompactXORRational
import Mathlib.Tactic

/-! A fixed native folded kernel for the literal four-bit column alphabet.
Its common integer denominator cancels only after summing the retained
absolute masses. The lookup preserves each original representative exactly. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFoldNativeKernel

open Finset BCSHalting.ThreePlayerXORFolded BCSHalting.ThreePlayerXORKernel
open BCSHalting.ThreePlayerXORNative ProjectionPCPFoldNativeRows

abbrev Alice (k : ℕ) := Fin k → Fin 4
abbrev Bob (k : ℕ) := Fin k → ZMod 2
abbrev Columns (k : ℕ) := Fin k → Column
abbrev Reps (k : ℕ) := Rep (0 : Alice k) × Rep (0 : Bob k) × Rep (0 : Alice k)

def columnProjection {k : ℕ} (p : Columns k) (a : Alice k) : Bob k :=
  fun i => if p i (a i) then 1 else 0

def columnVectorCode {k : ℕ} (p : Columns k) : List ℕ :=
  List.ofFn (fun i : Fin k => columnCode (p i))

theorem columnVectorCode_injective {k : ℕ} :
    Function.Injective (columnVectorCode (k := k)) := by
  intro p p' h
  have he := List.ofFn_injective h
  exact funext fun i => columnCode_injective (congrFun he i)

def repCode {I : Type} [Fintype I] (anchor : I) (f : Rep anchor) : ℕ :=
  wordCode (List.ofFn (fun i : Fin (Fintype.card I) => f.val ((Fintype.equivFin I).symm i)))

theorem repCode_injective {I : Type} [Fintype I] (anchor : I) :
    Function.Injective (repCode anchor) := by
  intro f g h
  apply Subtype.ext
  have he := List.ofFn_injective (wordCode_injective h)
  funext i
  simpa only [Equiv.symm_apply_apply] using congrFun he ((Fintype.equivFin I) i)

def representativeCodes {k : ℕ} (q : Reps k) : ℕ × ℕ × ℕ :=
  (repCode (0 : Alice k) q.1, repCode (0 : Bob k) q.2.1, repCode (0 : Alice k) q.2.2)

theorem representativeCodes_injective {k : ℕ} :
    Function.Injective (representativeCodes (k := k)) := by
  rintro ⟨f, g, h⟩ ⟨f', g', h'⟩ he
  simp only [representativeCodes, Prod.mk.injEq] at he
  obtain ⟨hf, hg, hh⟩ := he
  exact Prod.ext (repCode_injective _ hf)
    (Prod.ext (repCode_injective _ hg) (repCode_injective _ hh))

structure FixedKernel (k : ℕ) (r : ℚ) where
  denominator : ℕ
  denominator_pos : 0 < denominator
  numerator : Columns k → Reps k → ℤ
  exact_mass : ∀ p q, (numerator p q : ℚ) / denominator =
    rationalConditionalMass (columnProjection p) (0 : Alice k) (0 : Bob k) r ((), q)

theorem fixedKernel_exists (k : ℕ) (r : ℚ) : Nonempty (FixedKernel k r) := by
  classical
  obtain ⟨D, hD, K, hK⟩ := conditional_kernel_integer (0 : Alice k) (0 : Bob k) r
  refine ⟨⟨D, hD, fun p q => K (columnProjection p) ((), q), ?_⟩⟩
  intro p q
  exact Rat.cast_injective (α := ℝ) (by
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, hK, rationalConditionalMass_exact])

def kernelEntry {k : ℕ} {r : ℚ} (K : FixedKernel k r) (a : Columns k × Reps k) :
    KernelRow :=
  (columnVectorCode a.1, representativeCodes a.2, K.numerator a.1 a.2)

def kernelRows {k : ℕ} {r : ℚ} (K : FixedKernel k r) : List KernelRow :=
  (univ : Finset (Columns k × Reps k)).toList.map (kernelEntry K)

private theorem sumMapFilter {α M : Type} [AddMonoid M] (f : α → M)
    (test : α → Bool) (l : List α) :
    ((l.filter test).map f).sum = (l.map (fun a => if test a then f a else 0)).sum := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      cases h : test a <;> simp [h, ih]

theorem sum_kernelRows_forCode {k : ℕ} {r : ℚ} (K : FixedKernel k r)
    (p : Columns k) {M : Type} [AddCommMonoid M] (score : KernelRow → M) :
    (((kernelRows K).filter (fun row => decide (columnVectorCode p = row.1))).map score).sum =
      ∑ q : Reps k, score (kernelEntry K (p,q)) := by
  classical
  rw [sumMapFilter]
  simp only [kernelRows, List.map_map, Function.comp_apply, kernelEntry, decide_eq_true_eq,
    Finset.sum_map_toList, Fintype.sum_prod_type]
  simp only [columnVectorCode_injective.eq_iff]
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ h
    simp [Ne.symm h]
  · simp

/-- The literal fixed-table native backend, with no kernel or repetition
parameter read from the input projection table. -/
def compile {k : ℕ} {r : ℚ} (K : FixedKernel k r) (p : List Row) : NormalizedWire :=
  foldWire k (kernelRows K) p

theorem compile_polytime {k : ℕ} {r : ℚ} (K : FixedKernel k r) :
    Turing.MultiTapeTM.ComputableInPolyTime (compile K)
      (Turing.MultiTapeTM.encList rowEncoding) nativeOutputEncoding :=
  foldWire_polytime k (kernelRows K)

end Papers.LowTotalDegree.ProjectionPCPFoldNativeKernel
