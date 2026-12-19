module

public import Papers.LowTotalDegree.ProjectionPCPFoldNativeKernel
import Mathlib.Tactic

/-! Interpretation of the folded native wire as an exact rational score.
No positivity of the retained mass is needed for the equality; when all
signed coefficients vanish, both normalized scores are zero. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFoldNativeScore

open Finset BCSHalting.ThreePlayerXORNative BCSHalting.ThreePlayerXORKernel
open ProjectionPCPFoldNativeRows ProjectionPCPFoldNativeKernel

def rowColumns (k : ℕ) (t : List Row) : Columns k :=
  fun i j => (t[i.val]?.map (fun row => row.2.2.1 j)).getD false

private theorem rowColumns_code {k : ℕ} {t : List Row} (ht : t.length = k) :
    columnVectorCode (rowColumns k t) = t.map (fun row => columnCode row.2.2.1) := by
  apply List.ext_getElem
  · simp [columnVectorCode, ht]
  · intro i hi₁ hi₂
    have hi : i < t.length := by simpa only [List.length_map] using hi₂
    simp only [columnVectorCode, List.getElem_ofFn, List.getElem_map]
    apply congrArg columnCode
    funext j
    change (t[i]?.map (fun row => row.2.2.1 j)).getD false = _
    rw [List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]

def tupleNumerator (t : List Row) : ℤ := (t.map (fun row => (row.2.2.2 : ℤ))).prod

def foldedQuestions {k : ℕ} (t : List Row) (q : Reps k) : Questions :=
  ((t.map (fun row => wordCode row.1), repCode (0 : Alice k) q.1),
    (t.map (fun row => wordCode row.2.1), repCode (0 : Bob k) q.2.1),
    (t.map (fun row => wordCode row.1), repCode (0 : Alice k) q.2.2))

private theorem emit_exact {k : ℕ} {r : ℚ} (K : FixedKernel k r) (t : List Row)
    (p : Columns k) (q : Reps k) :
    emit (t.map encodeRow) (kernelEntry K (p,q)) =
      (foldedQuestions t q, tupleNumerator t * K.numerator p q) := by
  simp only [emit, kernelEntry, foldedQuestions, representativeCodes, tupleNumerator, List.map_map]
  rfl

private theorem tuples_map {α β : Type} (f : α → β) (l : List α) (k : ℕ) :
    tuples (l.map f) k = (tuples l k).map (List.map f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [tuples, ih, List.flatMap_map, List.map_flatMap, List.map_map]
      rfl

private theorem sum_map_flatMap {α β M : Type} [AddMonoid M] (l : List α)
    (g : α → List β) (f : β → M) :
    ((l.flatMap g).map f).sum = (l.map (fun a => ((g a).map f).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons, ih]

theorem sum_repeatRows {k : ℕ} {r : ℚ} (K : FixedKernel k r) (p : List Row)
    {M : Type} [AddCommMonoid M] (f : SignedRow → M) :
    ((repeatRows k (kernelRows K) (p.map encodeRow)).map f).sum =
      ((tuples p k).map (fun t =>
        ∑ q : Reps k, f (foldedQuestions t q, tupleNumerator t * K.numerator (rowColumns k t) q)
      )).sum := by
  classical
  unfold repeatRows
  rw [tuples_map, sum_map_flatMap, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  have hlen := ((mem_tuples_iff p k t).mp ht).1
  have hc : ((t.map encodeRow).map fun a => a.2.2.1) = columnVectorCode (rowColumns k t) := by
    rw [rowColumns_code hlen, List.map_map]
    rfl
  simp only [Function.comp_apply, hc, List.map_map]
  rw [sum_kernelRows_forCode]
  simp only [Function.comp_apply, emit_exact]

def unnormalizedRational {k : ℕ} (r : ℚ) (D : ℕ) (t : List Row) (q : Reps k) : ℚ :=
  ((tupleNumerator t : ℚ) / (D : ℚ) ^ k) *
    rationalConditionalMass (columnProjection (rowColumns k t)) (0 : Alice k) (0 : Bob k) r ((), q)

def rationalScore (k : ℕ) (r : ℚ) (D : ℕ) (p : List Row) (corr : Questions → ℚ) : ℚ :=
  ((tuples p k).map (fun t =>
    ∑ q : Reps k, unnormalizedRational r D t q * corr (foldedQuestions t q))).sum /
    ((tuples p k).map (fun t => ∑ q : Reps k, |unnormalizedRational r D t q|)).sum

def nativeScore (w : NormalizedWire) (corr : Questions → ℚ) : ℚ :=
  (w.1.map (fun s => (s.2 : ℚ) * corr s.1)).sum / w.2

private theorem sum_nonzero {M : Type} [AddMonoid M] (rows : List SignedRow)
    (f : SignedRow → M) (hz : ∀ qs, f (qs, 0) = 0) :
    ((rows.filter (fun row => !(decide (row.2 = 0)))).map f).sum = (rows.map f).sum := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
      rcases row with ⟨q, n⟩
      by_cases h : n = 0
      · subst n
        simp [hz, ih]
      · simp [h, ih]

private theorem sum_map_div {α : Type} (l : List α) (f : α → ℚ) (D : ℚ) :
    (l.map (fun a => f a / D)).sum = (l.map f).sum / D := by
  induction l with
  | nil => simp
  | cons a as ih => simp [ih, add_div]

private theorem scaled_entry {k : ℕ} {r : ℚ} (K : FixedKernel k r)
    (D : ℕ) (t : List Row) (q : Reps k) :
    ((tupleNumerator t * K.numerator (rowColumns k t) q : ℤ) : ℚ) /
        ((D : ℚ) ^ k * K.denominator) = unnormalizedRational r D t q := by
  rw [Int.cast_mul, unnormalizedRational, ← K.exact_mass]
  exact (div_mul_div_comm ..).symm

theorem compile_score_exact {k : ℕ} {r : ℚ} (K : FixedKernel k r)
    (D : ℕ) (hD : 0 < D) (p : List Row) (corr : Questions → ℚ) :
    nativeScore (compile K p) corr = rationalScore k r D p corr := by
  let Δ : ℚ := (D : ℚ) ^ k * K.denominator
  have hΔ : 0 < Δ :=
    mul_pos (pow_pos (by exact_mod_cast hD) k) (by exact_mod_cast K.denominator_pos)
  have hnum :
      ((repeatRows k (kernelRows K) (p.map encodeRow)).map
        (fun s => (s.2 : ℚ) * corr s.1)).sum / Δ =
        ((tuples p k).map (fun t =>
          ∑ q : Reps k, unnormalizedRational r D t q * corr (foldedQuestions t q))).sum := by
    rw [← sum_map_div, sum_repeatRows]
    apply congrArg List.sum
    apply congrArg (List.map · (tuples p k))
    funext t
    apply sum_congr rfl
    intro q _
    rw [mul_div_right_comm, ← scaled_entry K D t q]
  have habs :
      ((repeatRows k (kernelRows K) (p.map encodeRow)).map (fun s => |(s.2 : ℚ)|)).sum / Δ =
        ((tuples p k).map (fun t => ∑ q : Reps k, |unnormalizedRational r D t q|)).sum := by
    rw [← sum_map_div, sum_repeatRows]
    apply congrArg List.sum
    apply congrArg (List.map · (tuples p k))
    funext t
    apply sum_congr rfl
    intro q _
    rw [← scaled_entry K D t q, abs_div, abs_of_pos hΔ]
  unfold nativeScore compile foldWire normalizedWire rationalScore
  dsimp only
  rw [Nat.cast_list_sum]
  simp only [List.map_map]
  have hcast : (Nat.cast ∘ Int.natAbs ∘ Prod.snd : SignedRow → ℚ) =
      fun s => |(s.2 : ℚ)| := funext fun s => (Nat.cast_natAbs s.2).trans Int.cast_abs
  rw [hcast]
  rw [sum_nonzero _ _ (by intro q; simp), sum_nonzero _ _ (by intro q; simp)]
  rw [← hnum, ← habs, div_div_div_cancel_right₀ hΔ.ne']

end Papers.LowTotalDegree.ProjectionPCPFoldNativeScore
