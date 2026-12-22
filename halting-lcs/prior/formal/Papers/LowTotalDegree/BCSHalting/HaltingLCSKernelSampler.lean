module

public import Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelCurveLegal
public import Papers.LowTotalDegree.BCSHalting.HaltingLCSCodeViewModel
import Mathlib.Tactic

/-! Ordered slots and exact branch masses for the single-layer kernel-code
test. The partial-identity and input-location maps below are specified
independently of the sampled noise. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelSampler

open Finset CVY CVY.Weighted HaltingLCSCodeView
open HaltingLCSKernelCurveCorrection (Slot legalCurve legalLink)
open scoped BigOperators

variable {F B I J : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype B]
  [Nonempty B] [Fintype I] [Fintype J] [Nonempty J] [Algebra Bit F]
  {n m p : ℕ}

abbrev Pt (F : Type) (m : ℕ) := Fin m → F
abbrev Line (F : Type) [Field F] [Fintype F] [DecidableEq F] (m : ℕ) :=
  { l : Finset (Pt F m) // l ∈ EndToEnd.lines }

abbrev Query (F J : Type) [Field F] [Fintype F] [DecidableEq F] (m n : ℕ) :=
  Line F m ⊕ (J × Pt F m) ⊕ (Fin n × Pt F m)

/-- The third branch samples the input from the original law, not
uniformly, and uses a fresh independent noise vector. -/
def law (hm : 1 ≤ m) (μ : PMF (Fin n)) : PMF (Query F J m n) :=
  letI : Nonempty (Line F m) := (EndToEnd.lines_nonempty (F := F) hm).to_subtype
  (bitUniform (Fin 3)).bind fun branch =>
    if branch = 0 then (bitUniform (Line F m)).map Sum.inl
    else if branch = 1 then
      (bitUniform J).bind fun j =>
        (bitUniform (Pt F m)).map fun w => Sum.inr (Sum.inl (j,w))
    else μ.bind fun j =>
      (bitUniform (Pt F m)).map fun w => Sum.inr (Sum.inr (j,w))

omit [Algebra Bit F] in
theorem law_exact (hm : 1 ≤ m) (μ : PMF (Fin n)) (f : Query F J m n → ℝ) :
    bitRealExpect (law hm μ) f =
      ((𝔼 l : Line F m, f (.inl l)) +
        (𝔼 j : J, 𝔼 w : Pt F m, f (.inr (.inl (j,w)))) +
        bitRealExpect μ (fun j => 𝔼 w : Pt F m, f (.inr (.inr (j,w))))) / 3 := by
  rw [law, bitRealExpect_bind, bitRealExpect_uniform, Fintype.expect_eq_sum_div_card]
  rw [Fin.sum_univ_three]
  norm_num [bitRealExpect_map, bitRealExpect_bind, bitRealExpect_uniform, Function.comp_def]

omit [Algebra Bit F] in
theorem lineMean_eq_incidentMean (f : Finset (Pt F m) → Pt F m → ℝ) :
    (𝔼 l : Line F m, 𝔼 z : l.val, f l.val z.val) =
      HaltingLCSKernelLineCorrection.incidentMean (EndToEnd.lineLaw (F := F) (m := m)) f := by
  classical
  let L := EndToEnd.lines (F := F) (m := m)
  let g (l : Finset (Pt F m)) := (∑ z ∈ l, f l z) / l.card
  have hg (l : Line F m) : (𝔼 z : l.val, f l.val z.val) = g l.val := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_coe, Finset.univ_eq_attach]
    unfold g
    rw [Finset.sum_attach]
  rw [show (𝔼 l : Line F m, 𝔼 z : l.val, f l.val z.val) =
    (𝔼 l : Line F m, g l.val) by exact expect_congr rfl (fun l _ => hg l)]
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_coe, Finset.univ_eq_attach,
    Finset.sum_attach, HaltingLCSKernelLineCorrection.incidentMean_sections]
  change (∑ l ∈ L, g l) / L.card = ∑ l, EndToEnd.lineLaw l * g l
  calc
    _ = ∑ l ∈ L, (1 / L.card : ℝ) * g l := by
      rw [← mul_sum]
      ring
    _ = _ := by
      have eq : ∑ l ∈ L, (1 / L.card : ℝ) * g l =
          ∑ l, (if l ∈ L then (1 / L.card : ℝ) * g l else 0) := by
        rw [← Finset.sum_filter]
        exact sum_congr (by ext l; simp) fun _ _ => rfl
      rw [eq]
      refine sum_congr rfl fun l _ => ?_
      by_cases h : l ∈ L
      · simp [EndToEnd.lineLaw, h, L]
      · have h' : l ∉ EndToEnd.lines (F := F) (m := m) := h
        simp [EndToEnd.lineLaw, h, h']

/-- A row of field symbols on a line is given by univariate
degree-bounded polynomial evaluation in any parametrization. -/
def lineLegal {d : ℕ} (q : Line F m) (coord : q.val → F)
    (enc : B → F →ₗ[Bit] Bit) : Submodule Bit (q.val × B → Bit) :=
  (HaltingLCSKernelCurveCorrection.bounded (F := F) d).map
    (LinearMap.pi fun s =>
      (enc s.2).comp ((Polynomial.leval (coord s.1)).restrictScalars Bit))

def Slots (nodes : Fin p → F) (linkNode : Fin 1 → F) : Query F J m n → Type
  | .inl l => l.val × B
  | .inr (.inl _) => Slot (B := B) nodes
  | .inr (.inr _) => Slot (B := B) linkNode ⊕ Slot (B := B) linkNode

noncomputable instance (nodes : Fin p → F) (linkNode : Fin 1 → F)
    (q : Query F J m n) : Fintype (Slots (B := B) nodes linkNode q) := by
  rcases q with l | ⟨j,w⟩ | ⟨j,w⟩ <;> unfold Slots <;> infer_instance

/-- The proof halves read the literal punctured table positions. The link
input half repeats one bit exactly as many times as the proof half. -/
def slotIndex (nodes : Fin p → F) (points : J → Fin p → Pt F m)
    (linkNode : Fin 1 → F) (location : Fin n → Pt F m) (q : Query F J m n) :
    Slots (B := B) nodes linkNode q → Fin n ⊕ (Pt F m × B) :=
  match q with
  | .inl _ => fun b => .inr (b.1.val, b.2)
  | .inr (.inl (j,w)) => fun b =>
      .inr (ProjectionPCPCurves.point nodes (points j) w b.1.val, b.2)
  | .inr (.inr (j,w)) => Sum.elim
      (fun b => .inr (ProjectionPCPCurves.point linkNode (fun _ => location j) w b.1.val, b.2))
      (fun _ => .inl j)

def legal (nodes : Fin p → F) (checks : J → Submodule Bit (Fin p → F))
    (linkNode : Fin 1 → F) (d : ℕ) (enc : B → F →ₗ[Bit] Bit)
    (lambda : F →ₗ[Bit] Bit) (coord : (q : Line F m) → q.val → F)
    (q : Query F J m n) : Submodule Bit (Slots (B := B) nodes linkNode q → Bit) :=
  match q with
  | .inl l => lineLegal (d := d) l (coord l) enc
  | .inr (.inl (j,_)) => legalCurve nodes enc (d * p) (checks j)
  | .inr (.inr _) => legalLink linkNode enc lambda (linkNode 0) d

/-- Fin-indexed interface to the weighted quantum correction. Each slot
is reindexed by an equivalence, so repetitions in bit names cannot collapse. -/
def asViews (nodes : Fin p → F) (points : J → Fin p → Pt F m)
    (checks : J → Submodule Bit (Fin p → F))
    (linkNode : Fin 1 → F) (location : Fin n → Pt F m) (d : ℕ)
    (enc : B → F →ₗ[Bit] Bit) (lambda : F →ₗ[Bit] Bit)
    (coord : (q : Line F m) → q.val → F)
    (pos : ∀ q : Query F J m n, Nonempty (Slots (B := B) nodes linkNode q)) :
    Views (Fintype.card (Fin n ⊕ (Pt F m × B))) (Query F J m n) where
  width q := Fintype.card (Slots (B := B) nodes linkNode q)
  positive q := @Fintype.card_pos _ _ (pos q)
  index q i :=
    Fintype.equivFin _ (slotIndex nodes points linkNode location q ((Fintype.equivFin _).symm i))
  legal q := (legal nodes checks linkNode d enc lambda coord q).comap
    (LinearMap.pi fun s => LinearMap.proj (Fintype.equivFin _ s))

section PartialLocations

variable {A : Type} [Fintype A]

/-- Prescribed node occurrences, not a set of table points: even
coincident evaluations remain independent positions in the list. -/
abbrev PartialSlot (A : Type) (m : ℕ) :=
  Unit ⊕ (Fin (m + 1) ⊕ (Fin m × A))

abbrev Residual (m : ℕ) := Unit ⊕ (Unit ⊕ Fin m)

def tagged (tag : F) (i j : Pt F m) : Pt F ((m+m)+1) :=
  Fin.cons tag (Fin.addCases i j)

/-- The requested positions are X(j), all P_t(i,j), and the m grid
families P_t(i,j[t ← a]) for t from zero to m-1. -/
def partialPoints (e : A → F) (gammaX : F) (gamma : Fin (m + 1) → F)
    (i j : Pt F m) : PartialSlot A m → Pt F ((m+m)+1)
  | .inl _ => tagged gammaX 0 j
  | .inr (.inl t) => tagged (gamma t) i j
  | .inr (.inr (t,a)) => tagged (gamma t.castSucc) i (Function.update j t (e a))

def residualMap (coef : F) : (PartialSlot A m → F) →ₗ[F] (Residual m → F) :=
  LinearMap.pi fun r =>
    match r with
    | .inl _ => LinearMap.proj (.inr (.inl 0)) - coef • LinearMap.proj (.inl ())
    | .inr (.inl _) => LinearMap.proj (.inr (.inl (Fin.last m)))
    | .inr (.inr t) => LinearMap.proj (.inr (.inl t.succ)) -
        ∑ a : A, LinearMap.proj (.inr (.inr (t,a)))

def partialSpace (coef : F) : Submodule Bit (PartialSlot A m → F) :=
  (residualMap coef).ker.restrictScalars Bit

omit [Fintype F] [DecidableEq F] in
theorem partialSpace_iff (coef : F) (v : PartialSlot A m → F) :
    v ∈ partialSpace coef ↔
      v (.inr (.inl 0)) = coef * v (.inl ()) ∧
      v (.inr (.inl (Fin.last m))) = 0 ∧
      ∀ t : Fin m, v (.inr (.inl t.succ)) = ∑ a : A, v (.inr (.inr (t,a))) := by
  change residualMap coef v = 0 ↔ _
  rw [funext_iff]
  constructor
  · intro h
    refine ⟨?_, ?_, fun t => ?_⟩
    · simpa [residualMap, sub_eq_zero] using h (.inl ())
    · simpa [residualMap] using h (.inr (.inl ()))
    · simpa [residualMap, sub_eq_zero] using h (.inr (.inr t))
  · rintro ⟨h0, hm, ht⟩ (u | u | t)
    · simpa [residualMap, sub_eq_zero] using h0
    · simpa [residualMap] using hm
    · simpa [residualMap, sub_eq_zero] using ht t

end PartialLocations

end Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelSampler
