module

public import Papers.LowTotalDegree.ProjectionPCPCompactNativeModel
public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeDrawLayout
public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeDrawMembership
public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeDrawCodec
public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeLiveDraw
public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeAmbientSupport
public import Papers.LowTotalDegree.ProjectionPCPNativeDrawAgreement
public import Papers.LowTotalDegree.ProjectionPCPNativeDrawCutoffs
public import Papers.LowTotalDegree.ProjectionPCPNativeAmbientAgreement
import Mathlib.Tactic

/-! The raw native draw list enumerates exactly the positive mathematical
field draws, once each and with all private coordinates retained. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPCompactNativeDrawExact

open Finset Polynomial Cslib.Logic.PL BCSHalting LocalVerifierSampler Papers.LowTotalDegree.Tuple
open CanonicalVerifierLines
open ProjectionPCPShortTables ProjectionPCPFieldSampler ProjectionPCPFieldBitDraw
open ProjectionPCPFieldBitDrawMass ProjectionPCPCurves
open ProjectionPCPCompactGame ProjectionPCPCompactCNF ProjectionPCPCompactNativeModel
open ProjectionPCPChosenParameters ProjectionPCPFieldBitChosenField
open ProjectionPCPFieldBitNativeCodec ProjectionPCPFieldBitNativeFieldLabel
open ProjectionPCPFieldBitNativeFieldOrder ProjectionPCPFieldBitNativeModulus
open ProjectionPCPFieldBitNativeDrawLayout ProjectionPCPFieldBitNativeDrawSupport
open ProjectionPCPFieldBitNativeDrawMembership ProjectionPCPFieldBitNativeDrawCodec
open ProjectionPCPFieldBitNativeNameCodec ProjectionPCPFieldBitNativeDrawDenominator
open ProjectionPCPFieldBitNativeLiveDraw ProjectionPCPFieldBitNativeAmbient
open ProjectionPCPFieldBitNativeAmbientSupport ProjectionPCPFieldBitNativeLines
open ProjectionPCPNativeDrawAgreement ProjectionPCPNativeDrawCutoffs
open ProjectionPCPNativeAmbientAgreement
open ProjectionPCPFieldBitNativeLineCandidateExact

variable (φ : CNF ℕ) (hφ : 0 < φ.length)
  (v : Vector Bit (fieldBits (size φ) + 1))
  (hm : (Modulus v).Monic) (hd : (Modulus v).natDegree = fieldBits (size φ))
  [Fact (Irreducible (Modulus v))]
  (hlead : v.get (Fin.last (fieldBits (size φ))) = 1)

local notation "N" => size φ
local notation "F" => AdjoinRoot (Modulus v)
local notation "E" => ProjectionPCPCompactNativeModel.labels φ v hm hd
local notation "W" => ProjectionPCPCompactNativeModel.word φ v hm hd
local notation "M" => Papers.LowTotalDegree.Tuple.residueBoolWord v
local notation "Ws" => chosenFieldWords N

attribute [local irreducible] chosenFieldWords ambientPoints nativeLines

local instance : Finite F :=
  Finite.of_equiv (Fin (Modulus v).natDegree → Bit)
    (AdjoinRoot.powerBasisAux (Fact.out : Irreducible (Modulus v)).ne_zero).equivFun.symm.toEquiv
local instance : Fintype F := Fintype.ofFinite (α := F)
local instance : DecidableEq F := Classical.decEq _

omit [Fact (Irreducible (Modulus v))] in
include hφ in
theorem field_mem (n : ℕ) (w : Word) :
    w ∈ (Ws).drop n ↔ ∃ t : F, n ≤ (E t).val ∧ W t = w :=
  chosenFieldWords_drop_mem (size_gt_two φ hφ) n v hm hd w

omit [Fact (Irreducible (Modulus v))] in
include hφ hm hd in
theorem field_nodup : (Ws).Nodup := by
  rw [chosenFieldWords_order (size_gt_two φ hφ) v hm hd]
  exact List.nodup_ofFn.mpr ((encodedFieldWord v hm hd).injective.comp
    (fieldLabel v hm hd).symm.injective)

set_option maxHeartbeats 750000 in
-- Normalize only the concrete field coefficient encoding in this identity.
omit [Fact (Irreducible (Modulus v))] in
theorem word_decode (a : Vector Bit (fieldBits N)) :
    W (residueDecode v a) = residueBoolWord a := by
  change residueBoolWord (residueEncode v hm hd (residueDecode v a)) = residueBoolWord a
  rw [residueEncode_decode]

omit [Fact (Irreducible (Modulus v))] in
theorem word_length (a : F) : (W a).length = fieldBits N := List.length_ofFn

omit [Fact (Irreducible (Modulus v))] in
include hφ in
theorem points_mem (b : Bool) (w : PointWire) :
    w ∈ ambientPoints (N, b) ↔ ∃ x : Fin (ambientDim (N, b)) → F, pointWire W x = w :=
  ambient_exact (N, b) (size_gt_two φ hφ) W (residueDecode v)
    (word_decode φ v hm hd) (word_length φ v hm hd) w

include hφ hlead in
theorem lines_mem (b : Bool) (a : LineWire) :
    a ∈ nativeLines ((N, b), M) ↔ ∃ l : Line F (ambientDim (N, b)), lineWire E l = a := by
  exact nativeLines_mem (size_gt_two φ hφ) b v hm hd hlead a

local notation "D" => Draw F (outerDim N) (List.length (formula φ)) (innerDim N)

def layout : LayoutInput := formulaLayout (φ, M)

include hφ hlead in
theorem job_mem (x : JobWire) :
    x ∈ jobs (jobInput (layout φ v)) ↔
      ∃ j : Job F (outerDim N) (List.length (formula φ)), jobWire E W j = x := by
  cases x with
  | inl l =>
    rw [show Sum.inl l ∈ jobs (jobInput (layout φ v)) ↔
        l ∈ nativeLines ((N, false), M) by
      simp [layout, formulaLayout, jobs, jobInput, keyInput, clauseJobs, List.mem_map]]
    rw [lines_mem φ hφ v hm hd hlead false]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨Sum.inl a, rfl⟩
    · rintro ⟨a, ha⟩
      rcases a with a | ⟨j, t⟩
      · exact ⟨a, Sum.inl.inj ha⟩
      · cases ha
  | inr p =>
    obtain ⟨j, a⟩ := p
    rw [show Sum.inr (j, a) ∈ jobs (jobInput (layout φ v)) ↔
        j < φ.length ∧ a ∈ ambientPoints (N, false) by
      simp [layout, formulaLayout, jobs, jobInput, keyInput, clauseJobs, List.mem_map]]
    rw [points_mem φ hφ v hm hd false]
    constructor
    · rintro ⟨hj, ⟨u, rfl⟩⟩
      exact ⟨Sum.inr (⟨j, by simpa only [length_eq] using hj⟩, u), rfl⟩
    · rintro ⟨x, hx⟩
      rcases x with x | ⟨i, u⟩
      · cases hx
      have he := Sum.inr.inj hx
      have hii : i.val = j := congrArg Prod.fst he
      have hil : i.val < φ.length := by simpa only [length_eq] using i.isLt
      exact ⟨hii ▸ hil, u, congrArg Prod.snd he⟩

private theorem outside_equiv {l n : ℕ} (e : F ≃ Fin n) (hl : l ≤ n) (t : F) :
    t ∈ outside (fun i : Fin l => e.symm (Fin.castLEEmb hl i)) ↔ l ≤ (e t).val := by
  rw [mem_outside]
  constructor
  · intro h
    by_contra! ht
    exact h ⟨(e t).val, ht⟩ (by apply e.injective; simp)
  · intro ht i he
    have hval : (e t).val = i.val := by rw [he, Equiv.apply_symm_apply]; rfl
    exact (not_lt_of_ge (hval ▸ ht)) i.isLt

omit [Fact (Irreducible (Modulus v))] in
include hφ in
theorem field_mem_self (n : ℕ) (t : F) :
    W t ∈ (Ws).drop n ↔ n ≤ (E t).val := by
  rw [field_mem φ hφ v hm hd]
  exact ⟨fun ⟨u, hu, he⟩ => (W).injective he ▸ hu, fun h => ⟨t, h, rfl⟩⟩

omit [Fact (Irreducible (Modulus v))] in
include hφ in
theorem points_mem_self (b : Bool) (x : Fin (ambientDim (N, b)) → F) :
    pointWire W x ∈ ambientPoints (N, b) :=
  (points_mem φ hφ v hm hd b _).mpr ⟨x, rfl⟩

include hφ hlead in
theorem lines_mem_self (b : Bool) (x : Line F (ambientDim (N, b))) :
    lineWire E x ∈ nativeLines ((N, b), M) :=
  (lines_mem φ hφ v hm hd hlead b _).mpr ⟨x, rfl⟩

variable (h₃ : ∀ c ∈ φ, c.length = 3)
local notation "C" => config φ v hm hd hφ h₃
local notation "CT" => context (layout φ v)
local notation "J" => Job F (outerDim N) (List.length (formula φ))

omit [Fact (Irreducible (Modulus v))] in
theorem context_words : (CT).1.2 = Ws := rfl

omit [Fact (Irreducible (Modulus v))] in
theorem context_lines : (CT).1.1 = nativeLines ((N, true), M) := by
  simp only [context, innerLinesFor, layout, formulaLayout, Function.comp_apply, keyInput]

omit [Fact (Irreducible (Modulus v))] in
theorem context_points : (CT).2 = ambientPoints (N, true) := rfl

set_option maxHeartbeats 650000 in
-- Apply the generic proof on the exact visibly tagged context.
theorem outer_mem_self (j : J) (t : F) :
    W t ∈ outerAllowed (CT, jobWire E W j) ↔ t ∈ outerParameters C j := by
  have he : 3 ≤ fieldSize N := by rw [← card_field N]; have := card_large N; omega
  apply outer_cut C E W CT he rfl ?_ j t
  intro n a
  rw [context_words]
  exact field_mem_self φ hφ v hm hd n a

set_option maxHeartbeats 650000 in
-- The actual fourth node is also the fourth ranked field word.
theorem inner_mem_self (j : J) (t : F) :
    W t ∈ ProjectionPCPFieldBitNativeDrawSupport.innerAllowed (CT, jobWire E W j) ↔
      t ∈ ProjectionPCPFieldSampler.innerAllowed C j := by
  have he : 4 ≤ fieldSize N := by rw [← card_field N]; exact (card_large N).le
  apply inner_cut C E W CT he rfl ?_ j t
  intro n a
  rw [context_words]
  exact field_mem_self φ hφ v hm hd n a

set_option maxHeartbeats 700000 in
-- These are only the six already calculated primitive ranges.
include hlead in
theorem exactRanges :
    ExactRanges (s := innerDim N) C E W (fullContext (layout φ v)) := by
  refine ⟨job_mem φ hφ v hm hd hlead, ?_, ?_, ?_,
    outer_mem_self φ hφ v hm hd h₃, inner_mem_self φ hφ v hm hd h₃⟩
  · intro a
    change a ∈ (CT).1.1 ↔ _
    rw [context_lines]
    exact lines_mem φ hφ v hm hd hlead true a
  · intro a
    change a ∈ (CT).1.2 ↔ _
    rw [context_words]
    simpa only [List.drop_zero, Nat.zero_le, true_and] using field_mem φ hφ v hm hd 0 a
  · intro a
    change a ∈ (CT).2 ↔ _
    rw [context_points]
    exact points_mem φ hφ v hm hd true a

set_option maxHeartbeats 700000 in
-- Ordered products and disjoint private tags preserve duplicate-freeness.
omit [Fact (Irreducible (Modulus v))] in
include hφ hm hd in
theorem layoutDraws_nodup : (layoutDraws (layout φ v)).Nodup := by
  change (draws (fullContext (layout φ v))).Nodup
  refine draws_nodup (fullContext (layout φ v)) ?_ ?_ ?_ ?_
  · change (jobs (jobInput (layout φ v))).Nodup
    apply jobs_nodup
    · exact nativeLines_nodup ((N, false), M)
    · exact ambient_nodup (N, false) (size_gt_two φ hφ)
  · change ((CT).1.1).Nodup
    rw [context_lines]
    exact nativeLines_nodup ((N, true), M)
  · change ((CT).1.2).Nodup
    rw [context_words]
    exact field_nodup φ hφ v hm hd
  · change ((CT).2).Nodup
    rw [context_points]
    exact ambient_nodup (N, true) (size_gt_two φ hφ)

set_option maxHeartbeats 900000 in
-- Abstract decoding of all six ranges avoids redoing the nested finite products.
include hlead in
theorem formulaDraws_perm (hv : chosenModulus N = some M) :
    (formulaDraws φ).Perm
      (((univ.filter (fun r : D => 0 < drawMass C r)).toList).map (drawWire E W)) := by
  have he : formulaDraws φ = layoutDraws (layout φ v) := by
    simp only [formulaDraws, formulaModulus, Function.comp_apply, hv]
    rfl
  rw [he]
  exact draws_perm (exactRanges φ hφ v hm hd hlead h₃)
    (outer_pos N (size_gt_two φ hφ)) (by rwa [length_eq]) (layoutDraws_nodup φ hφ v hm hd)

end Papers.LowTotalDegree.ProjectionPCPCompactNativeDrawExact
