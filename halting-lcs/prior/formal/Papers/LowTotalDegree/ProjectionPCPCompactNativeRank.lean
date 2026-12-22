module

public import Papers.LowTotalDegree.ProjectionPCPCompactCNF
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Tactic

/-! An executable rank for each used variable of the literal CNF.
First occurrence indices give stable distinct labels even for very
large numerical variable names. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPCompactNativeRank

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM SAT
open ProjectionPCPCompactCNF

def varRank (p : CNF ℕ × ℕ) : ℕ :=
  ((p.1.vars.zipIdx).find? (fun x => x.1 == p.2)).elim 0 (fun x => x.2 + 1)

def rankEncoding : (CNF ℕ × ℕ) ↪ List Bool := encPair encCNF encNat

theorem vars_polytime :
    ComputableInPolyTime (CNF.vars : CNF ℕ → List ℕ) encCNF (encList encNat) := by
  unfold CNF.vars encCNF
  exact (ComputableInPolyTime.map (ComputableInPolyTime.fst encNat encBool)).comp
    (ComputableInPolyTime.flatten (encPair encNat encBool))

theorem indexedVars_polytime :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.1.vars.zipIdx) rankEncoding
      (encList (encPair encNat encUnary)) :=
  (ComputableInPolyTime.zipIdx encNat).comp (vars_polytime.comp (ComputableInPolyTime.fst _ _))

theorem rankFind_polytime :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.1.vars.zipIdx.find? (fun x => x.1 == p.2))
      rankEncoding (encOption (encPair encNat encUnary)) := by
  apply ComputableInPolyTime.findWithInput indexedVars_polytime
  unfold rankEncoding
  fun_prop

theorem varRank_polytime :
    ComputableInPolyTime varRank rankEncoding encUnary := by
  apply rankFind_polytime.optionElimWithInput (.const 0)
  unfold rankEncoding
  fun_prop

theorem varRank_of_notMem (φ : CNF ℕ) {v : ℕ} (hv : v ∉ φ.vars) :
    varRank (φ, v) = 0 := by
  have hn : φ.vars.zipIdx.find? (fun x => x.1 == v) = none := by
    apply List.find?_eq_none.mpr
    intro x hx he
    exact hv ((beq_iff_eq.mp he) ▸ List.fst_mem_of_mem_zipIdx hx)
  simp [varRank, hn]

theorem varRank_of_mem (φ : CNF ℕ) {v : ℕ} (hv : v ∈ φ.vars) :
    ∃ i : Fin φ.vars.length, φ.vars[i.val] = v ∧ varRank (φ, v) = i.val + 1 := by
  unfold varRank
  dsimp only
  cases ho : φ.vars.zipIdx.find? (fun x => x.1 == v) with
  | none =>
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hv
    have hz : (v, j) ∈ φ.vars.zipIdx :=
      List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_some_iff.mpr ⟨hj, he⟩)
    exact ((List.find?_eq_none.mp ho) _ hz (by simp)).elim
  | some x =>
    have hz := List.mem_of_find?_eq_some ho
    have ht : (x.1 == v) = true :=
      List.find?_some (p := fun y : ℕ × ℕ => y.1 == v) ho
    obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp hz)
    exact ⟨⟨x.2, hi⟩, he.trans (beq_iff_eq.mp ht), rfl⟩

theorem varRank_eq_iff (φ : CNF ℕ) {a b : ℕ} (ha : a ∈ φ.vars) (hb : b ∈ φ.vars) :
    varRank (φ, a) = varRank (φ, b) ↔ a = b := by
  obtain ⟨i, hi, hia⟩ := varRank_of_mem φ ha
  obtain ⟨j, hj, hjb⟩ := varRank_of_mem φ hb
  constructor
  · intro h
    rw [hia, hjb] at h
    have hij : i = j := Fin.ext (by omega)
    subst j
    exact hi.symm.trans hj
  · rintro rfl
    rfl

def slot (φ : CNF ℕ) : Variable φ → ℕ
  | none => 0
  | some a => varRank (φ, a.val)

theorem slot_compress (φ : CNF ℕ) (v : ℕ) : slot φ (compress φ v) = varRank (φ, v) := by
  unfold compress
  split
  · rfl
  · rename_i h
    rw [varRank_of_notMem φ (fun hv => h (List.mem_toFinset.mpr hv))]
    rfl

theorem slot_injective (φ : CNF ℕ) : Function.Injective (slot φ) := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b =>
      obtain ⟨i, _, hi⟩ := varRank_of_mem φ (List.mem_toFinset.mp b.property)
      change 0 = varRank (φ, b.val) at h
      rw [hi] at h
      omega
  | some a =>
    cases b with
    | none =>
      obtain ⟨i, _, hi⟩ := varRank_of_mem φ (List.mem_toFinset.mp a.property)
      change varRank (φ, a.val) = 0 at h
      rw [hi] at h
      omega
    | some b =>
      have h' :=
        (varRank_eq_iff φ (List.mem_toFinset.mp a.property)
          (List.mem_toFinset.mp b.property)).mp h
      exact congrArg some (Subtype.ext h')

theorem slot_lt_input (φ : CNF ℕ) (x : Variable φ) : slot φ x < (encCNF φ).length + 2 := by
  cases x with
  | none => simp [slot]
  | some v =>
    obtain ⟨i, _, hi⟩ := varRank_of_mem φ (List.mem_toFinset.mp v.property)
    have hlen := length_vars_le φ
    change varRank (φ, v.val) < _
    rw [hi]
    have h := i.isLt
    omega

end Papers.LowTotalDegree.ProjectionPCPCompactNativeRank
