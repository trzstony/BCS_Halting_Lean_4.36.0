module

public import Papers.LowTotalDegree.BCSHalting.MatrixBlockFactorEntries
public import Papers.LowTotalDegree.BCSHalting.MatrixGroupWords
public import Papers.LowTotalDegree.BCSHalting.GroupDisplacement
import Mathlib.Tactic

/-! Exact Section 6 displacement bounds from the counted block factors.
The representation is of a subgroup, so the result does not require an
extension to every invertible matrix. The diagonal bound is supplied
separately (for example by its Kazhdan constant). -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.MatrixBlockDisplacement

open MatrixBlockDecomposition MatrixBlockFactorEntries MatrixGroupWords
open FiniteMatrixSpecialization GroupDisplacement
open scoped commutatorElement

section SubgroupBounds

variable {Q E : Type} [Group Q] [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {S : Subgroup Q} (U : S →* (E ≃ₗᵢ[ℂ] E)) (ξ : E)

/-- Both subgroup membership and the displacement bound in that subgroup. -/
def Bound (u : Q) (d : ℝ) : Prop := ∃ hu : u ∈ S, displacement U ξ ⟨u, hu⟩ ≤ d

variable {U ξ}

theorem Bound.mono {u : Q} {d e : ℝ} (h : Bound U ξ u d) (hle : d ≤ e) : Bound U ξ u e := by
  obtain ⟨hu, h⟩ := h
  exact ⟨hu, h.trans hle⟩

theorem Bound.one : Bound U ξ (1 : Q) 0 := by
  refine ⟨S.one_mem, ?_⟩
  change displacement U ξ (1 : S) ≤ 0
  simp [displacement]

theorem Bound.mul {u v : Q} {d e : ℝ} (hu : Bound U ξ u d) (hv : Bound U ξ v e) :
    Bound U ξ (u * v) (d + e) := by
  obtain ⟨hu, hd⟩ := hu
  obtain ⟨hv, he⟩ := hv
  exact ⟨S.mul_mem hu hv, (GroupDisplacement.mul_le U ξ ⟨u, hu⟩ ⟨v, hv⟩).trans (add_le_add hd he)⟩

theorem Bound.comm {u v : Q} {d e : ℝ} (hu : Bound U ξ u d) (hv : Bound U ξ v e) :
    Bound U ξ ⁅u, v⁆ (2 * (d + e)) := by
  obtain ⟨hu, hd⟩ := hu
  obtain ⟨hv, he⟩ := hv
  let a : S := ⟨u, hu⟩
  let b : S := ⟨v, hv⟩
  refine ⟨(⁅a, b⁆ : S).prop, (GroupDisplacement.commutator_le U ξ a b).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (add_le_add hd he) (by norm_num)

theorem Bound.prod (l : List Q) (d : ℝ) (h : ∀ u ∈ l, Bound U ξ u d) :
    Bound U ξ l.prod (l.length * d) := by
  induction l with
  | nil => simpa using (Bound.one (U := U) (ξ := ξ))
  | cons a l ih =>
    have ha := h a (List.mem_cons_self)
    have hl := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    simp only [List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact (ha.mul hl).mono (by linarith)

end SubgroupBounds

section H

variable {I J K A E : Type} [Ring A]
  [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {S : Subgroup (HUnits I J K A)} (U : S →* (E ≃ₗᵢ[ℂ] E)) (ξ : E)
variable (δ D : ℝ)
variable (hMid : ∀ {j l : J} (hjl : j ≠ l) (a : A), Bound U ξ (midSingle I K hjl a) D)
variable (hUnitB : ∀ i j, Bound U ξ (bSingle K i j (1 : A)) δ)
variable (hUnitV : ∀ j k, Bound U ξ (vSingle I j k (1 : A)) δ)

include hMid hUnitB in
theorem b_displacement (hJ : 1 < Fintype.card J) (i : I) (j : J) (a : A) :
    Bound U ξ (bSingle K i j a) (2 * (D + δ)) := by
  obtain ⟨l, hlj⟩ := Fintype.exists_ne_of_one_lt_card hJ j
  have h := (hUnitB i l).comm (hMid hlj a)
  have he : ⁅bSingle K i l (1 : A), midSingle I K hlj a⁆ = bSingle K i j a := by
    rw [commutatorElement_def]
    simpa only [bSingle, midSingle, one_mul] using
      transvection_comm (show (Sum.inl i : HIndex I J K) ≠ .inr (.inl l) by simp)
        (show (Sum.inr (Sum.inl l) : HIndex I J K) ≠ .inr (.inl j) by simpa using hlj)
        (show (Sum.inl i : HIndex I J K) ≠ .inr (.inl j) by simp) 1 a
  rw [he] at h
  exact h.mono (by linarith)

include hMid hUnitV in
theorem v_displacement (hJ : 1 < Fintype.card J) (j : J) (k : K) (a : A) :
    Bound U ξ (vSingle I j k a) (2 * (D + δ)) := by
  obtain ⟨l, hlj⟩ := Fintype.exists_ne_of_one_lt_card hJ j
  have h := (hMid hlj.symm a).comm (hUnitV l k)
  have he : ⁅midSingle I K hlj.symm a, vSingle I l k (1 : A)⁆ = vSingle I j k a := by
    rw [commutatorElement_def]
    simpa only [midSingle, vSingle, mul_one] using
      transvection_comm
        (show (Sum.inr (Sum.inl j) : HIndex I J K) ≠ .inr (.inl l) by simpa using hlj.symm)
        (show (Sum.inr (Sum.inl l) : HIndex I J K) ≠ .inr (.inr k) by simp)
        (show (Sum.inr (Sum.inl j) : HIndex I J K) ≠ .inr (.inr k) by simp) a 1
  rwa [he] at h

include hMid hUnitB hUnitV in
theorem c_displacement (hJ : 1 < Fintype.card J) (i : I) (k : K) (a : A) :
    Bound U ξ (cSingle J i k a) (2 * (2 * (D + δ) + δ)) := by
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card J by omega)
  have h := (b_displacement U ξ δ D hMid hUnitB hJ i j a).comm (hUnitV j k)
  have he : ⁅bSingle K i j a, vSingle I j k (1 : A)⁆ = cSingle J i k a := by
    rw [commutatorElement_def]
    simpa only [bSingle, vSingle, cSingle, mul_one] using
      transvection_comm (show (Sum.inl i : HIndex I J K) ≠ .inr (.inl j) by simp)
        (show (Sum.inr (Sum.inl j) : HIndex I J K) ≠ .inr (.inr k) by simp)
        (show (Sum.inl i : HIndex I J K) ≠ .inr (.inr k) by simp) a 1
  rwa [he] at h

variable [Encodable I] [Encodable J] [Encodable K]

include hMid hUnitB hUnitV in
theorem hBlock_displacement (hJ : 1 < Fintype.card J)
    (L : (Matrix J J A)ˣ) (v : Matrix J K A) (B : Matrix I J A) (c : Matrix I K A)
    (hDiag : Bound U ξ (rightDiag I (leftDiag K L)) D) :
    Bound U ξ (hBlock L v B c)
      (D + (Fintype.card J * Fintype.card K + Fintype.card I * Fintype.card J) * (2 * (D + δ)) +
        Fintype.card I * Fintype.card K * (2 * (2 * (D + δ) + δ))) := by
  have hv : Bound U ξ (vFactors v).prod ((vFactors (I := I) v).length * (2 * (D + δ))) := by
    apply Bound.prod
    intro g hg
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
    obtain ⟨⟨j, k⟩, _, rfl⟩ := List.mem_map.mp hp
    rw [vFactor_single]
    exact v_displacement U ξ δ D hMid hUnitV hJ j k _
  have hb : Bound U ξ (bFactors B).prod ((bFactors (K := K) B).length * (2 * (D + δ))) := by
    apply Bound.prod
    intro g hg
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
    obtain ⟨⟨i, j⟩, _, rfl⟩ := List.mem_map.mp hp
    rw [bFactor_single]
    exact b_displacement U ξ δ D hMid hUnitB hJ i j _
  have hc : Bound U ξ (cFactors c).prod
      ((cFactors (J := J) c).length * (2 * (2 * (D + δ) + δ))) := by
    apply Bound.prod
    intro g hg
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
    obtain ⟨⟨i, k⟩, _, rfl⟩ := List.mem_map.mp hp
    rw [cFactor_single]
    exact c_displacement U ξ δ D hMid hUnitB hUnitV hJ i k _
  rw [hBlock_factors]
  apply (((hv.mul hDiag).mul hb).mul hc).mono
  rw [vFactors_length, bFactors_length, cFactors_length]
  push_cast
  ring_nf
  exact le_rfl

end H

section Parabolic

variable {I J A E : Type} [Ring A]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Encodable I] [Encodable J]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {S : Subgroup (Matrix (I ⊕ J) (I ⊕ J) A)ˣ} (U : S →* (E ≃ₗᵢ[ℂ] E)) (ξ : E)

theorem parabolic_displacement (hJ : 1 < Fintype.card J) (δ D : ℝ)
    (L : (Matrix J J A)ˣ) (B : Matrix I J A)
    (hDiag : Bound U ξ (rightDiag I L) D)
    (hElementary : ∀ {j l : J} (hjl : j ≠ l) (a : A),
      Bound U ξ (rightDiag I (transvectionUnit j l hjl a)) D)
    (hUnit : ∀ i j, Bound U ξ (upperRight (Matrix.single i j (1 : A))) δ) :
    Bound U ξ (parabolic L B) (D + Fintype.card I * Fintype.card J * (2 * (D + δ))) := by
  have hb : Bound U ξ ((entries B).map upperRight).prod
      (((entries B).map upperRight).length * (2 * (D + δ))) := by
    apply Bound.prod
    intro g hg
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
    obtain ⟨⟨i, j⟩, _, rfl⟩ := List.mem_map.mp hp
    obtain ⟨l, hlj⟩ := Fintype.exists_ne_of_one_lt_card hJ j
    have h := (hUnit i l).comm (hElementary hlj (B i j))
    rw [upperRight_single, rightDiag_transvection, commutatorElement_def,
      transvection_comm (by simp) (by simpa using hlj) (by simp), one_mul,
      ← upperRight_single] at h
    exact h.mono (by linarith)
  rw [parabolic_factors]
  apply (hDiag.mul hb).mono
  simp only [List.length_map, entries_length, Nat.cast_mul, le_refl]

end Parabolic

end Papers.LowTotalDegree.BCSHalting.MatrixBlockDisplacement
