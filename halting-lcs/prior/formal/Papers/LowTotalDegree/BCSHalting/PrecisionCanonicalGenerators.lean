module
public import Papers.LowTotalDegree.BCSHalting.PrecisionTripleBudget
import Mathlib.Tactic

/-! The compiler's canonical names of fixed P-generators have exactly one
letter, with the same coordinate and coefficient (its inverse bit can change
because the source generator is involutory). -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionCanonicalGenerators
open Matrix MatrixMachineWitness MatrixGroupGeneration FiniteMatrixSpecialization
open PrecisionTransvectionLists PrecisionCanonicalWords MatrixSOSKazhdanInputs
open ExecutableTrueIdentities HaltingGroupWitness FourRelatorCompiler MatrixRationalSOSSearch

private def evalCoeff (g : Generator) (a : Coefficient) : ZMod 2 :=
  coeff (fun t => if t = g then 1 else 0) a

private theorem evalCoeff_eq (g : Generator) (a : Coefficient) :
    FreeAlgebra.lift (ZMod 2) (fun t => if t = g then 1 else 0)
      (coeff (FreeAlgebra.ι (ZMod 2)) a) = evalCoeff g a := by
  fin_cases a <;> simp [coeff, evalCoeff]

private theorem coeff_inj : Function.Injective (coeff (FreeAlgebra.ι (ZMod 2))) := by
  intro a b h
  have he (g : Generator) : evalCoeff g a = evalCoeff g b := by
    rw [← evalCoeff_eq, ← evalCoeff_eq, h]
  fin_cases a <;> fin_cases b <;> first
    | rfl
    | exact False.elim (by
        first
        | exact (by decide : evalCoeff .x _ ≠ evalCoeff .x _) (he .x)
        | exact (by decide : evalCoeff .y _ ≠ evalCoeff .y _) (he .y)
        )

private theorem coeff_ne (a : Coefficient) : coeff (FreeAlgebra.ι (ZMod 2)) a ≠ 0 := by
  intro h
  have he (g : Generator) : evalCoeff g a = 0 := by
    rw [← evalCoeff_eq, h, map_zero]
  fin_cases a <;> first
    | exact (by decide : evalCoeff .x _ ≠ 0) (he .x)
    | exact (by decide : evalCoeff .y _ ≠ 0) (he .y)
    | exact (by decide : evalCoeff .z _ ≠ 0) (he .z)

private theorem pValue_val (n : ℕ) (s : PLetter n) :
    (pValue n s).val = 1 + Matrix.single (top n s.1.val.1) (top n s.1.val.2)
      (coeff (FreeAlgebra.ι (ZMod 2)) s.2) := rfl

theorem pValue_ne_one (n : ℕ) (s : PLetter n) : pValue n s ≠ 1 := by
  intro h
  have he := congrArg Units.val h
  rw [pValue_val, Units.val_one] at he
  have hs := add_left_cancel (he.trans (add_zero _).symm)
  exact coeff_ne s.2 (by
    simpa using congrFun (congrFun hs (top n s.1.val.1)) (top n s.1.val.2))

theorem pValue_inj (n : ℕ) : Function.Injective (pValue n) := by
  intro s t h
  have he := congrArg Units.val h
  rw [pValue_val, pValue_val] at he
  have hh := add_left_cancel he
  have at_s := congrFun (congrFun hh (top n s.1.val.1)) (top n s.1.val.2)
  by_cases hpos : s.1.val = t.1.val
  · have hrow := congrArg Prod.fst hpos
    have hcol := congrArg Prod.snd hpos
    exact Prod.ext (Subtype.ext hpos) (coeff_inj (by simpa [hrow, hcol] using at_s))
  · have hnot : ¬(top n t.1.val.1 = top n s.1.val.1 ∧
        top n t.1.val.2 = top n s.1.val.2) := by
      rintro ⟨hr, hc⟩
      exact hpos (Prod.ext ((top n).injective hr).symm ((top n).injective hc).symm)
    rw [Matrix.single_apply_same, Matrix.single_apply_of_ne _ _ _ _ _ hnot] at at_s
    exact (coeff_ne s.2 at_s).elim

private theorem pValue_inv (n : ℕ) (s : PLetter n) : (pValue n s)⁻¹ = pValue n s :=
  inv_eq_of_mul_eq_one_right (by
    rcases s with ⟨p, c⟩
    exact transvectionUnit_involutory ((top n).injective.ne p.property)
      (CharTwo.add_self_eq_zero _))

theorem canonical_generator (n : ℕ) (s : PLetter n) :
    ∃ b : Bool, canonicalP n [(s, false)] = [(s, b)] := by
  let L : Word (PLetter n) := [(s, false)]
  let t := relabel (pLabel n) L
  let h : ∃ u, actual n (relabel (pLabel n) u) = actual n t := ⟨L, rfl⟩
  let k := chosenLength n (pLabel n) t h
  have hk : k ≤ 1 := by
    apply Nat.find_min'
    exact (atLength_spec n (pLabel n) t 1).2 ⟨L, rfl, rfl⟩
  have hsome := Nat.find_spec (exists_atLength n (pLabel n) t h)
  change (atLength n (pLabel n) t k).isSome at hsome
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
  have hname : canonicalP n L = v := by
    change (atLength n (pLabel n) t k).getD [] = _
    rw [hv]
    rfl
  have hlen : v.length = k := by
    have he : v ∈ exactWords (Encodable.sortedUniv (PLetter n × Bool)) k := by
      apply List.mem_of_find?_eq_some
      exact hv
    exact ((mem_exactWords _ _ _).1 he).1
  have hval := congrArg Subtype.val (canonicalP_spec n L)
  change value (pValue n) (canonicalP n L) = value (pValue n) L at hval
  rw [hname] at hval
  cases v with
  | nil =>
      exact ((pValue_ne_one n s) (by simpa [L, value] using hval.symm)).elim
  | cons r v =>
      have hv0 : v = [] := List.length_eq_zero_iff.mp (by simp at hlen; omega)
      subst v
      obtain ⟨a, b⟩ := r
      have ha : a = s := pValue_inj n (by cases b <;> simpa [L, value, pValue_inv] using hval)
      subst a
      exact ⟨b, hname⟩

end Papers.LowTotalDegree.BCSHalting.PrecisionCanonicalGenerators
