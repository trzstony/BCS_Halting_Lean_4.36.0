import NativeCorollaryBaseSerializer
import Mathlib.Data.Nat.Size

set_option autoImplicit false
namespace HaltingLCS.NativeCorollaryCommunication

open Turing.MultiTapeTM ComputableInPolyTime
open NativeLocalTemplates NativeOrderedEmitter NativeEmitterPrimitives NativeRowEmitter NativeRowSyntax

def alphabetSize (L : ℕ) (x : SignedInput) : ℕ :=
  (usedNames (compileSignedDirect L x)).length

theorem alphabetSize_polytime (L : ℕ) :
    ComputableInPolyTime (alphabetSize L) encSignedInput encUnary :=
  ((length_list encNat).comp usedNames_polytime).comp (compileSignedDirect_polytime L)

def NamesLt (B : ℕ) (r : BaseWord) : Prop := r.1 < B ∧ r.2.1 < B ∧ r.2.2.1 < B

theorem compileCompactBase_names_lt (L : ℕ) (x : SignedInput) :
    ∀ r ∈ compileCompactBase L x, NamesLt (alphabetSize L x) r := by
  intro r hr
  let rs := compileSignedDirect L x
  change r ∈ uniformizeCapped (compactRows rs) at hr
  unfold uniformizeCapped at hr
  obtain ⟨v, hv, he⟩ := List.mem_flatMap.mp hr
  have hev : r = v.1 := (List.mem_replicate.mp he).2
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
  obtain ⟨i,j,k,hijk,_⟩ := compactRow_exact rs w hw
  rw [hev,hijk]
  exact ⟨i.isLt,j.isLt,k.isLt⟩

theorem sortWord_names_lt {B : ℕ} {r : BaseWord} (h : NamesLt B r) :
    NamesLt B (sortWord r) := by
  rcases r with ⟨a,b,c,rhs⟩
  rcases h with ⟨h0,h1,h2⟩
  by_cases hab : a ≤ b <;> by_cases hac : a ≤ c <;> by_cases hbc : b ≤ c <;>
    simp [sortWord, NamesLt, hab, hac, hbc, h0,h1,h2]

theorem sortTable_names_lt {B : ℕ} {rows : Table}
    (h : ∀ r ∈ rows, NamesLt B r) : ∀ r ∈ sortTable rows, NamesLt B r := by
  intro r hr
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hr
  exact sortWord_names_lt (h w hw)

theorem readVar_lt {B : ℕ} {rows : Table} {i : ℕ}
    (h : ∀ r ∈ rows, NamesLt B r) (hi : i < 3 * rows.length) :
    readVar (rows,i) < B := by
  have hi' : i / 3 < rows.length := by omega
  have hm : readRow rows i ∈ rows := by
    unfold readRow
    rw [List.getD_eq_getElem _ _ hi']
    exact List.getElem_mem _
  rcases h _ hm with ⟨h0,h1,h2⟩
  change (if i % 3 = 0 then (readRow rows i).1 else
    if i % 3 = 1 then (readRow rows i).2.1 else (readRow rows i).2.2.1) < B
  split
  · exact h0
  · split
    · exact h1
    · exact h2

theorem bitLength_le_clog {m n : ℕ} (h : m < n) :
    (encNat m).length ≤ Nat.clog 2 n := by
  rw [encNat_apply, Nat.size_eq_bits_len]
  exact Nat.size_le.mpr (h.trans_le (Nat.le_pow_clog (by decide) _))

theorem logarithmic_of_poly {f : ℕ → ℕ} {c d : ℕ}
    (h : ∀ n, f n ≤ c * (n + 2)^d) :
    ∀ n, Nat.clog 2 (f n) ≤ Nat.clog 2 c + d * Nat.clog 2 (n + 2) := by
  intro n
  apply Nat.clog_le_of_le_pow
  rw [pow_add, mul_comm d (Nat.clog 2 (n + 2)), pow_mul]
  exact (h n).trans (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _)
    (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _))

end HaltingLCS.NativeCorollaryCommunication

#print axioms HaltingLCS.NativeCorollaryCommunication.compileCompactBase_names_lt
#print axioms HaltingLCS.NativeCorollaryCommunication.alphabetSize_polytime
