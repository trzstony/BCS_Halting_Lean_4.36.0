import Mathlib.Computability.RE
import Mathlib.Tactic
import NativeRevisionConsequencesDiagonalCore

set_option autoImplicit false
namespace HaltingLCS.NativeRevisionConsequencesGrowthCore

def prefixMax (B : ℕ → ℕ) : ℕ → ℕ
  | 0 => B 0
  | n+1 => max (prefixMax B n) (B (n+1))

theorem le_prefixMax (B : ℕ → ℕ) (j n : ℕ) (hj : j ≤ n) :
    B j ≤ prefixMax B n := by
  induction n with
  | zero => simp [show j = 0 by omega, prefixMax]
  | succ n ih =>
    by_cases h : j ≤ n
    · exact (ih h).trans (le_max_left _ _)
    · have he : j = n+1 := by omega
      subst j
      exact le_max_right _ _

theorem prefixMax_computable (B : ℕ → ℕ) (hB : Computable B) :
    Computable (prefixMax B) := by
  let g : ℕ → ℕ × ℕ → ℕ := fun _ z => max z.2 (B (z.1 + 1))
  have hg : Computable₂ g :=
    ((Primrec.nat_max.to_comp.comp (Computable.snd.comp Computable.snd)
      (hB.comp ((Primrec.succ.to_comp).comp (Computable.fst.comp Computable.snd))))).to₂
  apply (Computable.nat_rec Computable.id (Computable.const (B 0)) hg).of_eq
  intro n
  have eq (k : ℕ) : Nat.rec (motive := fun _ => ℕ) (B 0) (fun i z => g n (i,z)) k =
      prefixMax B k := by
    induction k with
    | zero => rfl
    | succ k ih => simp [g,prefixMax,ih]
  exact eq n

/-- No monotonicity of output sizes is needed: for each large n there is
one earlier output of length at most n whose lookahead bound controls n. -/
theorem crossing (l : ℕ → ℕ) (n : ℕ) (hn : l 0 ≤ n) :
    ∃ m : ℕ, l m ≤ n ∧ n ≤ max m (l (m+1)) := by
  let Q (k : ℕ) : Prop := n < max k (l k)
  have hQ : ∃ k, Q k := ⟨n+1,lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)⟩
  let k := Nat.find hQ
  have hk : Q k := Nat.find_spec hQ
  have hk0 : 0 < k := by
    by_contra h
    have hz : k = 0 := by omega
    simp [Q,hz] at hk
    omega
  let m := k-1
  have hm : m+1 = k := by omega
  have hmQ : ¬ Q m := Nat.find_min hQ (by omega : m < Nat.find hQ)
  have hlen : l m ≤ n := le_of_not_gt fun hl => hmQ (lt_of_lt_of_le hl (le_max_right _ _))
  have hbound : n ≤ max m (l (m+1)) := by
    change n < max k (l k) at hk
    rw [hm]
    by_cases h : n < l k
    · exact (Nat.le_of_lt h).trans (le_max_right _ _)
    · have hnk : n < k := by
        by_contra hcontra
        exact (not_lt_of_ge (max_le (Nat.le_of_not_gt hcontra) (Nat.le_of_not_gt h))) hk
      exact (show n ≤ m by omega).trans (le_max_left _ _)
  exact ⟨m,hlen,hbound⟩

open Nat.Partrec (Code)

/-- The diagonal growth argument at the level of occurrence-list witnesses.
Only an r.e. sound failure certificate and its completeness on nonhalting
inputs are needed; bounded feasibility need not be uniformly decidable. -/
theorem eventual_witness_gap {A : Type} [Primcodable A]
    (R : Code × ℕ → A) (hR : Computable R)
    (len : A → ℕ) (hlen : Computable len)
    (witness : A → ℕ → Prop)
    (mono : ∀ a d D, d ≤ D → witness a d → witness a D)
    (cert : A × ℕ → Prop) (hcert : REPred cert)
    (sound : ∀ a D, witness a D → ¬ cert (a,D))
    (negative : ∀ c n D, ¬ (Code.eval c n).Dom → cert (R (c,n),D))
    (B : ℕ → ℕ) (hB : Computable B) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ (c : Code) (m : ℕ),
      (Code.eval c m).Dom ∧ len (R (c,m)) ≤ n ∧ ¬ witness (R (c,m)) (B n) := by
  let C := prefixMax B
  let q (z : Code × ℕ) := (R z, C (max z.2 (len (R (z.1,z.2+1)))))
  have hs : Computable (fun z : Code × ℕ => (z.1,z.2+1)) :=
    Computable.fst.pair (Primrec.succ.to_comp.comp Computable.snd)
  have hq : Computable q := hR.pair
    ((prefixMax_computable B hB).comp
      (Primrec.nat_max.to_comp.comp Computable.snd (hlen.comp (hR.comp hs))))
  have hQ : REPred (fun z => cert (q z)) := Partrec.comp hcert hq
  obtain ⟨c,hfix⟩ := NativeRevisionConsequencesDiagonalCore.selfCode hQ
  let l (m : ℕ) := len (R (c,m))
  let D (m : ℕ) := C (max m (l (m+1)))
  have he (m : ℕ) : (Code.eval c m).Dom ↔ cert (R (c,m),D m) := hfix m
  have hh (m : ℕ) : (Code.eval c m).Dom := by
    by_contra h
    exact h ((he m).mpr (negative c m (D m) h))
  have hfail (m : ℕ) : ¬ witness (R (c,m)) (D m) :=
    fun hw => sound _ _ hw ((he m).mp (hh m))
  refine ⟨l 0,fun n hn => ?_⟩
  obtain ⟨m,hl,hd⟩ := crossing l n hn
  exact ⟨c,m,hh m,hl,fun hw => hfail m (mono _ _ _ (le_prefixMax B n _ hd) hw)⟩

end HaltingLCS.NativeRevisionConsequencesGrowthCore

#print axioms HaltingLCS.NativeRevisionConsequencesGrowthCore.prefixMax_computable
#print axioms HaltingLCS.NativeRevisionConsequencesGrowthCore.crossing

#print axioms HaltingLCS.NativeRevisionConsequencesGrowthCore.eventual_witness_gap
