import NativeCorollaryCompactBound
import NativeCorollaryVerifierCode

set_option autoImplicit false
namespace HaltingLCS.NativeCorollaryCommunication

open Turing.MultiTapeTM ComputableInPolyTime
open NativeLocalTemplates NativeOrderedEmitter NativeRowEmitter NativeRowSyntax
open NativeCorollaryVerifierCode

/-- The answers exchanged on the wire are the two Alice bits and the
single Bob bit. Framing used internally by the verifier is not transmitted. -/
def aliceWire : Bool × Bool ↪ List Bool where
  toFun p := [p.1,p.2]
  inj' := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    simp_all

def bobWire : Bool ↪ List Bool where
  toFun b := [b]
  inj' := by intro _ _ h; simpa using h

theorem answerWire_exact (a₀ a₁ b : Bool) :
    (aliceWire (a₀,a₁)).length = 2 ∧ (bobWire b).length = 1 :=
  ⟨rfl,rfl⟩

theorem accept_wire_exact (p : RandomInput) (a₀ a₁ b : Bool) :
    accept (p,
      (aliceWire (a₀,a₁)).getD 0 false,
      (aliceWire (a₀,a₁)).getD 1 false,
      (bobWire b).getD 0 false) = accept (p,a₀,a₁,b) :=
  rfl

/-- The actual row index is bounded by the table length, and the actual
Bob question by the compact alphabet size. Neither question transmits an
incidence, a slot, nor any part of the seed. -/
theorem questionIndices_lt (L : ℕ) (x : SignedInput) (s : ℕ)
    (h : 0 < (compileCompactBase L x).length) :
    (questions (compileCompactBase L x,s)).1 < (compileCompactBase L x).length ∧
    (questions (compileCompactBase L x,s)).2 < alphabetSize L x := by
  let rs := compileCompactBase L x
  let j := incidenceIndex (rs,s)
  have hcount : 0 < incidenceCount rs := by
    exact Nat.mul_pos (by decide) h
  have hj : j < 3 * rs.length :=
    (incidenceIndex_exact (rs,s) hcount).trans_lt (Nat.mod_lt _ hcount)
  change j / 3 < rs.length ∧ readVar (sortTable rs,j) < alphabetSize L x
  refine ⟨by omega, readVar_lt (sortTable_names_lt (compileCompactBase_names_lt L x)) ?_⟩
  simpa [sortTable] using hj

theorem questionBits_le (L : ℕ) (x : SignedInput) (s : ℕ)
    (h : 0 < (compileCompactBase L x).length) :
    (encNat (questions (compileCompactBase L x,s)).1).length ≤
      Nat.clog 2 (compileCompactBase L x).length ∧
    (encNat (questions (compileCompactBase L x,s)).2).length ≤
      Nat.clog 2 (alphabetSize L x) :=
  let hi := questionIndices_lt L x s h
  ⟨bitLength_le_clog hi.1, bitLength_le_clog hi.2⟩

theorem questionClogs_le (L : ℕ) (x : SignedInput) (s : ℕ)
    (h : 0 < (compileCompactBase L x).length) :
    Nat.clog 2 ((questions (compileCompactBase L x,s)).1 + 1) ≤
      Nat.clog 2 (compileCompactBase L x).length ∧
    Nat.clog 2 ((questions (compileCompactBase L x,s)).2 + 1) ≤
      Nat.clog 2 (alphabetSize L x) :=
  let hi := questionIndices_lt L x s h
  ⟨Nat.clog_mono_right 2 (Nat.succ_le_of_lt hi.1),Nat.clog_mono_right 2 (Nat.succ_le_of_lt hi.2)⟩

theorem verifier_logarithmic_wire {α : Type} {e : α ↪ List Bool}
    (L : ℕ) {f : α → SignedInput} (hf : ComputableInPolyTime f e encSignedInput) :
    ∃ c d : ℕ, ∀ p : α, ∀ s : ℕ,
      0 < (compileCompactBase L (f p)).length →
      let rs := compileCompactBase L (f p)
      let B := c + d * Nat.clog 2 ((e p).length + 1)
      seedBits rs ≤ B ∧
      Nat.clog 2 ((questions (rs,s)).1 + 1) ≤ B ∧
      Nat.clog 2 ((questions (rs,s)).2 + 1) ≤ B ∧
      (encNat (questions (rs,s)).1).length ≤ B ∧
      (encNat (questions (rs,s)).2).length ≤ B := by
  have hrows := (length_list rowEncoding).comp ((compileCompactBase_polytime L).comp hf)
  have hnames := (alphabetSize_polytime L).comp hf
  obtain ⟨cr,dr,hr⟩ := hrows.polyBounded_length.exists_le
  obtain ⟨cb,db,hb⟩ := hnames.polyBounded_length.exists_le
  refine ⟨Nat.clog 2 (3 * cr) + Nat.clog 2 cb, dr + db, ?_⟩
  intro p s hn
  let rs := compileCompactBase L (f p)
  let u := Nat.clog 2 ((e p).length + 1)
  have hrr : rs.length ≤ cr * ((e p).length + 1)^dr := by simpa using hr p
  have hbb : alphabetSize L (f p) ≤ cb * ((e p).length + 1)^db := by simpa using hb p
  have hs : seedBits rs ≤ Nat.clog 2 (3 * cr) + dr * u := by
    apply Nat.clog_le_of_le_pow
    change 3 * rs.length ≤ 2 ^ _
    rw [pow_add, mul_comm dr u, pow_mul]
    calc
      _ ≤ (3 * cr) * ((e p).length + 1)^dr := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ hrr
      _ ≤ _ := Nat.mul_le_mul (Nat.le_pow_clog (by decide) _)
        (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)
  have hn' : Nat.clog 2 (alphabetSize L (f p)) ≤ Nat.clog 2 cb + db * u := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add, mul_comm db u, pow_mul]
    exact hbb.trans (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _)
      (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _))
  have ha : Nat.clog 2 rs.length ≤ seedBits rs := by
    apply Nat.clog_mono_right 2
    change rs.length ≤ 3 * rs.length
    omega
  have hq := questionClogs_le L (f p) s hn
  have hp := questionBits_le L (f p) s hn
  have ha₁ := hq.1.trans (ha.trans hs)
  have hb₁ := hq.2.trans hn'
  have ha₂ := hp.1.trans (ha.trans hs)
  have hb₂ := hp.2.trans hn'
  change seedBits rs ≤ _ ∧ _ ∧ _ ∧ _ ∧ _
  rw [Nat.add_mul]
  dsimp only [u] at hs ha₁ hb₁ ha₂ hb₂
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩

/-- Uniform logarithmic communication for the literal verifier on the
actual compact compiler, for any polynomially produced signed input.
Seeds are also logarithmic. The claim bounds the two binary question
strings separately, rather than a pair framing with hidden data. -/
theorem verifier_communication_logarithmic (L : ℕ) {f : List Bool → SignedInput}
    (hf : ComputableInPolyTime f encBits encSignedInput) :
    ∃ c d : ℕ, ∀ w : List Bool, ∀ s : ℕ,
      0 < (compileCompactBase L (f w)).length →
      let rs := compileCompactBase L (f w)
      let bound := c + d * Nat.clog 2 (w.length + 2)
      seedBits rs ≤ bound ∧
      (encNat (questions (rs,s)).1).length ≤ bound ∧
      (encNat (questions (rs,s)).2).length ≤ bound := by
  obtain ⟨c,d,h⟩ := verifier_logarithmic_wire L hf
  refine ⟨c,d,?_⟩
  intro w s hn
  obtain ⟨hs,_,_,ha,hb⟩ := h w s hn
  have hle : c + d * Nat.clog 2 ((encBits w).length + 1) ≤
      c + d * Nat.clog 2 (w.length + 2) := by
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul_left
    apply Nat.clog_mono_right 2
    simp
  exact ⟨hs.trans hle,ha.trans hle,hb.trans hle⟩

end HaltingLCS.NativeCorollaryCommunication

#print axioms HaltingLCS.NativeCorollaryCommunication.verifier_communication_logarithmic
