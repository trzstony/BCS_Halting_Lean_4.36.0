module

public import Papers.LowTotalDegree.BCSHalting.ReweightedVerifierSoundness
public import Papers.LowTotalDegree.BCSHalting.VerifierPerfectIncidence
public import Papers.LowTotalDegree.BCSHalting.VerifierPerfectBits

/-! A repeated affine operator solution yields a single family of bit
projectors for all local and comparison occurrences, and an attained
finite-dimensional perfect strategy for the resulting verifier. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.ConcreteVerifierPerfect

open QuantumParallelRepetition SampledComparisonGame ThreeVariableVerifierCore
open LocalVerifierSampler ConcreteComparisonVerifier VerifierPerfectIncidence VerifierPerfectBits
open scoped ComplexOrder MatrixOrder BigOperators

variable {F X Y : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype X] [Fintype Y] {m b k : ℕ}

structure AffineProjectors (D : AffineGameReuse.Data X Y k) (m : ℕ) where
  left : ∀ x, POVM (Fin (D.width x) → ZMod 2) (Fin m)
  right : Y → POVM (Fin k → ZMod 2) (Fin m)
  left_proj : ∀ x a, (left x).effect a * (left x).effect a = (left x).effect a
  right_proj : ∀ y a, (right y).effect a * (right y).effect a = (right y).effect a
  marginal : ∀ x y, 0 < D.weight x y →
    right y = OutcomeRelabel.pushPOVM (left x) (D.signedAnswer x y)

noncomputable def slope {n : ℕ} (l : Finset (Fin n → F)) : Fin n → F :=
  if h : l ∈ EndToEnd.lines then direction ⟨l, h⟩ else 0

omit [Algebra (ZMod 2) F] in
theorem slope_line {n : ℕ} (l : Line F n) : slope l.val = direction l := by
  rw [slope, dite_eq_left l.property]

noncomputable def variablePOVM {D : AffineGameReuse.Data X Y k} (P : AffineProjectors D m) :
    Variable (F := F) D → POVM Bool (Fin m)
  | .inl ⟨x, h, _, r⟩ =>
    OutcomeRelabel.pushPOVM (P.left x) (fun a => tbit (r.val * (h ⬝ᵥ extend a)))
  | .inr (.inl (y, s, r)) =>
    OutcomeRelabel.pushPOVM (P.right y) (fun a => tbit (r.val * (s ⬝ᵥ extend a)))
  | .inr (.inr (.inl ⟨x, l, w⟩)) =>
    OutcomeRelabel.pushPOVM (P.left x) (fun a => tbit (w.val * evalLeft a (slope l)))
  | .inr (.inr (.inr (y, l, w))) =>
    OutcomeRelabel.pushPOVM (P.right y) (fun a => tbit (w.val * evalRight a (slope l)))

theorem leftAddress_effect {D : AffineGameReuse.Data X Y k} (P : AffineProjectors D m)
    (x : X) (l : Line F (D.width x + 1))
    (u : ((Fin (D.width x + 1) → F) × TraceIndex F) ⊕ TraceIndex F) :
    variablePOVM P (leftAddress D x l.val u) =
      OutcomeRelabel.pushPOVM (P.left x) (fun a => addressBit (evalLeft a) l u) := by
  rcases u with ⟨h, r⟩ | w
  · rfl
  · simp only [leftAddress, Sum.elim_inr, leftSlope, variablePOVM, slope_line, addressBit]

theorem rightAddress_effect {D : AffineGameReuse.Data X Y k} (P : AffineProjectors D m)
    (y : Y) (l : Line F k) (u : ((Fin k → F) × TraceIndex F) ⊕ TraceIndex F) :
    variablePOVM P (rightAddress D y l.val u) =
      OutcomeRelabel.pushPOVM (P.right y) (fun a => addressBit (evalRight a) l u) := by
  rcases u with ⟨h, r⟩ | w
  · rfl
  · simp only [rightAddress, Sum.elim_inr, rightSlope, variablePOVM, slope_line, addressBit]

theorem left_hasRow [CharP F 2] {D : AffineGameReuse.Data X Y k} (P : AffineProjectors D m)
    (a : LeftSample (F := F) D) : HasRow (variablePOVM P) ((leftSampler D).row a) := by
  rcases a with ⟨x, l, p, i⟩
  apply hasRow_of_push _ _ (P.left x) (P.left_proj x)
    (fun a => packed fun j => addressBit (evalLeft a) l (address l (entry p j)))
  · exact fun a => local_parity (evalLeft a) l p
  · intro j
    simp only [response_packed]
    exact leftAddress_effect P x l _

theorem right_hasRow [CharP F 2] {D : AffineGameReuse.Data X Y k} (P : AffineProjectors D m)
    (hk : 0 < k) (a : RightSample Y F k) : HasRow (variablePOVM P) ((rightSampler D hk).row a) := by
  rcases a with ⟨y, l, p, i⟩
  apply hasRow_of_push _ _ (P.right y) (P.right_proj y)
    (fun a => packed fun j => addressBit (evalRight a) l (address l (entry p j)))
  · exact fun a => local_parity (evalRight a) l p
  · intro j
    simp only [response_packed]
    exact rightAddress_effect P y l _

theorem actualRow_hasRow [CharP F 2] {D : AffineGameReuse.Data X Y k} (P : AffineProjectors D m)
    (o : Outer F) (x : X) (y : Y) (h : Fin (D.width x) → F) (s : Fin k → F)
    (hw : 0 < D.weight x y) : HasRow (variablePOVM P) (actualRow D o x y h s) := by
  apply hasRow_of_push _ _ (P.left x) (P.left_proj x) (comparisonAnswer D o x y h s)
    (comparison_parity D o x y h s)
  intro i
  fin_cases i
  · rfl
  · rfl
  · change OutcomeRelabel.pushPOVM (P.right y) (fun a => tbit (o.1.val * (s ⬝ᵥ extend a))) = _
    rw [P.marginal x y hw, push_comp]
    rfl

theorem comparison_hasRow [CharP F 2] {D : AffineGameReuse.Data X Y k} (P : AffineProjectors D m)
    (hb : ∀ x, D.width x ≤ b) (a : Sample X Y F b k) (ha : 0 < (sampler D hb).mass a) :
    HasRow (variablePOVM P) ((sampler D hb).row a) := by
  rcases a with ⟨o, i, ⟨x, y⟩, h, s⟩
  change HasRow (variablePOVM P) (sendRow D hb o ((x, y), h, s))
  rw [sendRow_eq_actualRow]
  apply actualRow_hasRow P o x y _ s
  by_contra! hn
  have hz := le_antisymm hn (D.nonnegative x y)
  simp only [sampler, ConcreteComparisonVerifier.mass, ComparisonFiberGame.mass,
    ComparisonRowSampling.weight, hz, Rat.cast_zero, zero_mul, zero_div, mul_zero, lt_irrefl] at ha

/-- Perfect completeness for every weighting, including the revised
199/200, 1/400, 1/400 verifier. -/
theorem exists_perfect [CharP F 2] {D : AffineGameReuse.Data X Y k}
    (hb : ∀ x, D.width x ≤ b) (hk : 0 < k) (hm : 0 < m) (P : AffineProjectors D m)
    (c l r : ℝ) (hc : 0 ≤ c) (hl : 0 ≤ l) (hr : 0 ≤ r) (hw : c + l + r = 1) :
    ∃ S : Strategy (ThreeVariableVerifierCore.game (ReweightedVerifierSoundness.mix
      (sampler (F := F) D hb) (leftSampler D) (rightSampler D hk) c l r hc hl hr hw)),
      S.winProbability = 1 := by
  apply sampler_perfect hm (variablePOVM P)
  rintro (i | j | j) hi
  · apply comparison_hasRow P hb
    exact pos_of_mul_pos_right hi hc
  · exact left_hasRow P j
  · exact right_hasRow P hk j

end Papers.LowTotalDegree.BCSHalting.ConcreteVerifierPerfect
