import Section8FiniteTransferDefect
import Section8CodeBijection
import Papers.LowTotalDegree.BCSHalting.TracialFiniteCodeLists
import Papers.LowTotalDegree.BCSHalting.HaltingLCSFiniteActionTransfer

/-! The actual rounded center signs realize the finite equivalence
classes and the two-round scalar operations of Step 10. The earlier
finite list and class-module theorems are used as readout, not as
assumptions of a finite model. -/

noncomputable section
namespace HaltingLCS.SpectralRoots.Section8FiniteTransfer

open Papers.LowTotalDegree.BCSHalting
open Filter Matrix CenterSignRounding RootSystem AbstractBinarySpanAngle AbstractColumnStabilizer
open BinaryAdaptedCoordinates BinarySpanTransport BinaryBLRRows
open TracialUnitaryQuotient TracialCenterInvariantL2 TracialCenterSignModule TracialCenterHamming
open TracialCenterHammingMetric TracialHilbertAction HilbertSubgroupProjection
open TracialFiniteSignLimit TracialRoundedSignAction TracialInvariantSignCorrection
open Section8TracialOrbit Section8Correction Section8CodeBijection Section8FiniteTransferDefect
open CorrectedCodeRootAction TracialFiniteCodeLists FiniteClassModule

variable {I A G : Type} [Fintype I] [DecidableEq I]
variable [Ring A] [CharP A 2] [Algebra (ZMod 2) A] [Group G] [RootSystem I A G]
variable (B : BinaryLift (I := I) (A := A) (G := G))
variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ n, Fintype (J n)] [∀ n, DecidableEq (J n)]
variable (Z : ∀ n, Atoms (J n) (Fin (dim n)))
variable (φ : G →* GroupQuotient (Ω : Filter ℕ) dim)
variable (hPres : PreservesSigns dim Ω Z φ)

local notation "V" => Columns (I := I)
local notation "e[" i "]" => (Pi.single i (1 : ZMod 2) : V)
local notation "ρ" => signAction dim (Ω : Filter ℕ) Z φ hPres
local notation "R[" h "]" => Section8RootModuleReuse.roots (I := I) (A := A) ρ h
local notation "Signsₗ" => Signs dim Ω Z
local notation "U[" n "]" => unitary (Matrix (Fin (dim n)) (Fin (dim n)) ℂ)
local notation "d" => hamming dim Ω Z
local notation "actₛ" => conjugateSign dim Ω Z φ hPres
local notation "δ" => Section8TracialOrbit.defect B dim Ω Z φ hPres

omit [DecidableEq I] [CharP A 2] [Algebra (ZMod 2) A] in
def readAt (hCard : 4 ≤ Fintype.card I) (i : I) : Multiplicative (code (R[hCard])) →* Signsₗ where
  toFun x := (evaluate (R[hCard]) i x.toAdd).toMul
  map_one' := rfl
  map_mul' _ _ := rfl

omit [CharP A 2] [Algebra (ZMod 2) A] in
theorem readAt_code (hCard : 4 ≤ Fintype.card I) (i : I) (x : code (R[hCard])) :
    Code B dim Ω Z φ hPres (basis_ne_zero i)
      (readAt (A := A) dim Ω Z φ hPres hCard i (Multiplicative.ofAdd x)) := by
  change _ ∈ {a | Code B dim Ω Z φ hPres (basis_ne_zero i) a}
  rw [← (code_bijection B dim Ω Z φ hPres hCard i).2]
  exact ⟨x,rfl⟩

omit [CharP A 2] in
theorem eta_zero_of_fixed (hd : ∀ᶠ n in (Ω : Filter ℕ), 0 < dim n)
    (i : I) (E : Submodule (ZMod 2) A) (x : Signsₗ)
    (hx : Fixed B dim Ω Z φ e[i] x) : eta dim Ω Z φ hPres i E x = 0 := by
  let _ := hammingMetric dim Ω Z hd
  refine le_antisymm ?_ (eta_nonneg_and_test dim Ω Z φ hPres hd i E x).1
  unfold eta
  refine csSup_le ⟨0,Set.mem_insert _ _⟩ ?_
  rintro v (rfl | ⟨j,k,hjk,hki,a,_,rfl⟩)
  · exact le_rfl
  · have hg : root j k hjk a ∈ spanStabilizer B (line e[i]) := by
      change root j k hjk a ∈ spanStabilizer B (Section8OrbitTransport.line e[i])
      rw [Section8CodeIdentification.actual_line_basis_stabilizer B i]
      exact outside_of_root hjk (fun h => hki (Set.mem_singleton_iff.mp h)) a
    have he : actₛ (root j k hjk a) x = x := Subtype.ext (hx _ hg)
    rw [he]
    exact (dist_self x).le

omit [CharP A 2] [Algebra (ZMod 2) A] in
theorem pair_eq (i : I) (b : V) (hb : b ≠ 0) (hSum : e[i]+b ≠ 0) (x : Signsₗ) :
    let T := transports (basis_ne_zero i)
    pairDefect dim Ω Z φ hPres
      (B.hom (T.mat e[i])) (B.hom (T.mat b)) (B.hom (T.mat (e[i]+b))) x =
      δ (basis_ne_zero i) x e[i] b := by
  unfold pairDefect Section8TracialOrbit.defect
  rw [orbit_eq_of_nonzero B dim Ω Z φ hPres _ x (basis_ne_zero i),
    orbit_eq_of_nonzero B dim Ω Z φ hPres _ x hb,
    orbit_eq_of_nonzero B dim Ω Z φ hPres _ x hSum]

set_option maxHeartbeats 2600000 in
def spec (hΩ : (Ω : Filter ℕ) ≤ atTop)
    (hr : 10 ^ (12 : ℕ) ≤ Fintype.card I) (hCard : 4 ≤ Fintype.card I)
    (hErg : centerSpace dim Ω Z ⊓ fixed (tracialIso dim Ω φ) ⊤ ≤ ℂ ∙ coeL2 dim Ω 1)
    (hd : ∀ᶠ n in (Ω : Filter ℕ), 0 < dim n)
    (i : I) (b : V) (hb : b ≠ 0) (hSum : e[i]+b ≠ 0)
    (hAB : LinearIndependent (ZMod 2) ![e[i],b])
    (E : Submodule (ZMod 2) A)
    (hOne : (1 : A) ∈ E) (hGen : Algebra.adjoin (ZMod 2) (E : Set A) = ⊤)
    {T : ℕ → Type} [∀ n, Fintype (T n)] [∀ n, Nonempty (T n)]
    (tests : VaryingTests dim Ω φ i E T)
    (O : let P := transports (basis_ne_zero i)
      OrbitReps dim Ω φ (B.hom (P.mat e[i])) (B.hom (P.mat b)) (B.hom (P.mat (e[i]+b)))) :
    Spec dim Ω Z (code (R[hCard])) := by
  let K := 100 + 1204 * Section8CorrectionReuse.columnConstant ({i} : Set I) ^ 2
  have hk : 0 ≤ K := by dsimp [K]; positivity
  exact
    { code := readAt (A := A) dim Ω Z φ hPres hCard i
      defect := fun n x => finiteEta Z tests n x + finiteRho Z O n x
      limitDefect := fun x => eta dim Ω Z φ hPres i E x + δ (basis_ne_zero i) x e[i] b
      defect_nonneg := fun n x => add_nonneg (finiteEta_nonneg Z tests n x) (finiteRho_nonneg Z O n x)
      defect_zero := fun n => by rw [finiteEta_zero, finiteRho_zero, add_zero]
      defect_limit := fun x => by
        have h := (finiteEta_limit Z hPres tests hd x).add (finiteRho_limit Z hPres O x)
        rw [pair_eq B dim Ω Z φ hPres i b hb hSum] at h
        exact h
      limitDefect_zero := fun x => by
        let y := readAt (A := A) dim Ω Z φ hPres hCard i (Multiplicative.ofAdd x)
        have hCode := readAt_code B dim Ω Z φ hPres hCard i x
        rw [eta_zero_of_fixed B dim Ω Z φ hPres hd i E y hCode.1,
          ((code_iff_reference B dim Ω Z φ hPres hd (basis_ne_zero i) hAB y).1 hCode).2, add_zero]
      sep := fun x y hxy => by
        have hne := fun he => hxy ((code_bijection B dim Ω Z φ hPres hCard i).1 he)
        have hbne : e[i] ≠ b := by
          intro he
          exact hSum (by rw [← he, BinaryBLRRows.add_self])
        exact (separated B dim Ω Z φ hPres hr hErg hd (basis_ne_zero i) hb hbne hSum
          (readAt_code B dim Ω Z φ hPres hCard i x) (readAt_code B dim Ω Z φ hPres hCard i y) hne).1
      K := K
      K_nonneg := hk
      correct := fun x => by
        obtain ⟨y, hy, hn⟩ := correct_to_code B dim Ω Z φ hPres hΩ hr hErg hd i
          hb hSum hAB E hOne hGen x
        obtain ⟨z, hz⟩ := (show y ∈ Set.range
          (fun z : code (R[hCard]) => (evaluate (R[hCard]) i z).toMul) from by
            rw [(code_bijection B dim Ω Z φ hPres hCard i).2]; exact hy)
        refine ⟨z,?_⟩
        change d x ((evaluate (R[hCard]) i z).toMul) ≤ _
        exact (show (evaluate (R[hCard]) i z).toMul = y from hz).symm ▸ hn
      cutoff := (1 / 100) / (K + 1)
      cutoff_pos := div_pos (by norm_num) (by positivity)
      cutoff_small := by
        rw [← mul_div_assoc]
        apply (div_le_iff₀ (show 0 < K+1 by positivity)).2
        linarith }

variable {B dim Ω Z φ hPres}

structure Coefficients (A₀ : ℕ → Type) [∀ n, AddCommGroup (A₀ n)] [∀ n, One (A₀ n)]
    (i j : I) (hij : i ≠ j) where
  limit : (∀ n, A₀ n) →+ A
  one : limit (fun _ => 1) = 1
  unitAt : ∀ n, A₀ n → U[n]
  root_lift : ∀ a : ∀ n, A₀ n,
    TracialUnitaryQuotient.q Ω dim (fun n => unitAt n (a n)) = φ (root i j hij (limit a))

variable (dim Ω φ) in
structure Transport (i j : I) (B : BinaryLift (I := I) (A := A) (G := G)) where
  mat : (Matrix I I (ZMod 2))ˣ
  maps : linearOfUnit mat e[i] = e[j]
  unit : Seqs dim
  lift : TracialUnitaryQuotient.q Ω dim unit = φ (B.hom mat)

variable (hCard : 4 ≤ Fintype.card I) {i j : I} (hij : i ≠ j)
variable {A₀ : ℕ → Type} [∀ n, AddCommGroup (A₀ n)] [∀ n, One (A₀ n)]
variable (L : Coefficients (A := A) (dim := dim) (Ω := Ω) (φ := φ) A₀ i j hij)
variable (P : Transport dim Ω φ i j B)

def rawOp (n : ℕ) (a : A₀ n) (x : J n → ZMod 2) : J n → ZMod 2 :=
  let v := roundAction dim Z n (P.unit n) x
  roundAction dim Z n (L.unitAt n a) v + v

omit [CharP A 2] [Algebra (ZMod 2) A] in
set_option maxHeartbeats 1700000 in
theorem point_rawOp (a : ∀ n, A₀ n) (x : ∀ n, J n → ZMod 2) (c : code (R[hCard]))
    (hx : point dim Ω Z x = readAt (A := A) dim Ω Z φ hPres hCard i (Multiplicative.ofAdd c)) :
    point dim Ω Z (fun n => rawOp (Z := Z) hij L P n (a n) (x n)) =
      readAt (A := A) dim Ω Z φ hPres hCard i
        (Multiplicative.ofAdd (representation (R[hCard]) (L.limit a) c)) := by
  let v n := roundAction dim Z n (P.unit n) (x n)
  have hv := point_roundAction dim Ω Z φ hPres _ _ P.lift x
  have hExt := binary_equivariant B ρ hCard c.val c.property P.mat e[i]
  rw [P.maps, extend_basis, extend_basis] at hExt
  have hj : point dim Ω Z v = (evaluate (R[hCard]) j c).toMul := by
    change point dim Ω Z v = _ at hv
    rw [hx] at hv
    exact hv.trans (congrArg Additive.toMul hExt)
  have ho := point_roundAction dim Ω Z φ hPres _ _ (L.root_lift a) v
  change point dim Ω Z ((fun n => roundAction dim Z n (L.unitAt n (a n)) (v n)) + v) = _
  rw [point_mul, ho, hj]
  exact (signAt_root_op dim Ω Z φ hPres hCard (L.limit a) c hij).symm

def opTransfer (D : TracialFiniteCodeLists.Spec dim Ω Z (code (R[hCard])))
    (hD : D.code = readAt (I := I) (A := A) dim Ω Z φ hPres hCard i)
    (hd : ∀ᶠ n in (Ω : Filter ℕ), 0 < dim n) : HaltingLCSFiniteActionTransfer.OpTransfer
    (S := fun n => D.low n) (C := code (R[hCard])) (D.data hd) A₀ where
  coord n a c := ⟦D.enter n (rawOp (Z := Z) hij L P n a ((D.data hd).minRepresentative c).val)⟧
  limit := (representation (R[hCard])).toAddMonoidHom.comp L.limit
  read_coord := by
    intro a c
    apply D.read_of_raw hd _ (representation (R[hCard]) (L.limit a) (read (D.data hd) c))
    rw [hD]
    apply point_rawOp hCard hij L P a
    rw [← hD]
    exact D.point_representative hd c
  limit_one := by change representation (R[hCard]) (L.limit (fun _ => 1)) = _; rw [L.one,map_one]

omit [CharP A 2] [Algebra (ZMod 2) A] in
theorem op_never_fallback (D : TracialFiniteCodeLists.Spec dim Ω Z (code (R[hCard])))
    (hD : D.code = readAt (I := I) (A := A) dim Ω Z φ hPres hCard i)
    (hd : ∀ᶠ n in (Ω : Filter ℕ), 0 < dim n) :
    ∀ᶠ n in (Ω : Filter ℕ), ∀ (a : A₀ n) (c : (D.data hd).Class n),
      D.defect n (rawOp (Z := Z) hij L P n a ((D.data hd).minRepresentative c).val) ≤ D.cutoff := by
  let _ (n : ℕ) : Nonempty ((D.data hd).Class n) := ⟨⟦D.low_zero n⟧⟩
  have h : ∀ᶠ n in (Ω : Filter ℕ), ∀ p : A₀ n × (D.data hd).Class n,
      D.defect n (rawOp (Z := Z) hij L P n p.1 ((D.data hd).minRepresentative p.2).val) ≤ D.cutoff := by
    apply FiniteCodeClasses.eventually_all_of_sections
    intro p
    let a n := (p n).1
    let c n := ((D.data hd).minRepresentative (p n).2).val
    have hPt := point_rawOp hCard hij L P a c _ (by rw [← hD]; exact D.point_representative hd _)
    rw [← hD] at hPt
    exact D.enter_never_fallback _ (hPt ▸ D.limitDefect_zero _)
  exact h.mono fun _ h a c => h (a,c)

end HaltingLCS.SpectralRoots.Section8FiniteTransfer
