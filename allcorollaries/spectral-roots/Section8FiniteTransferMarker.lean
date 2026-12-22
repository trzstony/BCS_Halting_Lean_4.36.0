import Section8FiniteTransferRootGate

/-! The marker witness of Step 9 is built from the actual selected-corner
signs z_i(1). Only the checked commuting-root and chain identities of
the corner tuple are required. It is not an assumed codeword. -/

noncomputable section
namespace HaltingLCS.SpectralRoots.Section8FiniteTransferMarker

open Papers.LowTotalDegree.BCSHalting
open Filter CenterSignRounding RootSystem
open TracialUnitaryQuotient TracialCenterInvariantL2 TracialCenterSignModule
open TracialInvariantSignCorrection CorrectedCodeRootAction Section8CodeBijection
open AbstractBinarySpanAngle BinaryAdaptedCoordinates BinarySpanTransport CorrectedCodeLinearFamily

variable {I A G : Type} [Fintype I] [Ring A] [Group G] [RootSystem I A G]
variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ n, Fintype (J n)] [∀ n, DecidableEq (J n)]
variable (Z : ∀ n, Atoms (J n) (Fin (dim n)))
variable (φ : G →* GroupQuotient (Ω : Filter ℕ) dim)
variable (hPres : PreservesSigns dim Ω Z φ)

local notation "Q" => GroupQuotient (Ω : Filter ℕ) dim
local notation "ρ" => signAction dim (Ω : Filter ℕ) Z φ hPres
local notation "R[" h "]" => Section8RootModuleReuse.roots (I := I) (A := A) ρ h
local notation "Cj" => conjugateSign dim Ω Z φ hPres

/-- The exact corner identities used in Step 9: roots in other
columns commute, and the product-chain identity uses the overlap of
the coefficient-one table with the selected corner. -/
structure MarkerColumns where
  z : I → A → Q
  sign_one : ∀ i, z i 1 ∈ signSubgroup dim (Ω : Filter ℕ) Z
  other_commute : ∀ i j k (hij : i ≠ j), k ≠ j → ∀ a : A,
    Commute (φ (root i j hij a)) (z k 1)
  chain_one : ∀ i j (hij : i ≠ j) (a : A),
    EJClassTwoAngle.commutator (φ (root i j hij a)) (z j 1) = z i a

/-- Realize the marker data by the spare-column roots in the larger
selected-corner table. Table overlap identifies the small first-block
action with the larger root tuple; the chain and commuting identities
then follow directly from that tuple's RootSystem relations. -/
def ofRootColumn {K H : Type} [Group H] [RootSystem K A H]
    (e : I ↪ K) (star : K) (hs : ∀ i, e i ≠ star)
    (ψ : H →* Q)
    (hOverlap : ∀ i j (hij : i ≠ j) (a : A),
      φ (root i j hij a) = ψ (root (e i) (e j) (e.injective.ne hij) a))
    (hSigns : ∀ i, ψ (root (e i) star (hs i) (1 : A)) ∈ signSubgroup dim (Ω : Filter ℕ) Z) :
    MarkerColumns (I := I) (A := A) dim Ω Z φ where
  z i a := ψ (root (e i) star (hs i) a)
  sign_one := hSigns
  other_commute := by
    intro i j k hij hkj a
    rw [hOverlap]
    exact (root_commute (e i) (e j) (e k) star (e.injective.ne hij) (hs k)
      (e.injective.ne hkj.symm) (hs i).symm a (1 : A)).map ψ
  chain_one := by
    intro i j hij a
    rw [hOverlap]
    have he := congrArg ψ (root_chain (G := H) (e i) (e j) star
      (e.injective.ne hij) (hs j) (hs i) a (1 : A))
    simpa only [EJClassTwoAngle.commutator,map_mul,map_inv,mul_one] using he

variable (Zc : MarkerColumns (I := I) (A := A) dim Ω Z φ)

def signAt (i : I) : Signs dim Ω Z := ⟨Zc.z i 1,Zc.sign_one i⟩

omit [Fintype I] in
theorem selected_update {i j : I} (hij : i ≠ j) (a : A) :
    φ (root i j hij a) * Zc.z j 1 * (φ (root i j hij a))⁻¹ = Zc.z i a * Zc.z j 1 := by
  calc
    _ = EJClassTwoAngle.commutator (φ (root i j hij a)) (Zc.z j 1) * Zc.z j 1 := by unfold EJClassTwoAngle.commutator; group
    _ = _ := by rw [Zc.chain_one]

/-- The literal h_i=z_i(1) tuple is a Good tuple in the actual
root-tested coordinate module, as required by Step 9. -/
def markerCode (hCard : 4 ≤ Fintype.card I) : code (R[hCard]) := by
  let h (i : I) : SignModule dim (Ω : Filter ℕ) Z := Additive.ofMul (signAt dim Ω Z φ Zc i)
  refine ⟨h,⟨?_,?_⟩⟩
  · intro i j k hij hkj a
    change Section8RootModuleReuse.actionRoot (A := A) ρ i j a (h k) = h k
    rw [Section8RootModuleReuse.actionRoot_offDiagonal (A := A) ρ i j hij]
    apply Subtype.ext
    change φ (root i j hij a) * Zc.z k 1 * (φ (root i j hij a))⁻¹ = Zc.z k 1
    rw [(Zc.other_commute i j k hij hkj a).eq,mul_assoc,mul_inv_cancel,mul_one]
  · intro i j hij
    change Section8RootModuleReuse.actionRoot (A := A) ρ i j 1 (h j) = h j + h i
    rw [Section8RootModuleReuse.actionRoot_offDiagonal (A := A) ρ i j hij]
    apply Subtype.ext
    change φ (root i j hij (1 : A)) * Zc.z j 1 * (φ (root i j hij (1 : A)))⁻¹ = Zc.z j 1 * Zc.z i 1
    rw [selected_update dim Ω Z φ Zc hij 1]
    exact congrArg Subtype.val (mul_comm (signAt dim Ω Z φ Zc i) (signAt dim Ω Z φ Zc j))

theorem evaluate_markerCode (hCard : 4 ≤ Fintype.card I) (i : I) :
    (evaluate (R[hCard]) i (markerCode dim Ω Z φ hPres Zc hCard)).toMul =
      signAt dim Ω Z φ Zc i := rfl

theorem marker_equivariant [DecidableEq I]
    (B : BinaryLift (I := I) (A := A) (G := G))
    (hCard : 4 ≤ Fintype.card I) (M : (Matrix I I (ZMod 2))ˣ) (v : Columns (I := I)) :
    let x := markerCode dim Ω Z φ hPres Zc hCard
    ρ (B.hom M) (extend x.val v) = extend x.val (linearOfUnit M v) :=
  binary_equivariant B ρ hCard _ (markerCode dim Ω Z φ hPres Zc hCard).property M v

/-- Step 9 detects the actual marked element from z_i(w)≠1, using the
particular codeword just constructed from the z_i(1) signs. -/
theorem detect_markerCode (hCard : 4 ≤ Fintype.card I)
    {i j : I} (hij : i ≠ j) (w : A) (hW : Zc.z i w ≠ 1) :
    Cj (root i j hij w)
      ((evaluate (R[hCard]) j (markerCode dim Ω Z φ hPres Zc hCard)).toMul) ≠
        (evaluate (R[hCard]) j (markerCode dim Ω Z φ hPres Zc hCard)).toMul := by
  intro he
  have hg := congrArg Subtype.val he
  change φ (root i j hij w) * Zc.z j 1 * (φ (root i j hij w))⁻¹ = Zc.z j 1 at hg
  have hh := Zc.chain_one i j hij w
  unfold EJClassTwoAngle.commutator at hh
  rw [hg,mul_inv_cancel] at hh
  exact hW hh.symm

/-- The recovered i-th sign under the marked endomorphism is exactly
z_i(w), not just another detectable sign. -/
theorem evaluate_marker_action (hCard : 4 ≤ Fintype.card I)
    {i j : I} (hij : i ≠ j) (w : A) :
    ((evaluate (R[hCard]) i (representation (R[hCard]) w
      (markerCode dim Ω Z φ hPres Zc hCard))).toMul).val = Zc.z i w := by
  have h := signAt_root_op dim Ω Z φ hPres hCard w (markerCode dim Ω Z φ hPres Zc hCard) hij
  have hV := congrArg Subtype.val h
  change _ = (φ (root i j hij w) * Zc.z j 1 * (φ (root i j hij w))⁻¹) * Zc.z j 1 at hV
  have hs := sign_square dim (Ω : Filter ℕ) Z (Zc.sign_one j)
  rw [selected_update dim Ω Z φ Zc hij w,mul_assoc,hs,mul_one] at hV
  exact hV

theorem marked_endomorphism_nonzero (hCard : 4 ≤ Fintype.card I)
    {i j : I} (hij : i ≠ j) (w : A) (hW : Zc.z i w ≠ 1) :
    representation (R[hCard]) w ≠ 0 :=
  Section8FiniteTransferRootGate.changed_sign_detects dim Ω Z φ hPres hCard hij w
    (markerCode dim Ω Z φ hPres Zc hCard)
    (detect_markerCode dim Ω Z φ hPres Zc hCard hij w hW)

section MarkedTransfer

open Section8FiniteTransfer Section8FiniteTransferTiling TracialFiniteCodeLists
open HaltingLCS.DesignatedCorner

variable [DecidableEq I]
variable (B : BinaryLift (I := I) (A := A) (G := G))
variable (T : ℕ → Wang.TileSet)
variable (W : ∀ n, Submodule (ZMod 2) (Free (TilingGenerator (T n).length)))
variable (hOne : ∀ n, (1 : Free (TilingGenerator (T n).length)) ∈ W n)
variable [∀ n, One (W n)]
variable (hCard : 4 ≤ Fintype.card I) {i j : I} (hij : i ≠ j)
variable (L : Coefficients (A := A) (dim := dim) (Ω := Ω) (φ := φ) (fun n => W n) i j hij)

set_option maxHeartbeats 2500000 in
theorem eventually_periodic_from_marker
    (P : Transport dim Ω φ i j B)
    (D : Spec dim Ω Z (code (R[hCard])))
    (hD : D.code = readAt (I := I) (A := A) dim Ω Z φ hPres hCard i)
    (hd : ∀ᶠ n in (Ω : Filter ℕ), 0 < dim n)
    (mark : ∀ n, Finset (Fin (T n).length))
    (hOnes : ∀ n, (1 : W n) = ⟨1,hOne n⟩)
    (hRel : ∀ n p, p ∈ tilingRelators (T n) → GateSupported (W n) p)
    (hMark : ∀ n, GateSupported (W n) (markExpression (mark n)))
    (hGate : ∀ g : ∀ n, Option (ProductGate (W n)),
        φ (root i j hij (L.limit (fun n => (g n).elim 0 (output (W n))))) =
          φ (root i j hij
            (L.limit (fun n => (g n).elim 0 (left (W n))) *
             L.limit (fun n => (g n).elim 0 (right (W n))))))
    (hKill : ∀ p : ∀ n, Option {p // p ∈ tilingRelators (T n)},
      φ (root i j hij (L.limit (relLabel T W p))) = 1)
    (hW : Zc.z i (L.limit (markedLabel T W mark)) ≠ 1) :
    ∀ᶠ n in (Ω : Filter ℕ), HasDesignatedPeriodicTiling (T n) (mark n) :=
  Section8FiniteTransferRootGate.eventually_periodic_of_corner_roots
    (B := B) (dim := dim) (Ω := Ω) (J := J) (Z := Z) (φ := φ) (hPres := hPres)
    (T := T) (W := W) (hOne := hOne) (hCard := hCard) (hij := hij) (L := L)
    (P := P) D hD hd mark hOnes hRel hMark hGate hKill _ 
    (detect_markerCode dim Ω Z φ hPres Zc hCard hij (L.limit (markedLabel T W mark)) hW)

end MarkedTransfer
end HaltingLCS.SpectralRoots.Section8FiniteTransferMarker
