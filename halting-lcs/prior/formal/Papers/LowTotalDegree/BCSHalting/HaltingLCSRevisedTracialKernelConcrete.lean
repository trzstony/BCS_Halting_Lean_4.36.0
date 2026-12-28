module

public import Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelHonest
public import Papers.LowTotalDegree.BCSHalting.HaltingLCSRevisedTracialKernelLineWiring
import Mathlib.Tactic

/-! The mathematical ordered-slot verifier for a matrix kernel, with
literal robust proximity and no native-emitter claim. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSRevisedTracialKernel

open HaltingLCSKernelSampler
open Finset MvPolynomial CVY CVY.Weighted HaltingLCSCodeView
open HaltingLCSKernelCurveCorrection (Slot relDist proofWord proofLink read readLink)
open scoped BigOperators

variable {F B I : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype B] [Nonempty B]
    [Algebra Bit F] [Fintype I] {n m p h : ℕ}

structure ConcreteData (F B I : Type) [Field F] [Fintype F] [DecidableEq F] [Fintype B]
    [Nonempty B] [Algebra Bit F] [Fintype I] (n m p h : ℕ) where
  grid : Fin h ↪ F
  gamma : HonestTag m ↪ F
  nodes : Fin p ↪ F
  order : Fin p ≃ PartialSlot (Fin h) m
  row : I ↪ Grid h m
  col : Fin n ↪ Grid h m
  matrix : I → Fin n → Bit
  encode : B → F →ₗ[Bit] Bit
  lambda : F →ₗ[Bit] Bit
  lambda_one : lambda 1 = 1
  bit : Bit → Bool
  bit_injective : Function.Injective bit
  half : ∀ x y, x ≠ y →
    2 * hammingDist (fun b => bit (encode b x)) (fun b => bit (encode b y)) = Fintype.card B
  punctured : p < Fintype.card F
  degree_room : 2 * (honestDegree h m * p) ≤ Fintype.card F - p
  link_room : 2 * honestDegree h m ≤ Fintype.card F - 1
  detect_room : 4 * honestDegree h m ≤ Fintype.card F
  line_room : 3200 * (honestDegree h m + 1) ≤ Fintype.card F ∨
    (max (m+m+1) (2*honestDegree h m+1) ≤ Fintype.card F ∧ (honestDegree h m+1)^2 ≤ 2*Fintype.card F)

variable (D : ConcreteData F B I n m p h)

def ConcreteData.linkNode (_D : ConcreteData F B I n m p h) : Fin 1 → F :=
  fun _ => 0

theorem ConcreteData.link_injective : Function.Injective D.linkNode := fun _ _ _ => Subsingleton.elim _ _

def ConcreteData.coeff (D : ConcreteData F B I n m p h) : RowCol F m :=
  honestCoef D.grid D.row D.col D.matrix

theorem ConcreteData.coeff_degree : D.coeff.totalDegree ≤ honestDegree h m := by
  have hb := matrixInterpolate_degree D.grid (paddedMatrix (F := F) D.row D.col D.matrix)
  refine hb.trans ?_
  unfold honestDegree
  rw [show 3 * m * (h - 1) = 2 * m * (h - 1) + m * (h - 1) by ring]
  omega

def ConcreteData.pointList (D : ConcreteData F B I n m p h) :
    Pt F (m + m) → Fin p → Pt F ((m + m) + 1) :=
  indexedPartial D.grid (D.gamma (.inl ())) (D.gamma ∘ Sum.inr) D.order

def ConcreteData.checkSpace (D : ConcreteData F B I n m p h) (j : Pt F (m + m)) :
    Submodule Bit (Fin p → F) :=
  (partialSpace (A := Fin h) (eval j D.coeff)).comap
    (LinearMap.pi fun s => LinearMap.proj (D.order.symm s))

def ConcreteData.inputLocation (D : ConcreteData F B I n m p h) (a : Fin n) :
    Pt F ((m + m) + 1) :=
  tagged (D.gamma (.inl ())) 0 (D.grid ∘ D.col a)

omit [Field F] [Fintype B] [Algebra Bit F] in
private theorem slot_nonempty {u : ℕ} (nodes : Fin u → F) (hn : Function.Injective nodes)
    (hp : u < Fintype.card F) : Nonempty (Slot (B := B) nodes) := by
  have hcard : 0 < (ProjectionPCPCurves.outside nodes).card := by
    rw [ProjectionPCPCurves.card_outside nodes hn]
    exact Nat.sub_pos_of_lt hp
  exact ⟨⟨(card_pos.mp hcard).choose,
    (card_pos.mp hcard).choose_spec⟩, Classical.choice inferInstance⟩

theorem ConcreteData.positive (q : Query F (Pt F (m + m)) ((m + m) + 1) n) :
    Nonempty (Slots (B := B) D.nodes D.linkNode q) := by
  rcases q with l | ⟨j,w⟩ | ⟨j,w⟩
  · change Nonempty (l.val × B)
    exact ⟨RecoveryLineExtension.parameterEquiv l 0, Classical.choice inferInstance⟩
  · exact slot_nonempty D.nodes D.nodes.injective D.punctured
  · exact ⟨.inl (Classical.choice (slot_nonempty D.linkNode D.link_injective Fintype.one_lt_card))⟩

def ConcreteData.viewData (D : ConcreteData F B I n m p h) :
    ViewData F B (Pt F (m + m)) n ((m + m) + 1) p where
  nodes := D.nodes
  points := D.pointList
  checks := D.checkSpace
  linkNode := D.linkNode
  location := D.inputLocation
  degree := honestDegree h m
  encode := D.encode
  lambda := D.lambda
  coordinate := lineCoord
  positive := D.positive

theorem ConcreteData.coeff_grid (i : I) (a : Fin n) :
    eval (Fin.addCases (D.grid ∘ D.row i) (D.grid ∘ D.col a)) D.coeff =
      algebraMap Bit F (D.matrix i a) := by
  rw [ConcreteData.coeff, honestCoef, eval_matrixInterpolate_grid D.grid D.grid.injective,
    paddedMatrix_row, paddedInput_at]

theorem ConcreteData.coeff_pad (i : I) (b : Grid h m) (hb : b ∉ Set.range D.col) :
    eval (Fin.addCases (D.grid ∘ D.row i) (D.grid ∘ b)) D.coeff = 0 := by
  rw [ConcreteData.coeff, honestCoef, eval_matrixInterpolate_grid D.grid D.grid.injective,
    paddedMatrix_row, paddedInput_off _ _ _ hb]

def concreteConstant : ℝ := 48 * (1 + (HaltingLCSRevisedTracial.exceptionalIncidences : ℝ))

/-- Full mathematical robust proximity of the concrete ordered-slot
sampler, under the stated finite field room bounds. -/
theorem concreteRobust (C : Submodule Bit (Word n)) (μ : PMF (Fin n))
    (hC : ∀ y : Word n, (∀ i, (∑ a, D.matrix i a * y a) = 0) → y ∈ C) :
    Robust D.viewData.views (law (by omega) μ) C μ D.viewData.inputNames concreteConstant := by
  classical
  intro table
  let S := D.viewData
  let R : ℝ := HaltingLCSRevisedTracial.exceptionalIncidences
  let v (q : Query F (Pt F (m + m)) ((m + m) + 1) n) :=
    viewDistance S.views q (HaltingLCSCodeView.restrict S.views q table)
  obtain ⟨Q,hQ,hrepair⟩ := closestLineRepair S table rfl D.bit D.bit_injective
    (by omega) D.line_room D.half
  choose cand hcd hcl hcw using closestPartial_exists S table
  choose lnk hld hlw using closestLink_exists S table
  have hp (j w) :
      relDist (read D.nodes (D.pointList j) w (fun z b => D.bit (typedProof table z b)))
        (proofWord D.nodes (fun y b => D.bit (D.encode b y)) (cand j w)) = v (.inr (.inl (j,w))) := by
    dsimp only [v]
    rw [← closestWord_distance S table (.inr (.inl (j,w))) D.bit D.bit_injective]
    congr 1
    funext s
    exact congrArg D.bit (congrFun (hcw j w) s)
  have hl (j w) : relDist
      (readLink D.linkNode (fun _ => D.inputLocation j) w
        (fun z b => D.bit (typedProof table z b)) (D.bit (typedInput table j)))
      (proofLink D.linkNode (fun y b => D.bit (D.encode b y)) (D.bit ∘ D.lambda) (D.linkNode 0)
        (lnk j w)) = v (.inr (.inr (j,w))) := by
    dsimp only [v]
    rw [← closestWord_distance S table (.inr (.inr (j,w))) D.bit D.bit_injective]
    congr 1
    · funext s
      cases s <;> rfl
    · funext s
      cases s with
      | inl a => exact congrArg D.bit (congrFun (hlw j w) (.inl a))
      | inr a => exact congrArg D.bit (congrFun (hlw j w) (.inr a))
  have hv : 0 ≤ (𝔼 l : Line F ((m + m) + 1), v (.inl l)) := by
    apply expect_nonneg
    intro l _
    exact expect_nonneg fun s _ => by unfold mismatch; split <;> norm_num
  have hq' := quantitative_core D.grid (D.gamma (.inl ())) (D.gamma ∘ Sum.inr)
    D.order D.nodes D.nodes.injective D.punctured D.degree_room D.detect_room
    D.linkNode D.link_injective Fintype.one_lt_card D.link_room
    D.coeff D.coeff_degree Q hQ (fun z b => D.bit (typedProof table z b))
    (fun y b => D.bit (D.encode b y)) D.half cand hcd hcl lnk hld
    D.matrix D.col (fun i => D.grid ∘ D.row i) D.lambda D.coeff_grid D.coeff_pad
    D.bit D.bit_injective C (typedInput table) μ hC hv (by positivity : 0 ≤ R) hrepair
  change inputDistance C μ (typedInput table) ≤ concreteConstant *
    (((𝔼 l : Line F ((m + m) + 1), v (.inl l)) +
      (𝔼 j : Pt F (m + m), 𝔼 w : Pt F ((m + m) + 1),
        relDist (read D.nodes (D.pointList j) w (fun z b => D.bit (typedProof table z b)))
          (proofWord D.nodes (fun y b => D.bit (D.encode b y)) (cand j w))) +
      bitRealExpect μ (fun j => 𝔼 w : Pt F ((m + m) + 1), relDist
        (readLink D.linkNode (fun _ => D.inputLocation j) w
          (fun z b => D.bit (typedProof table z b)) (D.bit (typedInput table j)))
        (proofLink D.linkNode (fun y b => D.bit (D.encode b y)) (D.bit ∘ D.lambda) (D.linkNode 0)
          (lnk j w)))) / 3) at hq'
  change inputDistance C μ (typedInput table) ≤ concreteConstant *
    bitRealExpect (law (by omega : 1 ≤ (m + m) + 1) μ) v
  rw [law_exact]
  simpa only [hp, hl] using hq' 

end Papers.LowTotalDegree.BCSHalting.HaltingLCSRevisedTracialKernel

#print axioms Papers.LowTotalDegree.BCSHalting.HaltingLCSRevisedTracialKernel.concreteRobust
