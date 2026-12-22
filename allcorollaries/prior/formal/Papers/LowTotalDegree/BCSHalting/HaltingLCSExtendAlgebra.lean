module

public import Papers.LowTotalDegree.BCSHalting.HaltingLCSExtendWords
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.Group.IsCommutative
import Mathlib.Tactic

/-! Extend the checked monomial roots additively to the binary free
associative algebra. The ambient target remains an arbitrary group. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSExtendWords.Base

open HaltingLCSExtendSplits
open scoped commutatorElement IsMulCommutative

variable {G I E S : Type*} [Group G] {K : Geometry I} (D : Base K E S G)

/-- Monoid algebra on words: the free associative binary algebra. -/
abbrev BinaryAlgebra (S : Type*) := MonoidAlgebra (ZMod 2) (FreeMonoid S)

def oneWord (w : FreeMonoid S) : BinaryAlgebra S := MonoidAlgebra.single w 1

def rootSubgroup (i j : I) : Subgroup G := Subgroup.closure (Set.range (D.entry i j))

theorem rootSubgroup_comm {i j : I} (hij : K.Allowed i j) :
    IsMulCommutative (D.rootSubgroup i j) := by
  apply Subgroup.isMulCommutative_closure
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ _
  exact D.entry_commute hij hij ⟨hij.1, Ne.symm hij.1⟩ u v

theorem rootSubgroup_square {i j : I} (hij : K.Allowed i j)
    (x : D.rootSubgroup i j) : x * x = 1 := by
  let _ := D.rootSubgroup_comm hij
  rcases x with ⟨x, hx⟩
  apply Subtype.ext
  change x * x = 1
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨w, rfl⟩ := hx
    exact D.entry_square hij w
  | one => simp
  | mul x y hx hy ihx ihy =>
    have hc : Commute x y := by
      have h : (⟨x, hx⟩ : D.rootSubgroup i j) * ⟨y, hy⟩ =
          (⟨y, hy⟩ : D.rootSubgroup i j) * ⟨x, hx⟩ := mul_comm' _ _
      exact congrArg Subtype.val h
    simpa [pow_two, ihx, ihy] using hc.mul_pow 2
  | inv x hx ih => simpa using congrArg Inv.inv ih

def rootAtom (i j : I) (w : FreeMonoid S) : Additive (D.rootSubgroup i j) :=
  Additive.ofMul ⟨D.entry i j w.toList, Subgroup.subset_closure ⟨w.toList, rfl⟩⟩

def rootAdd {i j : I} (hij : K.Allowed i j) :
    BinaryAlgebra S →+ Additive (D.rootSubgroup i j) := by
  letI := D.rootSubgroup_comm hij
  letI : Module (ZMod 2) (Additive (D.rootSubgroup i j)) :=
    AddCommMonoid.zmodModule fun x => by
      change x.toMul ^ 2 = 1
      simpa [pow_two] using D.rootSubgroup_square hij x.toMul
  exact (Finsupp.linearCombination (ZMod 2) (D.rootAtom i j)).toAddMonoidHom.comp
    MonoidAlgebra.coeffAddEquiv.toAddMonoidHom

/-- The additive extension into the abstract group, with the multiplicative
target viewed additively solely to use the additive homomorphism API. -/
def poly {i j : I} (hij : K.Allowed i j) : BinaryAlgebra S →+ Additive G :=
  (D.rootSubgroup i j).subtype.toAdditive.comp (D.rootAdd hij)

@[simp] theorem poly_word {i j : I} (hij : K.Allowed i j) (w : FreeMonoid S) :
    ((D.poly hij) (oneWord w)).toMul = D.entry i j w.toList := by
  let _ := D.rootSubgroup_comm hij
  let _ : Module (ZMod 2) (Additive (D.rootSubgroup i j)) :=
    AddCommMonoid.zmodModule fun x => by
      change x.toMul ^ 2 = 1
      simpa [pow_two] using D.rootSubgroup_square hij x.toMul
  unfold poly rootAdd oneWord
  change (Finsupp.linearCombination (ZMod 2) (D.rootAtom i j)
    (Finsupp.single w 1)).toMul.val = _
  rw [Finsupp.linearCombination_single, one_smul]
  rfl

@[simp] theorem poly_zero {i j : I} (hij : K.Allowed i j) :
    ((D.poly hij) 0).toMul = 1 := by rw [map_zero]; rfl

@[simp] theorem poly_add {i j : I} (hij : K.Allowed i j) (u v : BinaryAlgebra S) :
    ((D.poly hij) (u + v)).toMul =
      ((D.poly hij) u).toMul * ((D.poly hij) v).toMul := by rw [map_add]; rfl

theorem poly_commute {i j k l : I} (hij : K.Allowed i j) (hkl : K.Allowed k l)
    (hc : Compatible i j k l) (u v : BinaryAlgebra S) :
    Commute ((D.poly hij) u).toMul ((D.poly hkl) v).toMul := by
  classical
  have hw (w : FreeMonoid S) (v : BinaryAlgebra S) :
      Commute (D.entry i j w.toList) ((D.poly hkl) v).toMul := by
    induction v using MonoidAlgebra.induction with
    | zero => rw [poly_zero]; exact Commute.one_right _
    | single_add a b v h₁ h₂ ih =>
      have hb : b = 1 := by fin_cases b <;> first | rfl | exact (h₂ rfl).elim
      subst b
      change Commute _ ((D.poly hkl) (oneWord a + v)).toMul
      rw [poly_add, poly_word]
      exact (D.entry_commute hij hkl hc _ _).mul_right ih
  induction u using MonoidAlgebra.induction with
  | zero => rw [poly_zero]; exact Commute.one_left _
  | single_add a b u h₁ h₂ ih =>
    have hb : b = 1 := by fin_cases b <;> first | rfl | exact (h₂ rfl).elim
    subst b
    change Commute ((D.poly hij) (oneWord a + u)).toMul _
    rw [poly_add, poly_word]
    exact (hw a v).mul_left ih

theorem poly_product {i j k : I} (hij : K.Allowed i j) (hjk : K.Allowed j k)
    (hik : i ≠ k) (u v : BinaryAlgebra S) :
    ⁅((D.poly hij) u).toMul, ((D.poly hjk) v).toMul⁆ =
      ((D.poly (K.allowed_trans hij hjk hik)) (u * v)).toMul := by
  classical
  let hk := K.allowed_trans hij hjk hik
  change _ = ((D.poly hk) (u * v)).toMul
  have hlo : Compatible j k i k := ⟨hjk.1, Ne.symm hik⟩
  have hro : Compatible i j i k := ⟨hik, Ne.symm hij.1⟩
  have hword (w : FreeMonoid S) (v : BinaryAlgebra S) :
      ⁅((D.poly hij) (oneWord w)).toMul, ((D.poly hjk) v).toMul⁆ =
        ((D.poly hk) (oneWord w * v)).toMul := by
    induction v using MonoidAlgebra.induction with
    | zero => simp
    | single_add a b v h₁ h₂ ih =>
      have hb : b = 1 := by fin_cases b <;> first | rfl | exact (h₂ rfl).elim
      subst b
      have ha : ⁅((D.poly hij) (oneWord w)).toMul, ((D.poly hjk) (oneWord a)).toMul⁆ =
          ((D.poly hk) (oneWord w * oneWord a)).toMul := by
        rw [show oneWord w * oneWord a = oneWord (w * a) by
          simp [oneWord, MonoidAlgebra.single_mul_single]]
        simpa only [poly_word, FreeMonoid.toList_mul] using
          D.entry_product hij hjk hik w.toList a.toList
      change ⁅_, ((D.poly hjk) (oneWord a + v)).toMul⁆ =
        ((D.poly hk) (oneWord w * (oneWord a + v))).toMul
      rw [poly_add, commutatorElement_mul_right_eq_mul_conj, ha, ih, mul_add, poly_add]
      have hcomm := D.poly_commute hjk hk hlo (oneWord a) (oneWord w * v)
      rw [hcomm.right_comm, mul_inv_cancel_right]
  induction u using MonoidAlgebra.induction with
  | zero => simp
  | single_add a b u h₁ h₂ ih =>
    have hb : b = 1 := by fin_cases b <;> first | rfl | exact (h₂ rfl).elim
    subst b
    change ⁅((D.poly hij) (oneWord a + u)).toMul, _⁆ = ((D.poly hk) ((oneWord a + u) * v)).toMul
    rw [poly_add, commutatorElement_mul_left_eq_conj_mul, hword, ih, add_mul, poly_add]
    have hcomm := D.poly_commute hij hk hro (oneWord a) (u * v)
    rw [hcomm.eq, mul_inv_cancel_right]
    exact (D.poly_commute hk hk ⟨hk.1, Ne.symm hk.1⟩ (u * v) (oneWord a * v)).eq

theorem poly_equivariant (phi : G →* G) (sigma : I → I)
    (hsigma : ∀ i j, K.Allowed i j → K.Allowed (sigma i) (sigma j))
    (hbase : ∀ i j a, K.Allowed i j →
      phi (D.X i j (D.atom a)) = D.X (sigma i) (sigma j) (D.atom a))
    {i j : I} (hij : K.Allowed i j) (u : BinaryAlgebra S) :
    phi ((D.poly hij) u).toMul = ((D.poly (hsigma i j hij)) u).toMul := by
  classical
  induction u using MonoidAlgebra.induction with
  | zero => simp
  | single_add a b u h₁ h₂ ih =>
    have hb : b = 1 := by fin_cases b <;> first | rfl | exact (h₂ rfl).elim
    subst b
    change phi ((D.poly hij) (oneWord a + u)).toMul =
      ((D.poly (hsigma i j hij)) (oneWord a + u)).toMul
    simp only [poly_add, map_mul, poly_word, ih,
      D.entry_equivariant phi sigma hsigma hbase _ _ _ hij]

end Papers.LowTotalDegree.BCSHalting.HaltingLCSExtendWords.Base
