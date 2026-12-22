module

public import Papers.LowTotalDegree.BCSHalting.RationalSOSWordChecker
public import Mathlib.Computability.RE
import Mathlib.Tactic

/-! An exhaustive, executable search for an exact certificate. Termination
follows from a rational Gram certificate, not from a search oracle. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.RationalSOSWordSearch

open ComplexGroupAlgebraStar GaussianRationalGroupAlgebra GaussianRationalSOSResidual
open RationalSOSWordChecker MonoidAlgebra

variable {W G : Type} [Group G]

theorem representable (d : W → G) (hd : Function.Surjective d) {x : Alg G}
    (hx : Rational x) : ∃ p : Poly W, interpret d p = x := by
  classical
  choose w hw using hd
  choose c hc using (rational_iff_coeff x).mp hx
  refine ⟨x.coeff.support.toList.map
    (fun g => (w g, PrimitiveGaussianCodes.encode (c g))), ?_⟩
  change ((x.coeff.support.toList.map _).map _).sum = x
  simp only [List.map_map, Function.comp_def, PrimitiveGaussianCodes.value_encode, hw, hc]
  rw [Finset.sum_map_toList]
  exact MonoidAlgebra.sum_coeff_single x

theorem certificate_representable (d : W → G) (hd : Function.Surjective d)
    (l : List (ℚ × Alg G)) (h : ∀ q ∈ l, Rational q.2) :
    ∃ c : Certificate W, interpretCert d c = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons a l ih =>
    obtain ⟨r, a⟩ := a
    obtain ⟨p, hp⟩ := representable d hd (h (r, a) List.mem_cons_self)
    obtain ⟨c, hc⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    refine ⟨(PrimitiveGaussianCodes.ofRat r, p) :: c, ?_⟩
    change (PrimitiveGaussianCodes.ratValue (PrimitiveGaussianCodes.ofRat r), interpret d p) ::
      interpretCert d c = _
    rw [PrimitiveGaussianCodes.ratValue_ofRat, hp, hc]

theorem exists_accepted (d : W → G) (hd : Function.Surjective d)
    (eqWord : W → W → Bool) (mul : W → W → W) (inv : W → W)
    (he : ∀ x y, eqWord x y = true ↔ d x = d y)
    (hm : ∀ x y, d (mul x y) = d x * d y) (hi : ∀ w, d (inv w) = (d w)⁻¹)
    (target : Poly W) (ht : RationalSOS (interpret d target)) :
    ∃ c : Certificate W, accepts eqWord mul inv target c = true := by
  obtain ⟨l, hl, h⟩ := ht
  obtain ⟨c, hc⟩ := certificate_representable d hd l (fun q hq => (h q hq).2)
  refine ⟨c, (accepts_spec d eqWord mul inv he hm hi target c).mpr ⟨?_, by rwa [hc]⟩⟩
  intro q hq
  have hm' : (PrimitiveGaussianCodes.ratValue q.1, interpret d q.2) ∈ l := by
    rw [← hc]
    exact List.mem_map.mpr ⟨q, hq, rfl⟩
  exact (h _ hm').1

variable [Encodable W]

/-- Decode a raw candidate by index. Invalid decodings are rejected. -/
def acceptedAt (eqWord : W → W → Bool) (mul : W → W → W) (inv : W → W)
    (target : Poly W) (k : ℕ) : Bool :=
  match Encodable.decode (α := Certificate W) k with
  | none => false
  | some c => accepts eqWord mul inv target c

theorem exists_acceptedAt (eqWord : W → W → Bool) (mul : W → W → W) (inv : W → W)
    (target : Poly W) (h : ∃ c, accepts eqWord mul inv target c = true) :
    ∃ k, acceptedAt eqWord mul inv target k = true := by
  obtain ⟨c, hc⟩ := h
  exact ⟨Encodable.encode c, by simpa [acceptedAt] using hc⟩

/-- The proof of termination is erased; this runs by enumerating raw codes. -/
def findIndex (eqWord : W → W → Bool) (mul : W → W → W) (inv : W → W)
    (target : Poly W) (h : ∃ c, accepts eqWord mul inv target c = true) : ℕ :=
  Nat.find (exists_acceptedAt eqWord mul inv target h)

def find (eqWord : W → W → Bool) (mul : W → W → W) (inv : W → W)
    (target : Poly W) (h : ∃ c, accepts eqWord mul inv target c = true) : Certificate W :=
  (Encodable.decode (findIndex eqWord mul inv target h)).getD []

theorem find_spec (eqWord : W → W → Bool) (mul : W → W → W) (inv : W → W)
    (target : Poly W) (h : ∃ c, accepts eqWord mul inv target c = true) :
    accepts eqWord mul inv target (find eqWord mul inv target h) = true := by
  have ha : acceptedAt eqWord mul inv target (findIndex eqWord mul inv target h) = true :=
    Nat.find_spec (exists_acceptedAt eqWord mul inv target h)
  unfold find
  unfold acceptedAt at ha
  split at ha <;> simp_all

/-- Generic formal computability bridge for parameterized families. -/
theorem computable_findIndex {A : Type} [Primcodable A]
    (eqWord : W → W → Bool) (mul : W → W → W) (inv : W → W)
    (target : A → Poly W) (h : ∀ a, ∃ c, accepts eqWord mul inv (target a) c = true)
    (hc : Computable fun z : A × ℕ => acceptedAt eqWord mul inv (target z.1) z.2) :
    Computable fun a => findIndex eqWord mul inv (target a) (h a) := by
  apply Computable.find
  exact (hc.of_eq fun z => by simp).computablePred

end Papers.LowTotalDegree.BCSHalting.RationalSOSWordSearch
