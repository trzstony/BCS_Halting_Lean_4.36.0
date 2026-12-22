module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeCurveExact
public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeLineCandidateExact
import Mathlib.Tactic

/-! Map the exact scalar curve evaluator over all the point coordinates
in the literal sampled packet. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitNativeCurveVector

open Turing.MultiTapeTM Papers.LowTotalDegree.Tuple Polynomial
open ProjectionPCPFieldBitNativeCurveScalar ProjectionPCPFieldBitNativeCurveExact
open ProjectionPCPFieldBitNativePointCode ProjectionPCPFieldBitNativeCodec
open ProjectionPCPFieldBitNativeLineCandidateExact

abbrev VectorNodes := List (List Bool × PointWords)
abbrev VectorQuery := Params × (VectorNodes × PointWords)

def vectorQueryEncoding : VectorQuery ↪ List Bool :=
  encPair paramsEncoding (encPair (encList (encPair encBits pointWordsEncoding)) pointWordsEncoding)

def atCoordinate (p : PointWords × ℕ) : List Bool :=
  p.1[p.2]?.getD []

theorem atCoordinate_polytime :
    ComputableInPolyTime atCoordinate (encPair pointWordsEncoding encUnary) encBits := by
  unfold pointWordsEncoding
  exact (ComputableInPolyTime.getElem? (ComputableInPolyTime.fst _ _)
    (ComputableInPolyTime.snd _ _)).optionGetDWithInput (.const [])

def scalarNodes (p : VectorQuery × ℕ) : Nodes :=
  p.1.2.1.map (fun a => (a.1, atCoordinate (a.2, p.2)))

theorem scalarNodes_polytime :
    ComputableInPolyTime scalarNodes (encPair vectorQueryEncoding encUnary)
      (encList (encPair encBits encBits)) := by
  unfold scalarNodes
  apply ComputableInPolyTime.mapWithInput
  · unfold vectorQueryEncoding
    fun_prop
  · have h₀ : ComputableInPolyTime
          (fun p : (VectorQuery × ℕ) × (List Bool × PointWords) => p.2.1)
        (encPair (encPair vectorQueryEncoding encUnary) (encPair encBits pointWordsEncoding))
          encBits := by fun_prop
    have h₁ : ComputableInPolyTime
          (fun p : (VectorQuery × ℕ) × (List Bool × PointWords) => (p.2.2, p.1.2))
        (encPair (encPair vectorQueryEncoding encUnary) (encPair encBits pointWordsEncoding))
          (encPair pointWordsEncoding encUnary) := by fun_prop
    exact h₀.prod (atCoordinate_polytime.comp h₁)

def scalarQuery (p : VectorQuery × ℕ) : Query :=
  (p.1.1, scalarNodes p, atCoordinate (p.1.2.2, p.2))

theorem scalarQuery_polytime :
    ComputableInPolyTime scalarQuery (encPair vectorQueryEncoding encUnary) queryEncoding := by
  have h₀ : ComputableInPolyTime (fun p : VectorQuery × ℕ => p.1.1)
      (encPair vectorQueryEncoding encUnary) paramsEncoding := by
    unfold vectorQueryEncoding
    fun_prop
  have h₁ : ComputableInPolyTime (fun p : VectorQuery × ℕ => (p.1.2.2, p.2))
      (encPair vectorQueryEncoding encUnary) (encPair pointWordsEncoding encUnary) := by
    unfold vectorQueryEncoding
    fun_prop
  exact h₀.prod (scalarNodes_polytime.prod (atCoordinate_polytime.comp h₁))

def nativeCurveVector (p : VectorQuery) : PointWords :=
  (List.range p.2.2.length).map (fun i => nativeCurveScalar (scalarQuery (p, i)))

theorem nativeCurveVector_polytime :
    ComputableInPolyTime nativeCurveVector vectorQueryEncoding pointWordsEncoding := by
  unfold nativeCurveVector pointWordsEncoding
  apply ComputableInPolyTime.mapWithInput
  · unfold vectorQueryEncoding pointWordsEncoding
    fun_prop
  · exact nativeCurveScalar_polytime.comp scalarQuery_polytime

local notation "Bit" => ZMod 2

def vectorQuery {k p d : ℕ} (m : Vector Bit (k + 1)) (h : ℕ)
    (nodes : Fin p → Vector Bit k) (values : Fin p → Fin d → Vector Bit k)
    (noise : Fin d → Vector Bit k) (u : Vector Bit k) : VectorQuery :=
  (((h, k, residueBoolWord m), residueBoolWord u),
    (List.ofFn (fun a => (residueBoolWord (nodes a),
      List.ofFn (fun i => residueBoolWord (values a i)))),
      List.ofFn (fun i => residueBoolWord (noise i))))

theorem atCoordinate_exact {d : ℕ} (v : Fin d → List Bool) (i : Fin d) :
    atCoordinate (List.ofFn v, i.val) = v i := by
  simp [atCoordinate, i.isLt]

theorem scalarQuery_exact {k p d : ℕ} (m : Vector Bit (k + 1)) (h : ℕ)
    (nodes : Fin p → Vector Bit k) (values : Fin p → Fin d → Vector Bit k)
    (noise : Fin d → Vector Bit k) (u : Vector Bit k) (i : Fin d) :
    scalarQuery (vectorQuery m h nodes values noise u, i.val) =
      curveQuery m h nodes (fun a => values a i) (noise i) u := by
  simp only [scalarQuery, vectorQuery, curveQuery, scalarNodes, List.map_ofFn,
    Function.comp_def, atCoordinate_exact]

theorem nativeCurveVector_exact {k p d : ℕ} (m : Vector Bit (k + 1))
    [Fact (Irreducible (Modulus m))] {h : ℕ} (hk : 0 < k)
    (he : 2 ^ k ≤ nativeLayoutFieldBudget h) (hLead : m.get (Fin.last k) = 1)
    (hm : (Modulus m).Monic) (hd : (Modulus m).natDegree = k)
    (nodes : Fin p → Vector Bit k) (values : Fin p → Fin d → Vector Bit k)
    (noise : Fin d → Vector Bit k) (u : Vector Bit k)
    (hNodes : Function.Injective (fun a => residueDecode m (nodes a))) :
    nativeCurveVector (vectorQuery m h nodes values noise u) =
      encodePoint m hm hd (ProjectionPCPCurves.point (fun a => residueDecode m (nodes a))
        (fun a i => residueDecode m (values a i)) (fun i => residueDecode m (noise i))
        (residueDecode m u)) := by
  have hdeg : (Modulus m).degree = (k : WithBot ℕ) := by rw [degree_eq_natDegree hm.ne_zero, hd]
  apply List.ext_getElem (by simp [nativeCurveVector, vectorQuery, encodePoint])
  intro j hj hj'
  simp only [nativeCurveVector, List.getElem_map, List.getElem_range, encodePoint,
    List.getElem_ofFn]
  let i : Fin d := ⟨j, by simpa [encodePoint] using hj'⟩
  change nativeCurveScalar (scalarQuery (vectorQuery m h nodes values noise u, i.val)) = _
  rw [scalarQuery_exact m h nodes values noise u i]
  exact represents_encode_exact m hm hd
    (nativeCurveScalar_exact m hk he hLead hm hdeg nodes
      (fun a => values a i) (noise i) u hNodes)

end Papers.LowTotalDegree.ProjectionPCPFieldBitNativeCurveVector
