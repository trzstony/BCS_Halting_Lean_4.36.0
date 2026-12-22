module
public import Papers.LowTotalDegree.BCSHalting.PrecisionTableAction
public import Papers.LowTotalDegree.BCSHalting.CornerWordFiltered
import Mathlib.Tactic

/-! The checked numbered multiplication table yields the actual
elementary-group action on one detecting polar-compressed component.
This does not assert that the local center is ergodic. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionPolarAction
open Filter MatrixMachineWitness MatrixGroupGeneration
open PrecisionCompilerGermAction PrecisionCircuitAction PrecisionFiniteCompiler
open PrecisionTableAction PrecisionTripleBudget PrecisionCompiledConsequences
open CornerWordTransport CornerBasisTransfer CornerWordLocalEnvelope
open CornerWordFiltered UniformWordProjections
open FourRelatorCompiler (Generator)
open scoped BigOperators Topology Matrix.Norms.Frobenius ComplexOrder

variable (n : ℕ) (k N : ℕ → ℕ)
variable (f : ℕ → Fin 4 → RelatorExpr Generator) (w : ℕ → RelatorExpr Generator)
variable (l : Filter ℕ) (Y : ℕ → Type)
  [∀ i, Nonempty (Fin (N i))] [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)]
local notation "M" i => Matrix (Fin (N i)) (Fin (N i)) ℂ

def leftWord (i : ℕ) (r : PrecisionTableAction.Index n f w k i) : List (Token n f w k i) :=
  [(entry n f w k i r).1, (entry n f w k i r).2.1]

def rightWord (i : ℕ) (r : PrecisionTableAction.Index n f w k i) : List (Token n f w k i) :=
  [(entry n f w k i r).2.2]

def topMeasurement (U : (i : ℕ) → Letter (n + 1) → unitary (M i))
    (i : ℕ) (t : Token n f w k i) : unitary (M i) :=
  measured n (U i) t.val

omit [∀ i, Nonempty (Fin (N i))] in
theorem tripleEnergy_tendsto (hk : ∀ i, 0 < k i) (hdepth : Tendsto k l atTop)
    (h : Bounds n) (U : (i : ℕ) → Letter (n + 1) → unitary (M i))
    (hU : ∀ i, Passes (hk i) (setup n (k i) (f i) (w i)) h (U i)) :
    Tendsto (fun i => (∑ r, ‖(((leftWord n k f w i r).map (topMeasurement n k N f w U i)).prod :
      M i) - (((rightWord n k f w i r).map (topMeasurement n k N f w U i)).prod : M i)‖ ^ 2) /
        (N i : ℝ)) l (𝓝 0) := by
  have hzero : Tendsto (fun i => 1 / (k i : ℝ)) l (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hdepth) :
        Tendsto ((fun x : ℝ => x⁻¹) ∘ (fun i => (k i : ℝ))) l (𝓝 0))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
    (fun i => by positivity)
  intro i
  simpa only [leftWord, rightWord, entry, topMeasurement, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, Fintype.card_fin] using
    normalized_triple_sum_budget n (k i) (f i) (w i) (hk i) h (U i) (hU i)

theorem exists_selected_action
    (hk : ∀ i, 0 < k i) (hdepth : Tendsto k l atTop)
    (h : Bounds n) (U : (i : ℕ) → Letter (n + 1) → unitary (M i))
    (hU : ∀ i, Passes (hk i) (setup n (k i) (f i) (w i)) h (U i))
    (q : (i : ℕ) → Y i → M i) (hq : ∀ i, Partition (q i)) (hn : ∀ i y, q i y ≠ 0)
    (b : (i : ℕ) → Y i → ℝ) (hb : ∀ i y, 0 ≤ b i y)
    (hc : ∀ i y a, ‖(topMeasurement n k N f w U i a : M i) * q i y -
      q i y * (topMeasurement n k N f w U i a : M i)‖ ≤ b i y)
    (d other : (i : ℕ) → Y i → ℝ) (hd : ∀ i y, d i y ≤ 4)
    (ho : ∀ i y, 0 ≤ other i y) (ex : (i : ℕ) → Finset (Y i))
    (ζ : ℕ → ℝ) (hζ : Tendsto ζ l (𝓝 0))
    (hdet : ∀ᶠ i in l, 1 / 4 - ζ i ≤ ∑ y, mass (q i y) * d i y)
    (hEx : Tendsto (fun i => WeightedCutGreedy.mass (fun y => mass (q i y)) (ex i)) l (𝓝 0))
    (hmean : Tendsto (fun i => ∑ y, mass (q i y) * other i y) l (𝓝 0))
    (hB : Tendsto (fun i => (∑ y, b i y ^ 2) / (N i : ℝ)) l (𝓝 0)) :
    ∃ (y : (i : ℕ) → Y i) (B : ∀ i, CornerCoordinates (q i (y i)))
      (V : ∀ i, Token n f w k i → CornerUnitary (q i (y i))),
      (∀ᶠ i in l, y i ∉ ex i ∧ 1 / 8 ≤ d i (y i)) ∧
      Tendsto (fun i => other i (y i)) l (𝓝 0) ∧
      (∀ i a, ‖(topMeasurement n k N f w U i a : M i) * q i (y i) - (V i a).val‖ ≤ b i (y i)) ∧
      ∃ g : S l f w → ℕ → A, (∀ a, (g a : Germ l A) = a.val) ∧
        ∃ ρ : ElementaryGermAction.EL (n := Fin (n + 1 + 3)) l (S l f w) →*
            TracialUnitaryQuotient.GroupQuotient l (fun i => rank (B i)),
          ∀ a : R l (n + 1) f w, ρ (ElementaryGermAction.root l (S l f w) a) =
            TracialUnitaryQuotient.q l (fun i => rank (B i))
              (fun i => read n f w k (fun j => rank (B j)) (fun j t => cornerUnitary (B j) (V j t))
                i (ElementaryGermAction.generator l (S l f w) g a i)) := by
  obtain ⟨y, B, V, e, hy, hother, he, hp, htable⟩ :=
    exists_detecting_polar_words l N Y (Token n f w k) (PrecisionTableAction.Index n f w k) q hq hn
      (topMeasurement n k N f w U) (leftWord n k f w) (rightWord n k f w) b hb hc
      3 (fun _ _ => le_rfl) d other hd ho ex ζ hζ hdet hEx hmean hB
      (tripleEnergy_tendsto n k N f w l hk hdepth h U hU)
  have hv : OnTable n f w k (fun i => rank (B i)) (fun i t => cornerUnitary (B i) (V i t)) e := by
    intro i r
    simpa only [leftWord, rightWord, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one] using htable i r
  let T := tableTests n f w k l (fun i => rank (B i))
    (fun i t => cornerUnitary (B i) (V i t)) e he hv
  obtain ⟨g, hg, ρ, hρ⟩ := exists_compiled_action n f w k l (fun i => rank (B i)) T
    (fun _ => Set.Subset.rfl) (fun d => hdepth (eventually_ge_atTop d))
  exact ⟨y, B, V, hy, hother, hp, g, hg, ρ, hρ⟩

end Papers.LowTotalDegree.BCSHalting.PrecisionPolarAction
