module

public import Papers.LowTotalDegree.RestrictedBlockLists
import Mathlib.Tactic

/-! Classical and quantum optimal constants for the same block instance.
The deterministic one-dimensional strategies already force the classical
decoding factor in the quantum theorem. -/

@[expose] public section

namespace Papers.LowTotalDegree.SharpClassicalDependence

open Matrix Finset Cslib.PCP Cslib.Quantum EndToEnd FilterIteration
open _root_.Papers.LowTotalDegree.Filter
open BCSHalting (sharpBlockConstant)
open scoped BigOperators ComplexOrder Kronecker

variable {X S : Type} [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S]

open scoped Classical in
noncomputable def tableDistance (p f : X → S) : ℝ :=
  ((univ.filter fun x => p x ≠ f x).card : ℝ) / Fintype.card X

open scoped Classical in
noncomputable def classLoss (μ : Finset X → ℝ) (g : Finset X → X → S) (f : X → S) : ℝ :=
  ∑ b, μ b * (((b.filter fun x => g b x ≠ f x).card : ℝ) / b.card)

def classicalConstants (C : Finset (X → S)) (L : Finset X → (X → S) → Prop) (μ : Finset X → ℝ) :
    Set ℝ := {R | 0 ≤ R ∧ ExtendedBlock.LocalClassical C L μ R}

def quantumConstants (C : Finset (X → S)) (L : Finset X → (X → S) → Prop) (μ : Finset X → ℝ) :
    Set ℝ := {K | 0 ≤ K ∧ ∀ n m
      (ρ : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ), ρ.PosSemidef → ρ.trace = 1 →
      ∀ (A : Finset X → POVM (X → S) (Fin n)) (B : X → POVM S (Fin m)),
      (∀ b, μ b ≠ 0 → ∀ g, ¬ L b g → (A b).effect g = 0) →
      MixedBlock.ThreeBounds ρ C μ A B K (MixedBlock.loss ρ μ A B)}

noncomputable def Ropt (C : Finset (X → S)) (L : Finset X → (X → S) → Prop)
    (μ : Finset X → ℝ) : ℝ := sInf (classicalConstants C L μ)

noncomputable def Kopt (C : Finset (X → S)) (L : Finset X → (X → S) → Prop)
    (μ : Finset X → ℝ) : ℝ := sInf (quantumConstants C L μ)

omit [DecidableEq X] [Fintype S] in
theorem classicalConstants_closed (C : Finset (X → S)) (L : Finset X → (X → S) → Prop)
    (μ : Finset X → ℝ) : IsClosed (classicalConstants C L μ) := by
  classical
  have he : classicalConstants C L μ = {R | 0 ≤ R} ∩
      ⋂ g : (Finset X → X → S), ⋂ (_ : ∀ b, μ b ≠ 0 → L b (g b)), ⋂ f : (X → S),
      ⋃ p ∈ C, {R | tableDistance p f ≤ R * classLoss μ g f} := by
    ext R
    simp only [classicalConstants, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_iUnion, ExtendedBlock.LocalClassical, tableDistance, classLoss,
      exists_prop]
  rw [he]
  exact (isClosed_le continuous_const continuous_id).inter
    (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_biUnion_finset fun _ _ => isClosed_le continuous_const (continuous_id.mul_const _))

omit [DecidableEq X] [Fintype S] in
theorem Ropt_mem (C : Finset (X → S)) (L : Finset X → (X → S) → Prop) (μ : Finset X → ℝ)
    (hC : (classicalConstants C L μ).Nonempty) :
    Ropt C L μ ∈ classicalConstants C L μ :=
  (classicalConstants_closed C L μ).csInf_mem hC ⟨0, fun _ h => h.1⟩

omit [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S] in
theorem const_side_prob {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (P : POVM A (Fin 1)) (b : B) (p : A) (y : B) :
    (P.kronecker (POVM.const b : POVM B (Fin 1))).prob
      (EuclideanSpace.single ((0,0) : Fin 1 × Fin 1) 1) (p,y) =
      if y = b then (P.effect p 0 0).re else 0 := by
  by_cases h : y = b
  · subst y
    have hone : (univ : Finset (Fin 1 × Fin 1)) = {((0,0) : Fin 1 × Fin 1)} := by
      ext i
      have hi : i = (0,0) := Subsingleton.elim _ _
      simp [hi]
    simp [POVM.prob, POVM.kronecker, POVM.const, Matrix.kroneckerMap_apply,
      Matrix.mulVec, dotProduct, hone]
  · simp [POVM.prob, POVM.kronecker, POVM.const, h]

open scoped Classical in
theorem optimal_readout_distance_le (C : Finset (X → S)) (hC : C.Nonempty)
    (g : Finset X → X → S) (f : X → S) (P : POVM (X → S) (Fin 1))
    (hP : ∀ w ∉ C, P.effect w = 0) :
    ∃ p ∈ C, tableDistance p f ≤
      ∑ x, MixedBlock.prob (Tuple.pureStateDensity (QuantumStrategy.ofDeterministic g f).state)
        P ((QuantumStrategy.ofDeterministic g f).bob x) (fun w y => w x ≠ y) / Fintype.card X := by
  classical
  let mass (w : X → S) := (P.effect w 0 0).re
  have hmass : ∑ w, mass w = 1 := by
    have hAt := congrArg (fun T : Matrix (Fin 1) (Fin 1) ℂ => (T 0 0).re) P.sum_effect
    simpa only [mass, Matrix.sum_apply, Complex.re_sum, Matrix.one_apply_eq, Complex.one_re]
      using hAt
  have hpos w : 0 ≤ mass w := (Complex.nonneg_iff.mp (P.posSemidef w).diag_nonneg).1
  obtain ⟨p, hp, he⟩ := exists_mem_eq_inf' hC (fun p => tableDistance p f)
  refine ⟨p, hp, ?_⟩
  have hmin : tableDistance p f ≤ ∑ w, mass w * tableDistance w f := by
    calc
      _ = ∑ w, mass w * tableDistance p f := by rw [← sum_mul, hmass, one_mul]
      _ ≤ _ := by
        refine sum_le_sum fun w _ => ?_
        by_cases hw : w ∈ C
        · have hb : tableDistance p f ≤ tableDistance w f := he.symm ▸ Finset.inf'_le _ hw
          exact mul_le_mul_of_nonneg_left hb (hpos w)
        · simp [mass, hP w hw]
  refine hmin.trans_eq ?_
  have hf (x : X) (w : X → S) : (∑ y, if w x ≠ y then if y = f x then mass w else 0 else 0) =
      if w x ≠ f x then mass w else 0 := by
    calc
      _ = ∑ y, if y = f x then (if w x ≠ f x then mass w else 0) else 0 :=
        sum_congr rfl fun y _ => by by_cases h : y = f x <;> simp [h]
      _ = _ := by simp
  have hRead (x : X) : MixedBlock.prob
      (Tuple.pureStateDensity (QuantumStrategy.ofDeterministic g f).state) P
      ((QuantumStrategy.ofDeterministic g f).bob x) (fun w y => w x ≠ y) =
        ∑ w, if w x ≠ f x then mass w else 0 := by
    rw [Tuple.pureStateDensity_prob, pr]
    refine sum_congr rfl fun w _ => ?_
    calc
      _ = ∑ y, if w x ≠ y then if y = f x then mass w else 0 else 0 := by
        refine sum_congr rfl fun y _ => ?_
        exact ite_congr (s := Classical.propDecidable _) rfl
          (fun _ => const_side_prob P (f x) w y) (fun _ => rfl)
      _ = _ := hf x w
  simp only [hRead]
  calc
    _ = ∑ w, ∑ x, (if w x ≠ f x then mass w else 0) / Fintype.card X := by
      refine sum_congr rfl fun w _ => ?_
      rw [tableDistance, ← sum_div, ← mul_div_assoc]
      congr 1
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    _ = _ := by
      rw [sum_comm]
      simp only [sum_div]

open scoped Classical in
theorem det_density_loss_eq (μ : Finset X → ℝ) (hμ : IsPairLaw μ)
    (g : Finset X → X → S) (f : X → S) :
    MixedBlock.loss (Tuple.pureStateDensity (QuantumStrategy.ofDeterministic g f).state) μ
      (QuantumStrategy.ofDeterministic g f).alice (QuantumStrategy.ofDeterministic g f).bob =
      classLoss μ g f := by
  let G := MixedBlock.canonicalGame (Sig := S) hμ
  have hG := MixedBlock.canonicalGame_isBlockGame (Sig := S) hμ
  rw [RestrictedBlockLists.quantum_loss_eq μ G hG hμ,
    G.quantumWinProb_ofDeterministic, RestrictedBlockLists.deterministic_rejection μ G hG hμ g f]
  unfold classLoss
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  unfold queryWeight
  have h (x : X) : (if g b x ≠ f x then μ b * ((if x ∈ b then (1 : ℝ) else 0) / b.card)
      else 0) = μ b * ((if x ∈ b ∧ g b x ≠ f x then (1 : ℝ) else 0) / b.card) := by
    by_cases hx : x ∈ b <;> by_cases h : g b x = f x <;> simp [hx,h]
  simp only [h, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_boole]
  rw [show (univ.filter fun x => x ∈ b ∧ g b x ≠ f x) = b.filter (fun x => g b x ≠ f x) from
    by ext x; simp]

theorem classical_of_quantum (C : Finset (X → S)) (L : Finset X → (X → S) → Prop)
    (μ : Finset X → ℝ) (hμ : IsPairLaw μ) (hC : C.Nonempty)
    (K : ℝ) (hK : K ∈ quantumConstants C L μ) : K ∈ classicalConstants C L μ := by
  classical
  refine ⟨hK.1, ?_⟩
  intro g hg f
  let St := QuantumStrategy.ofDeterministic g f
  let ρ := Tuple.pureStateDensity St.state
  have hlegal (b : Finset X) (hb : μ b ≠ 0) (w : X → S) (hw : ¬ L b w) :
      (St.alice b).effect w = 0 := by
    have hne : w ≠ g b := fun he => hw (he.symm ▸ hg b hb)
    simp [St, QuantumStrategy.ofDeterministic, POVM.const, hne]
  obtain ⟨P, Q, _, _, hP, hQ, hd, _, _⟩ := hK.2 1 1 ρ
    (Tuple.pureStateDensity_pos St.state) (Tuple.pureStateDensity_trace St.state St.norm_state)
    St.alice St.bob hlegal
  obtain ⟨p, hp, hh⟩ := optimal_readout_distance_le C hC g f P hP
  refine ⟨p, hp, hh.trans (hd.trans_eq ?_)⟩
  exact congrArg (K * ·) (det_density_loss_eq μ hμ g f)

theorem optimal_constants_comparison (C : Finset (X → S)) (L : Finset X → (X → S) → Prop)
    (μ : Finset X → ℝ) {χ : ℝ} (hPair : IsPairLaw μ) (hC : C.Nonempty)
    (hContains : ∀ b, μ b ≠ 0 → ∀ p ∈ C, L b p)
    (hχ : 0 ≤ χ) (hχ' : χ ≤ 1 / 2)
    (hDist : ∀ b, μ b ≠ 0 → ∀ g g', L b g → L b g' →
      (∃ x ∈ b, g x ≠ g' x) → ((b.filter fun x => g x = g' x).card : ℝ) ≤ χ * ((b.card : ℝ) - 1))
    (hf : (classicalConstants C L μ).Nonempty) :
    Ropt C L μ ≤ Kopt C L μ ∧ Kopt C L μ ≤ sharpBlockConstant (max 1 (Ropt C L μ)) := by
  have hR := (Ropt_mem C L μ hf).2
  have hExt : ExtendedBlock.Hyp C L μ χ (max 1 (Ropt C L μ)) := by
    refine ⟨hPair, hC, hContains, hχ, hχ', hDist, le_max_left _ _, ?_⟩
    intro g hg f
    obtain ⟨p, hp, he⟩ := hR g hg f
    refine ⟨p, hp, he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ?_)⟩
    exact sum_nonneg fun b _ => mul_nonneg (hPair.nonneg b) (by positivity)
  have hSharp : sharpBlockConstant (max 1 (Ropt C L μ)) ∈ quantumConstants C L μ := by
    refine ⟨?_, fun n m ρ hρ hρ1 A B hL => BCSHalting.sharp_block hρ hρ1 hExt A B hL⟩
    unfold sharpBlockConstant
    positivity
  refine ⟨le_csInf ⟨_, hSharp⟩ (fun K hK => ?_), csInf_le ⟨0, fun _ h => h.1⟩ hSharp⟩
  exact csInf_le ⟨0, fun _ h => h.1⟩ (classical_of_quantum C L μ hPair hC K hK)

end Papers.LowTotalDegree.SharpClassicalDependence
