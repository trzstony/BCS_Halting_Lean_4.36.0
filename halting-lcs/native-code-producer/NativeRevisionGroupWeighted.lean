import NativeRevisionGroupSplit

namespace HaltingLCS.NativeRevisionGroupSplit

open scoped BigOperators

/-- Draw an original row with its given weight, then uniformly draw one of
its replacement rows. No lower bound on individual positive weights is needed. -/
theorem weighted_split_mean {I G : Type} [Group G] (d : G → ℝ)
    (h1 : d 1 = 0) (hm : ∀ a b, d (a*b) ≤ d a+d b)
    (hn : ∀ a, 0 ≤ d a) (u : New I → G) (R : List (Word I))
    (ρ : Fin R.length → ℝ) (hρ : ∀ i, 0 ≤ ρ i) :
    (∑ i, ρ i * d (ev (u ∘ Sum.inl) (R.get i))^2) ≤
      9 * ∑ i, ρ i * (((split i (R.get i)).map (fun r => d (ev u r)^2)).sum /
        (split i (R.get i)).length) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h := mul_le_mul_of_nonneg_left (split_mean d h1 hm hn u i (R.get i)) (hρ i)
  linarith only [h]

/-- The marker is an original letter and is not changed by splitting. -/
theorem marker_single {I : Type} (j : I) :
    lift [(j,false)] = [(Sum.inl j,false)] := rfl

#print axioms weighted_split_mean
#print axioms marker_single
end HaltingLCS.NativeRevisionGroupSplit
