import Paper62.ProtectedSearchLaw

/-! The joint first-winner and no-hit formulas for a single global query
on disjoint unseen regions, as used on page 9. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal NNReal Classical

namespace Capacity.Paper62

private theorem disjoint_void_product {d : ℕ} {ι : Type*} (I : Finset ι) (U : ι → Set (Space d))
    (hU : ∀ i ∈ I, MeasurableSet (U i)) (hdj : (I : Set ι).PairwiseDisjoint U)
    (B : Set (Space d)) (hB : MeasurableSet B) (hfin : volume B ≠ ∞) :
    ENNReal.ofReal (Real.exp (-volume.real (B ∩ ⋃ j ∈ I, U j))) =
      ∏ j ∈ I, ENNReal.ofReal (Real.exp (-volume.real (B ∩ U j))) := by
  simp only [inter_iUnion]
  have h := measureReal_biUnion_finset (μ := (volume : Measure (Space d))) (s := I)
    (f := fun i => B ∩ U i)
    (fun i hi j hj hij => (hdj hi hj hij).mono inter_subset_right inter_subset_right)
    (fun i hi => hB.inter (hU i hi)) (fun _ _ => ne_top_of_le_ne_top hfin (measure_mono inter_subset_left))
  rw [h,← Finset.sum_neg_distrib,Real.exp_sum,ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]

/-- The outside-cutoff outcome requires all the protected regions to
survive the same global radius. This formula uses the actual cloud. -/
theorem protected_race_no_hit {d : ℕ} {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg)
    (I : Finset ι) (U : ι → Set (Space d)) (hU : ∀ i ∈ I, MeasurableSet (U i))
    (hdj : (I : Set ι).PairwiseDisjoint U) (c : Space d) (L : ℝ≥0) :
    μ {ω | protectedSearch (⋃ j ∈ I, U j) c L (cfg ω) = Sum.inr ()} =
      ∏ j ∈ I, ENNReal.ofReal (Real.exp (-volume.real (closedBall c L ∩ U j))) := by
  rw [protectedSearch_no_hit hp (I.measurableSet_biUnion hU),inter_comm]
  exact disjoint_void_product I U hU hdj _ measurableSet_closedBall (measure_closedBall_lt_top.ne)

/-- The first discovery in region i has the product of all the survival
factors as its Lebesgue density. A is an arbitrary Borel landing test. -/
theorem protected_race_winner_density {d : ℕ} {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg) (hd : 0 < d)
    (I : Finset ι) (U : ι → Set (Space d)) (hU : ∀ i ∈ I, MeasurableSet (U i))
    (hdj : (I : Set ι).PairwiseDisjoint U) (c : Space d) (L : ℝ≥0) {i : ι} (hi : i ∈ I)
    {A : Set (Space d)} (hA : MeasurableSet A) :
    μ {ω | ∃ w ∈ A ∩ U i, protectedSearch (⋃ j ∈ I, U j) c L (cfg ω) = Sum.inl w} =
      ∫⁻ w in (A ∩ U i) ∩ closedBall c L, ∏ j ∈ I,
        ENNReal.ofReal (Real.exp (-volume.real (ball c (dist c w) ∩ U j))) := by
  rw [protectedSearch_hit_density hp hd (I.measurableSet_biUnion hU) (hA.inter (hU i hi))]
  have hs : (A ∩ U i) ∩ closedBall c L ⊆ ⋃ j ∈ I, U j := fun _ h => mem_iUnion₂.mpr ⟨i,hi,h.1.2⟩
  rw [inter_eq_left.mpr hs]
  exact lintegral_congr fun w => disjoint_void_product I U hU hdj _ measurableSet_ball measure_ball_lt_top.ne

end Capacity.Paper62
