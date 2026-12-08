import Paper62.BrownianTrajectorySplit

/-! Restart of the entire vector trajectory at a countably valued stopping time. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal Function

namespace Capacity.Paper62

private theorem map_on_partition {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    (P : Measure Ω) {J : Ω → ℕ} (mJ : Measurable J) (X : ℕ → Ω → A) (mX : ∀ j, Measurable (X j)) :
    P.map (fun w => X (J w) w) = Measure.sum (fun j => (P.restrict {w | J w = j}).map (X j)) := by
  let cell (j : ℕ) := {w | J w = j}
  have mc (j : ℕ) : MeasurableSet (cell j) := mJ (measurableSet_singleton j)
  have hd : Pairwise (Disjoint on cell) := by
    intro i j hij
    exact disjoint_left.mpr fun w (hi : J w = i) (hj : J w = j) => hij (hi.symm.trans hj)
  have hall : ⋃ j, cell j = univ := eq_univ_of_forall fun w => mem_iUnion.mpr ⟨J w,rfl⟩
  have hp := Measure.restrict_iUnion (μ := P) hd mc
  rw [hall,Measure.restrict_univ] at hp
  have mm : Measurable (Function.uncurry X) := measurable_from_prod_countable_right mX
  have mx : Measurable (fun w => X (J w) w) := mm.comp (mJ.prodMk measurable_id)
  calc
    _ = (Measure.sum (fun j => P.restrict (cell j))).map (fun w => X (J w) w) := congrArg _ hp
    _ = _ := by
      rw [Measure.map_sum mx.aemeasurable]
      apply congrArg Measure.sum
      funext j
      apply Measure.map_congr
      filter_upwards [ae_restrict_mem (μ := P) (mc j)] with w hw
      change J w = j at hw
      rw [hw]

/-- Each cell is known at its own cut. The observation may also depend on
the cell, provided its value there uses only the path up to that cut. -/
theorem trajectoryAfter_countable_restart {d : ℕ} {Q : Measure (BrownianTrajectory d)}
    (hQ : StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q)
    (J : BrownianTrajectory d → ℕ) (time : ℕ → ℝ≥0)
    (hc : ∀ j, MeasurableSet[euclideanBrownianPast (fun s (f : BrownianTrajectory d) => f s) (time j)]
      {w | J w = j}) {A : Type*} [MeasurableSpace A] (U : ℕ → BrownianTrajectory d → A)
    (hU : ∀ j, Measurable[euclideanBrownianPast (fun s (f : BrownianTrajectory d) => f s) (time j)] (U j)) :
    Q.map (fun w => (U (J w) w,trajectoryAfter (time (J w)) w)) =
      (Q.map (fun w => U (J w) w)).prod Q := by
  let : IsProbabilityMeasure Q := hQ.gaussian.isProbabilityMeasure
  have hp (j : ℕ) : euclideanBrownianPast (fun s (f : BrownianTrajectory d) => f s) (time j) ≤
      trajectoryMeasurableSpace d := brownianFamilyPast_le
    (fun i s => (EuclideanSpace.proj i).continuous.measurable.comp (hQ.measurable s)) _
  have mJ : Measurable J := measurable_to_countable' fun j => hp j _ (hc j)
  have mu (j : ℕ) : Measurable (U j) := (hU j).mono (hp j) le_rfl
  have ma (j : ℕ) : Measurable (trajectoryAfter (d := d) (time j)) :=
    measurable_trajectory fun s => (hQ.measurable (time j+s)).sub (hQ.measurable _)
  have h := map_on_partition Q mJ (fun j w => (U j w,trajectoryAfter (time j) w))
    (fun j => (mu j).prodMk (ma j))
  rw [h,map_on_partition Q mJ U mu,Measure.prod_sum_left]
  apply congrArg Measure.sum
  funext j
  exact trajectoryAfter_joint_restrict hQ (time j) (hU j) (hc j)

end Capacity.Paper62
