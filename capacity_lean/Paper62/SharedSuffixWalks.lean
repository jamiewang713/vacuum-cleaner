import Paper62.SharedSuffixInnovations
import Paper62.EntranceTerminalStep
import Paper62.EntranceComparisonLaw

/-! Comparison of two original walks continued with common proposals after different deterministic cuts. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal
namespace Capacity.Paper62

/-- The two full marginals are the original Poisson path laws. Each frozen prefix
is independent of the other full path. The comparison costs one unconditional join
exception at each cut, including when the cuts have different lengths. -/
theorem shared_suffix_walk_comparison {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg)
    (hc : Measurable cfg) (hd : 0<d) (v z : Space d) (a b m : ℕ) (r : ℝ) (u k : ℕ → ℝ) :
    let ν := Measure.infinitePi (fun _ : ℕ => μ)
    ∃ Q : Measure (Path d × Path d), HasLaw Prod.fst (poissonGreedyLaw μ cfg v) Q ∧
      HasLaw Prod.snd (poissonGreedyLaw μ cfg z) Q ∧
      IndepFun (fun w => freezePath a w.1) Prod.snd Q ∧ IndepFun Prod.fst (fun w => freezePath b w.2) Q ∧
      Q {w | dist (w.1 a) (w.2 b)≤r ∧ ∃ j≤m, r+u j+k j<dist (w.1 (a+j)) (w.2 (b+j))} ≤
        ν {w | ∃ j≤m, u j<‖intervalJoin cfg 0 a j w‖} + ν {w | ∃ j≤m, k j<‖intervalJoin cfg 0 b j w‖} := by
  intro ν
  let P := Measure.pi (fun _ : Fin 3 => ν)
  obtain ⟨L,R,lw,rw',li,ri,same⟩ := shared_suffix_innovations μ a b
  let W (x : Space d) (s : ℕ → Ω) (j : ℕ) := x+intervalEndpoint cfg 0 j s
  have meas (x : Space d) : Measurable (W x) := measurable_pi_lambda _ fun j =>
    measurable_const.add ((measurable_pi_apply j).comp (measurable_intervalPath hc 0))
  let π := fun p => (W v (L p),W z (R p))
  have mp : Measurable π := ((meas v).comp lw.measurable).prodMk ((meas z).comp rw'.measurable)
  let Q := P.map π
  have lv : HasLaw (fun p => W v (L p)) (poissonGreedyLaw μ cfg v) P := (entrance_walk_law hp hc hd v).comp lw.hasLaw
  have rv : HasLaw (fun p => W z (R p)) (poissonGreedyLaw μ cfg z) P := (entrance_walk_law hp hc hd z).comp rw'.hasLaw
  let : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  refine ⟨Q,⟨measurable_fst.aemeasurable,(Measure.map_map measurable_fst mp).trans lv.map_eq⟩,
    ⟨measurable_snd.aemeasurable,(Measure.map_map measurable_snd mp).trans rv.map_eq⟩,?_,?_,?_⟩
  · apply indepFun_on_joint_law mp ((measurable_freezePath a).comp measurable_fst) measurable_snd
    exact (frozen_walk_prefix_indep (L:=L) hc v li).comp measurable_id (meas z)
  · apply indepFun_on_joint_law mp measurable_fst ((measurable_freezePath b).comp measurable_snd)
    exact ((frozen_walk_prefix_indep (L:=R) hc z ri.symm).comp measurable_id (meas v)).symm
  let bad (c : ℕ) (e : ℕ → ℝ) := {w | ∃ j≤m, e j<‖intervalJoin cfg 0 c j w‖}
  let event := {w : Path d × Path d | dist (w.1 a) (w.2 b)≤r ∧ ∃ j≤m, r+u j+k j<dist (w.1 (a+j)) (w.2 (b+j))}
  have me : MeasurableSet event := by
    simp only [event,ofPred_and,ofPred_exists]
    refine (measurableSet_le (((measurable_pi_apply a).comp measurable_fst).dist ((measurable_pi_apply b).comp measurable_snd)) measurable_const).inter ?_
    exact MeasurableSet.iUnion fun j => (MeasurableSet.const _).inter (measurableSet_lt measurable_const
      (((measurable_pi_apply (a+j)).comp measurable_fst).dist ((measurable_pi_apply (b+j)).comp measurable_snd)))
  change P.map π event≤ν (bad a u)+ν (bad b k)
  rw [Measure.map_apply mp me]
  apply le_trans (measure_mono (t:=L ⁻¹' bad a u ∪ R ⁻¹' bad b k) ?_) ((measure_union_le ..).trans ?_)
  · rintro p ⟨tip,j,hj,far⟩
    by_cases fail : u j<‖intervalJoin cfg 0 a j (L p)‖
    · exact Or.inl ⟨j,hj,fail⟩
    apply Or.inr
    refine ⟨j,hj,lt_of_not_ge ?_⟩
    intro close
    have tail : intervalEndpoint cfg a j (L p)=intervalEndpoint cfg b j (R p) := by
      unfold intervalEndpoint intervalPath
      rw [show (fun i => L p (a+i))=(fun i => R p (b+i)) from funext (same p)]
    have diff : W v (L p) (a+j)-W z (R p) (b+j)=
        (W v (L p) a-W z (R p) b)+intervalJoin cfg 0 a j (L p)-intervalJoin cfg 0 b j (R p) := by
      simp only [W,intervalJoin,zero_add,tail]; abel
    change dist (W v (L p) a) (W z (R p) b)≤r at tip
    change r+u j+k j<dist (W v (L p) (a+j)) (W z (R p) (b+j)) at far
    rw [dist_eq_norm,diff] at far
    rw [dist_eq_norm] at tip
    exact far.not_ge ((norm_sub_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add tip (le_of_not_gt fail))) close))
  · apply add_le_add
    · exact (Measure.le_map_apply lw.measurable.aemeasurable _).trans_eq (congrArg (fun M : Measure (ℕ → Ω) => M (bad a u)) lw.map_eq)
    · exact (Measure.le_map_apply rw'.measurable.aemeasurable _).trans_eq (congrArg (fun M : Measure (ℕ → Ω) => M (bad b k)) rw'.map_eq)

end Capacity.Paper62
