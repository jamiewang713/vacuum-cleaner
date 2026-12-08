import Paper62.LargeRouteSeparated
import Paper62.ComparableRouteTube

/-! The large-monitor test when the two radii have bounded ratio. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped Classical NNReal ENNReal
namespace Capacity.Paper62

theorem large_route_comparable_case {K : ℝ} (hK : 1 ≤ K) :
    ∃ B : ℝ, 0 < B ∧ ∀ {d N T m H : ℕ} {R s h : ℝ}, LargeRouteScales d N R s h T m H →
      ∀ {Q : Measure (BrownianTrajectory d)}, StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q →
      ∀ (v x o : Space d) {σ : ℝ}, σ ∈ Icc 0.1 0.4 → dist x o ≤ 2.7*R →
      dist v x ≤ s+3*unitVolumeRadius d+3 → R ≤ K*s →
      ENNReal.ofReal (Real.exp (-B*d)) ≤ Q (largeMonitorRoute v x o σ R s T m H) := by
  obtain ⟨B,Bp,route⟩ := comparable_route_tube hK
  refine ⟨B,Bp,?_⟩
  intro d N T m H R s h sc Q hQ v x o σ band center near upper
  have tube := route sc hQ v x o band center near upper m (sc.cutoff_lt_cut.trans_le (Nat.div_le_self ..))
    (sc.avoid_lt_half.trans sc.half_lt_end) sc.travel_lower sc.travel_upper sc.stay_upper
  apply tube.trans (measure_mono ?_)
  rintro f ⟨early,collar,late⟩
  refine ⟨fun j hj => by linarith only [early j hj,sc.testRadius],?_,fun j hj => collar j ⟨hj.1.le,hj.2⟩,?_,?_⟩
  · intro j hj
    by_cases before : j ≤ T
    · linarith only [dist_triangle (v+σ • f (j:ℕ)) x o,early j before,center,sc.radius_ratio,sc.radius]
    · linarith only [collar j ⟨le_of_not_ge before,hj⟩,sc.radius]
  · intro j hj
    linarith only [(late j ⟨sc.avoid_lt_half.le.trans hj.1,hj.2⟩).1,sc.radius]
  · intro j hj
    have err := Real.rpow_le_rpow (Nat.cast_nonneg j) (Nat.cast_le.mpr hj.2 : (j:ℝ) ≤ (T+H:ℕ)) (by norm_num : (0:ℝ)≤2/5)
    linarith only [(late j hj).2,err,sc.final_error,sc.radius_ratio,sc.radius]

/-- A single absolute exponent works in both radius ranges, before the
exponential lower cutoff for the monitoring family is fixed. -/
theorem large_monitor_brownian_route :
    ∃ B : ℝ, 0 < B ∧ ∀ h : ℝ, 0 < h → ∀ᶠ d : ℕ in atTop,
      ∀ {N T m H : ℕ} {R s : ℝ}, LargeRouteScales d N R s h T m H →
      ∀ {Q : Measure (BrownianTrajectory d)}, StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q →
      ∀ (v x o : Space d) {σ : ℝ}, σ ∈ Icc 0.1 0.4 → dist x o ≤ 2.7*R →
      dist v x ≤ s+3*unitVolumeRadius d+3 → Real.exp (h*d) ≤ s →
      ENNReal.ofReal (Real.exp (-B*d)) ≤ Q (largeMonitorRoute v x o σ R s T m H) := by
  obtain ⟨B,M,Bp,hM,far⟩ := large_route_separated_case
  obtain ⟨C,Cp,near⟩ := large_route_comparable_case (K := 10000*(M+4)) (by linarith)
  refine ⟨max B C,Bp.trans_le (le_max_left ..),?_⟩
  intro h hh
  filter_upwards [far h hh] with d sep
  intro N T m H R s sc Q hQ v x o σ band center start hlo
  have cost (D : ℝ) (hD : D ≤ max B C) : ENNReal.ofReal (Real.exp (-(max B C)*d)) ≤ ENNReal.ofReal (Real.exp (-D*d)) :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hD) (Nat.cast_nonneg d)))
  by_cases small : (M+4)*s ≤ R/10000
  · exact (cost B (le_max_left ..)).trans (sep sc hQ v x o band center start hlo small)
  · exact (cost C (le_max_right ..)).trans (near sc hQ v x o band center start (by linarith [lt_of_not_ge small]))

end Capacity.Paper62
