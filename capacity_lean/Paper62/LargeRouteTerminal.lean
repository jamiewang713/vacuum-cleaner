import Paper62.BrownianRouteSegments
import Paper62.BrownianRemoteReturn
import Paper62.LargeRouteReturns

/-! The inward and stationary segments after the remote endpoint on page
15. Their cost is fixed before the separation multiplier is selected. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped Classical NNReal ENNReal Topology
namespace Capacity.Paper62
variable {d : ℕ}

private theorem inward_segment_geometry {u o : Space d} {σ R : ℝ} (hR : 0 < R)
    {T S : ℝ≥0} (hT : 0 < T) {a b : ℝ} (ha : a ≤ R/20000) (hb : b ≤ R/20000)
    (start : dist u o ≤ 2.7002*R) (f : BrownianTrajectory d)
    (one : f ∈ segmentTube σ T (o-u) a) (two : trajectoryAfter T f ∈ segmentTube σ S 0 b) :
    (∀ t ≤ T+S, dist (u+σ • f t) o ≤ 2.7003*R) ∧
    ∀ t ∈ Icc T (T+S), dist (u+σ • f t) o ≤ 0.9*R := by
  have Tp : (0:ℝ) < T := hT
  have atT := one T le_rfl
  change ‖σ • f T-((T:ℝ)/T) • (o-u)‖ ≤ a at atT
  rw [div_self Tp.ne',one_smul] at atT
  have ez : dist (u+σ • f T) o ≤ a := by
    rw [dist_eq_norm,show u+σ • f T-o = σ • f T-(o-u) by abel]; exact atT
  have final (t : ℝ≥0) (ht : T ≤ t) (hS : t ≤ T+S) : dist (u+σ • f t) o ≤ 0.9*R := by
    have inc := two (t-T) ((tsub_le_iff_right).mpr (by simpa only [add_comm] using hS))
    change ‖σ • (f (T+(t-T))-f T)-_ • (0:Space d)‖ ≤ b at inc
    rw [smul_zero,sub_zero,add_tsub_cancel_of_le ht] at inc
    have eq : dist (u+σ • f t) (u+σ • f T) = ‖σ • (f t-f T)‖ := by rw [dist_add_left,dist_eq_norm,smul_sub]
    linarith [dist_triangle (u+σ • f t) (u+σ • f T) o]
  refine ⟨?_,fun t ht => final t ht.1 ht.2⟩
  intro t ht
  by_cases before : t ≤ T
  · let q := (t:ℝ)/T
    have qp : 0 ≤ q := div_nonneg t.coe_nonneg Tp.le
    have q₁ : q ≤ 1 := (div_le_one Tp).mpr before
    have eq : u+σ • f t-o = (σ • f t-q • (o-u))+(1-q) • (u-o) := by
      simp only [sub_smul,one_smul,smul_sub]; abel
    have near := one t before
    change ‖σ • f t-q • (o-u)‖ ≤ a at near
    have n : ‖(1-q) • (u-o)‖ ≤ dist u o := by
      rw [norm_smul,Real.norm_of_nonneg (by linarith),dist_eq_norm]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    rw [dist_eq_norm,eq]
    exact (norm_add_le _ _).trans (by linarith)
  · exact (final t (le_of_not_ge before) ht).trans (by linarith)

/-- From any start in the narrow collar, an inward segment and a
stationary segment have exponential cost independent of the earlier
entrance distance, the monitor cutoff and the two durations. -/
theorem large_route_terminal_tube :
    ∃ L : ℝ, 0 < L ∧ ∀ {d : ℕ}, 0 < d → ∀ {Q : Measure (BrownianTrajectory d)},
      StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q →
      ∀ (u o : Space d) {σ R : ℝ}, 0 < R → σ ∈ Icc 0.1 0.4 → dist u o ≤ 2.7002*R →
      ∀ (T S : ℝ≥0), 0 < T → 0 < S → R/2 ≤ Real.sqrt d*Real.sqrt T →
      Real.sqrt d*Real.sqrt T ≤ 2*R → Real.sqrt d*Real.sqrt S ≤ 2*R →
      Real.exp (-L*d) ≤ Q.real {f | (∀ t ≤ T+S, dist (u+σ • f t) o ≤ 2.7003*R) ∧
        ∀ t ∈ Icc T (T+S), dist (u+σ • f t) o ≤ 0.9*R} := by
  obtain ⟨L,hL,pair⟩ := brownian_two_segment_tube (by norm_num : (0:ℝ)<1/40000) (by norm_num : (0:ℝ) ≤ 6)
  refine ⟨L,hL,?_⟩
  intro d hd Q hQ u o σ R hR band start T S hT hS lower upper upper'
  let := hQ.gaussian.isProbabilityMeasure
  have move : ‖o-u‖ ≤ 6*Real.sqrt d*Real.sqrt T := by
    rw [← dist_eq_norm,dist_comm]; linarith
  have zero : ‖(0:Space d)‖ ≤ 6*Real.sqrt d*Real.sqrt S := by rw [norm_zero]; positivity
  have bound := ENNReal.toReal_mono (measure_ne_top Q _) (pair hd hQ T S hT hS band (o-u) 0 move zero)
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at bound
  apply bound.trans (measureReal_mono (μ := Q) ?_ (measure_ne_top Q _))
  intro f hf
  exact inward_segment_geometry hR hT (by linarith : (1/40000)*Real.sqrt d*Real.sqrt T ≤ R/20000)
    (by linarith : (1/40000)*Real.sqrt d*Real.sqrt S ≤ R/20000) start f hf.1 hf.2

/-- From the remote endpoint, the test simultaneously remains in the
collar, spends the final interval in the central ball and avoids the test
ball with the full absolute-time comparison error. -/
theorem large_route_remote_continuation :
    ∃ L M : ℝ, 0 < L ∧ 8 ≤ M ∧ ∀ h : ℝ, 0 < h → ∀ᶠ d : ℕ in atTop,
      ∀ {Q : Measure (BrownianTrajectory d)}, StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q →
      ∀ (u x o : Space d) {σ R s : ℝ}, 0 < R → σ ∈ Icc 0.1 0.4 → dist u o ≤ 2.7002*R →
      Real.exp (h*d) ≤ s → M*s ≤ dist u x → ∀ (q J : ℕ), (q:ℝ) ≤ s^2 →
      ∀ (T S : ℝ≥0), 0 < T → 0 < S → R/2 ≤ Real.sqrt d*Real.sqrt T →
      Real.sqrt d*Real.sqrt T ≤ 2*R → Real.sqrt d*Real.sqrt S ≤ 2*R →
      Real.exp (-L*d)/2 ≤ Q.real {f | (∀ t ≤ T+S, dist (u+σ • f t) o ≤ 2.7003*R) ∧
        (∀ t ∈ Icc T (T+S), dist (u+σ • f t) o ≤ 0.9*R) ∧
        ∀ j ≤ J, 2*s+((q+j:ℕ):ℝ)^(2/5:ℝ) < dist (u+σ • f j) x} := by
  obtain ⟨L,Lp,inward⟩ := large_route_terminal_tube
  obtain ⟨M,hM,remote⟩ := remote_return_below_tube L Lp.le
  refine ⟨L,M,Lp,hM,?_⟩
  intro h hh
  have grow := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hh
  filter_upwards [grow.eventually_ge_atTop (80*(L+1)),large_route_expanding_return hh,
    eventually_ge_atTop 4] with d loglo tail hd
  intro Q hQ u x o σ R s hR band start hlo sep q J hq T S hT hS lower upper upper'
  let := hQ.gaussian.isProbabilityMeasure
  have sp := (Real.exp_pos _).trans_le hlo
  have dr : (4:ℝ) ≤ d := by exact_mod_cast hd
  have ls : 80*(L+1) ≤ Real.log s := loglo.trans ((Real.le_log_iff_exp_le sp).mpr hlo)
  have four : 4 ≤ s := by linarith [Real.add_one_le_exp (h*d)]
  let A := {f : BrownianTrajectory d | (∀ t ≤ T+S, dist (u+σ • f t) o ≤ 2.7003*R) ∧
    ∀ t ∈ Icc T (T+S), dist (u+σ • f t) o ≤ 0.9*R}
  let E := {f : BrownianTrajectory d | ∃ t : ℝ≥0, dist (u+σ • f t) x ≤ 4*s}
  let F := {f : BrownianTrajectory d | ∃ j : ℕ, s ≤ j ∧ q ≤ j ∧ j ≤ J ∧ ‖u+σ • f j-x‖ ≤ 3*((q+j:ℕ):ℝ)^(2/5:ℝ)}
  have good : Real.exp (-L*d) ≤ Q.real A := inward (by omega) hQ u o hR band start T S hT hS lower upper upper'
  have bad₁ : Q.real E ≤ Real.exp (-L*d)/4 := ENNReal.toReal_le_of_le_ofReal (by positivity)
    (remote hd hQ u x sp (by linarith [band.1]) sep)
  have bad₂ : Q.real F ≤ Real.exp (-L*d)/4 := by
    apply (tail hQ u x band.1 hlo q J).trans
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr
    apply (mul_le_mul_of_nonneg_left (show (4:ℝ) ≤ Real.exp 4 by linarith [Real.add_one_le_exp 4]) (Real.exp_pos _).le).trans
    rw [← Real.exp_add,Real.exp_le_exp]
    nlinarith only [mul_le_mul_of_nonneg_left ls (Nat.cast_nonneg d),dr]
  have sub : A \ (E ∪ F) ⊆ {f : BrownianTrajectory d | (∀ t ≤ T+S, dist (u+σ • f t) o ≤ 2.7003*R) ∧
      (∀ t ∈ Icc T (T+S), dist (u+σ • f t) o ≤ 0.9*R) ∧
      ∀ j ≤ J, 2*s+((q+j:ℕ):ℝ)^(2/5:ℝ) < dist (u+σ • f j) x} := by
    rintro f ⟨geom,avoid⟩
    refine ⟨geom.1,geom.2,?_⟩
    intro j hj
    by_cases near : ((q+j:ℕ):ℝ)^(2/5:ℝ) ≤ s
    · have far : 4*s < dist (u+σ • f j) x := lt_of_not_ge fun hit => avoid (Or.inl ⟨j,hit⟩)
      linarith
    · have big := Real.rpow_lt_rpow (by linarith : 0 ≤ s) (lt_of_not_ge near) (by norm_num : (0:ℝ)<5/2)
      rw [← Real.rpow_mul (Nat.cast_nonneg _),show (2/5:ℝ)*(5/2)=1 by norm_num,Real.rpow_one,Nat.cast_add] at big
      have sq : s^(5/2:ℝ) = s^2*Real.sqrt s := by
        rw [show (5/2:ℝ)=2+1/2 by norm_num,Real.rpow_add sp,Real.rpow_two,Real.sqrt_eq_rpow]
      have root : 2 ≤ Real.sqrt s := (Real.le_sqrt (by norm_num) sp.le).mpr (by linarith)
      have dt := mul_le_mul_of_nonneg_left root (sq_nonneg s)
      rw [sq] at big
      have sj : s ≤ j := by nlinarith [mul_nonneg sp.le (show 0 ≤ s-1 by linarith)]
      have qj : q ≤ j := by exact_mod_cast (show (q:ℝ) ≤ j by linarith)
      have far : 3*((q+j:ℕ):ℝ)^(2/5:ℝ) < ‖u+σ • f j-x‖ := lt_of_not_ge fun hit => avoid (Or.inr ⟨j,sj,qj,hj,hit⟩)
      rw [dist_eq_norm]; linarith [lt_of_not_ge near]
  apply le_trans _ (measureReal_mono (μ := Q) sub (measure_ne_top Q _))
  linarith only [good,bad₁,bad₂,measureReal_union_le (μ := Q) E F,
    le_measureReal_sdiff (μ := Q) (s₁ := A) (s₂ := E ∪ F) (measure_ne_top Q _)]

end Capacity.Paper62
