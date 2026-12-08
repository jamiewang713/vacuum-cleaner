import Paper62.BrownianWindow

/-! Gaussian bounds for the early part of the route, integer increments
and the resulting containment of the full open search balls on page 14. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal NNReal Topology Classical
namespace Capacity.Paper62
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → Space d}

private theorem route_maximum_tail (hd : 0 < d) (hB : StandardBrownianMotion B P)
    (hc : ∀ w, Continuous (fun t => B t w)) (T : ℝ≥0) {b : ℝ} (hb : 0 < b)
    (scale : 8*(T:ℝ)*d ≤ b^2) :
    P {w | ∃ t ≤ T, b < ‖B t w‖} ≤ ENNReal.ofReal (2*(5^d*Real.exp (-(b/2)^2/(8*T)))) := by
  let F (w : Ω) : BrownianTrajectory d := ⟨_,hc w⟩
  have mF : Measurable F := measurable_trajectory hB.measurable
  let Q := P.map F
  have hQ : StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q := standardBrownian_trajectory_law hB hc
  let := hQ.gaussian.isProbabilityMeasure
  have root : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have tail := brownian_maximum_tail_compare hQ hd T (div_pos hb root) (by
    rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg d),le_div_iff₀ (Nat.cast_pos.mpr hd)]
    exact scale)
  rw [show Real.sqrt d*(b/Real.sqrt d) = b by field_simp] at tail
  let A := {f : BrownianTrajectory d | b < trajectoryMaximum T f}
  have mA : MeasurableSet A := measurableSet_lt measurable_const (continuous_trajectoryMaximum T).measurable
  have sub : {w | ∃ t ≤ T, b < ‖B t w‖} ⊆ F ⁻¹' A := by
    rintro w ⟨t,ht,large⟩
    change b < trajectoryMaximum T (F w)
    by_contra! small
    have ht' := (trajectoryMaximum_le (T := T) (f := F w) hb.le).mp small t ht
    exact large.not_ge ht'
  apply (measure_mono sub).trans
  rw [← Measure.map_apply mF mA]
  change Q A ≤ _
  rw [← ENNReal.ofReal_toReal (measure_ne_top Q A)]
  exact ENNReal.ofReal_le_ofReal tail

theorem route_scaled_maximum_bound (hd : 0 < d) (hB : StandardBrownianMotion B P)
    (hc : ∀ w, Continuous (fun t => B t w)) {T : ℝ≥0} (hT : 0 < T)
    {b E σ : ℝ} (hb : 0 < b) (hE : 0 ≤ E) (hσ : σ ∈ Icc (0:ℝ) 1)
    (budget : 32*(T:ℝ)*(E+4*d) ≤ b^2) :
    P {w | ∃ t ≤ T, b < ‖σ • B t w‖} ≤ ENNReal.ofReal (Real.exp (-E)) := by
  have Tp : (0:ℝ) < T := hT
  have d₁ : (1:ℝ) ≤ d := by exact_mod_cast hd
  have cap := mul_nonneg hE Tp.le
  have Td := mul_nonneg (Nat.cast_nonneg d : (0:ℝ)≤d) Tp.le
  have scale : 8*(T:ℝ)*d ≤ b^2 := by nlinarith
  have sub : {w | ∃ t ≤ T, b < ‖σ • B t w‖} ⊆ {w | ∃ t ≤ T, b < ‖B t w‖} := by
    rintro w ⟨t,ht,large⟩
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hσ.1] at large
    exact ⟨t,ht,large.trans_le (mul_le_of_le_one_left (norm_nonneg _) hσ.2)⟩
  apply ((measure_mono sub).trans (route_maximum_tail hd hB hc T hb scale)).trans (ENNReal.ofReal_le_ofReal ?_)
  have ex : -(b/2)^2/(8*T) ≤ -(E+4*d) := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have log5 : Real.log 5 ≤ 2 := (Real.log_le_iff_le_exp (by norm_num)).mpr (by
    rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
    nlinarith [Real.exp_one_gt_d9])
  have log2 : Real.log 2 ≤ 2 := log5.trans' (Real.log_le_log (by norm_num) (by norm_num))
  rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _),Real.log_mul (by norm_num) (by positivity),
    Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_pow,Real.log_exp,Real.log_exp]
  nlinarith [mul_le_mul_of_nonneg_left log5 (Nat.cast_nonneg d)]

/-- At the early cutoff the Brownian route stays within s/4 of its start
except with probability exp(-A d), for the indicated absolute choice of c*. -/
theorem route_early_displacement (hd : 0 < d) (hB : StandardBrownianMotion B P)
    (hc : ∀ w, Continuous (fun t => B t w)) {T : ℝ≥0} (hT : 0 < T)
    {s A σ : ℝ} (hs : 0 < s) (hA : 0 ≤ A) (hσ : σ ∈ Icc 0.1 0.4)
    (cutoff : 512*(A+4)*d*(T:ℝ) ≤ s^2) :
    P {w | ∃ t ≤ T, s/4 < ‖σ • B t w‖} ≤ ENNReal.ofReal (Real.exp (-(A*d))) := by
  apply route_scaled_maximum_bound hd hB hc hT (by positivity) (by positivity)
    ⟨by linarith [hσ.1],by linarith [hσ.2]⟩
  nlinarith

/-- Simultaneous bound for the integer Brownian increments through S. -/
theorem route_increment_tail (hd : 0 < d) (hB : StandardBrownianMotion B P)
    (hc : ∀ w, Continuous (fun t => B t w)) {σ R : ℝ} (hσ : σ ∈ Icc 0.1 0.4)
    (hR : 256*d ≤ R) (S : ℕ) :
    P {w | ∃ j < S, Real.sqrt R < ‖σ • (B (j+1 : ℕ) w-B j w)‖} ≤
      ENNReal.ofReal (S*Real.exp (-R/64)) := by
  have dp : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have rp : 0 < R := by linarith
  let E (j : ℕ) := {w | Real.sqrt R < ‖σ • (B (j+1 : ℕ) w-B j w)‖}
  have each (j : ℕ) : P (E j) ≤ ENNReal.ofReal (Real.exp (-R/64)) := by
    have cont (w) : Continuous (fun t : ℝ≥0 => B (j+t) w-B j w) :=
      ((hc w).comp (continuous_const.add continuous_id)).sub continuous_const
    have h := route_scaled_maximum_bound hd (standardBrownian_shift hB j) cont (T := 1) (by norm_num)
      (Real.sqrt_pos.mpr rp) (show 0 ≤ R/64 by positivity) (σ := σ) ⟨by linarith [hσ.1],by linarith [hσ.2]⟩
      (by rw [Real.sq_sqrt rp.le]; simp; linarith)
    have sub : E j ⊆ {w | ∃ t ≤ (1:ℝ≥0), Real.sqrt R < ‖σ • (B (j+t) w-B j w)‖} := by
      intro w hit
      exact ⟨1,le_rfl,by simpa only [E,Nat.cast_add,Nat.cast_one,mem_ofPred_eq] using hit⟩
    simpa only [neg_div] using (measure_mono sub).trans h
  have inc : {w | ∃ j < S, Real.sqrt R < ‖σ • (B (j+1 : ℕ) w-B j w)‖} ⊆ ⋃ j ∈ Finset.range S, E j := by
    rintro w ⟨j,hj,hw⟩
    exact mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr hj,hw⟩
  apply ((measure_mono inc).trans ((measure_biUnion_finset_le _ E).trans (Finset.sum_le_sum (fun j _ => each j)))).trans_eq
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg S),ENNReal.ofReal_natCast]

/-- Brownian confinement and the comparison error control every point of
each open search ball, including the final search of the test. -/
theorem route_search_balls {o : Space d} {R b e : ℝ} (margin : 3*e+b ≤ R)
    (W Y : Path d) (S : ℕ) (compare : ∀ j ≤ S, dist (W j) (Y j) ≤ e)
    (position : ∀ j < S, dist (Y j) o ≤ 3*R) (jump : ∀ j < S, dist (Y j) (Y (j+1)) ≤ b) :
    ∀ j < S, ball (W j) (dist (W j) (W (j+1))) ⊆ ball o (4*R) := by
  intro j hj z hz
  have before := compare j hj.le
  have after := compare (j+1) hj
  rw [dist_comm] at after
  apply mem_ball.mpr
  linarith [mem_ball.mp hz,dist_triangle z (W j) o,dist_triangle (W j) (Y j) o,
    dist_triangle (W j) (Y j) (W (j+1)),dist_triangle (Y j) (Y (j+1)) (W (j+1)),position j hj,jump j hj]

end Capacity.Paper62
