import Paper62.BrownianLatePotential
import Paper62.BrownianRemoteReturn

/-! The eventual hitting estimate integrated over the Gaussian position at a deterministic
time, uniformly in its translated mean. This estimate is used in the dyadic sum on page 23. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped ENNReal NNReal
namespace Capacity.Paper62

private theorem future_hit_times_green {d : ℕ} {Q : Measure (BrownianTrajectory d)}
    (hQ : StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q)
    (hd : 3≤d) (u : Space d) {r : ℝ} (rp : 0<r) :
    Q {f | ∃ h : ℝ≥0, ‖u+f h‖<r} * radialGreen d r ≤ radialGreen d ‖u‖ := by
  let := hQ.gaussian.isProbabilityMeasure
  by_cases pos : 0<‖u‖
  · have hit := brownian_remote_ball_hit hQ hd u 0 (by simpa using pos)
      (by norm_num : (0:ℝ)<1) rp
    rw [radialGreen_ratio hd rp pos]
    apply mul_le_mul_left
    apply (measure_mono ?_).trans (by simpa only [dist_zero_right] using hit)
    rintro f ⟨h,near⟩
    exact ⟨h,by simpa only [one_smul,dist_zero_right] using near.le⟩
  · apply (mul_le_mul_left (prob_le_one (μ:=Q)) _).trans
    rw [one_mul]
    exact radialGreen_antitone (norm_nonneg _) ((le_of_not_gt pos).trans rp.le)

/-- Transfer a deterministic-time bound on the expected potential to every later hit. -/
theorem brownian_late_open_ball_of_potential {d : ℕ} {Q : Measure (BrownianTrajectory d)}
    (hQ : StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q)
    (hd : 6≤d) (z : Space d) {r : ℝ} (rp : 0<r) {t : ℝ≥0} {s : ℝ} (sp : 0<s)
    (potential : (∫⁻ f, radialGreen d ‖z+f t‖ ∂Q)≤radialGreen d s) :
    Q {f | ∃ h : ℝ≥0, ‖z+f (t+h)‖<r} ≤ ENNReal.ofReal ((r/s)^(d-2)) := by
  let := hQ.gaussian.isProbabilityMeasure
  let U (f : BrownianTrajectory d) := z+f t
  let E : Set (Space d × BrownianTrajectory d) := {p | ∃ h : ℝ≥0, ‖p.1+p.2 h‖<r}
  have mE : MeasurableSet E := by
    simp only [E,ofPred_exists]
    exact (isOpen_iUnion fun h => isOpen_lt ((continuous_fst.add ((continuous_eval_const h).comp continuous_snd)).norm) continuous_const).measurableSet
  have mU : Measurable U := measurable_const.add (measurable_trajectory_eval t)
  have past : Measurable[euclideanBrownianPast (fun s (f : BrownianTrajectory d) => f s) t] U :=
    measurable_const.add (euclideanBrownianPast_eval le_rfl)
  have mA : Measurable (trajectoryAfter (d:=d) t) := measurable_trajectory
    (fun h => (hQ.measurable (t+h)).sub (hQ.measurable t))
  have event : {f : BrownianTrajectory d | ∃ h : ℝ≥0, ‖z+f (t+h)‖<r} =
      (fun f => (U f,trajectoryAfter t f)) ⁻¹' E := by
    ext f
    change (∃ h : ℝ≥0, ‖z+f (t+h)‖<r) ↔ ∃ h : ℝ≥0, ‖z+f t+(f (t+h)-f t)‖<r
    exact exists_congr fun h => by rw [show z+f t+(f (t+h)-f t)=z+f (t+h) by abel]
  rw [event,← Measure.map_apply (mU.prodMk mA) mE,trajectoryAfter_joint hQ t past,Measure.prod_apply mE]
  have nonzero : radialGreen d r ≠ 0 := by
    rw [radialGreen_eq (by omega) rp,ne_eq,ENNReal.ofReal_eq_zero,not_le]
    have dr : (6:ℝ) ≤ d := by exact_mod_cast hd
    exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.Gamma_pos_of_pos (by linarith only [dr]))
  have finite : radialGreen d r ≠ ∞ := by rw [radialGreen_eq (by omega) rp]; exact ENNReal.ofReal_ne_top
  apply (ENNReal.mul_le_mul_iff_left nonzero finite).mp
  rw [← radialGreen_ratio (by omega) rp sp]
  rw [← lintegral_mul_const' _ _ finite]
  apply (lintegral_mono (fun u => future_hit_times_green hQ (by omega) u rp)).trans
  have mg : Measurable (fun a : Space d => radialGreen d ‖a‖) := (measurable_radialGreen d).comp measurable_id.norm
  rw [lintegral_map mg mU]
  exact potential

/-- After waiting t, the probability of ever entering the radius-r ball is at most
(r/√t)^(d-2), uniformly over the center and initial offset in standard Brownian units. -/
theorem brownian_late_open_ball {d : ℕ} {Q : Measure (BrownianTrajectory d)}
    (hQ : StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q)
    (hd : 6≤d) (z : Space d) {r : ℝ} (rp : 0<r) {t : ℝ≥0} (tp : 0<t) :
    Q {f | ∃ h : ℝ≥0, ‖z+f (t+h)‖<r} ≤ ENNReal.ofReal ((r/Real.sqrt t)^(d-2)) := by
  exact brownian_late_open_ball_of_potential hQ hd z rp (Real.sqrt_pos.mpr (show (0:ℝ)<t from tp))
    (brownian_late_potential hd hQ z tp)

/-- Physical scaling and passage from open to closed balls for any uniform
late-return length scale. -/
theorem brownian_late_ball_hit_of_open {d : ℕ} {Q : Measure (BrownianTrajectory d)}
    (v x : Space d) {σ r : ℝ} (sp : 0<σ) (rp : 0<r) {t : ℝ≥0} {s : ℝ} (late : ∀ (z : Space d) (a : ℝ), 0<a →
      Q {f | ∃ h : ℝ≥0, ‖z+f (t+h)‖<a}≤ENNReal.ofReal ((a/s)^(d-2))) :
    Q {f | ∃ u : ℝ≥0, t≤u ∧ dist (v+σ • f u) x≤r} ≤ ENNReal.ofReal ((r/(σ*s))^(d-2)) := by
  let z := σ⁻¹ • (v-x)
  have eq (w : Space d) : dist (v+σ • w) x = σ*‖z+w‖ := by
    rw [dist_eq_norm,show v+σ • w-x=σ • (z+w) by
      dsimp [z]; rw [smul_add,smul_smul,mul_inv_cancel₀ sp.ne',one_smul]; abel,
      norm_smul,Real.norm_of_nonneg sp.le]
  have limit : Filter.Tendsto (fun a : ℝ => ENNReal.ofReal ((a/(σ*s))^(d-2)))
      (nhdsWithin r (Ioi r)) (nhds (ENNReal.ofReal ((r/(σ*s))^(d-2)))) := by
    exact ((ENNReal.continuous_ofReal.comp (show Continuous (fun a : ℝ => (a/(σ*s))^(d-2)) by fun_prop)).tendsto r).mono_left nhdsWithin_le_nhds
  apply le_of_tendsto_of_tendsto tendsto_const_nhds limit
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ra : r<a := ha
  have sub : {f : BrownianTrajectory d | ∃ u : ℝ≥0, t≤u ∧ dist (v+σ • f u) x≤r} ⊆
      {f | ∃ h : ℝ≥0, ‖z+f (t+h)‖<a/σ} := by
    rintro f ⟨u,tu,hit⟩
    refine ⟨u-t,?_⟩
    rw [add_tsub_cancel_of_le tu,lt_div_iff₀ sp,mul_comm,← eq]
    exact hit.trans_lt ra
  simpa only [div_div] using (measure_mono sub).trans (late z (a/σ) (div_pos (rp.trans ra) sp))

/-- Physical units, arbitrary translated starting point, and all continuous times after
the cut. The positive radius can include the entire comparison error on a dyadic block. -/
theorem brownian_late_ball_hit {d : ℕ} {Q : Measure (BrownianTrajectory d)}
    (hQ : StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q)
    (hd : 6≤d) (v x : Space d) {σ r : ℝ} (sp : 0<σ) (rp : 0<r) {t : ℝ≥0} (tp : 0<t) :
    Q {f | ∃ u : ℝ≥0, t≤u ∧ dist (v+σ • f u) x≤r} ≤ ENNReal.ofReal ((r/(σ*Real.sqrt t))^(d-2)) := by
  exact brownian_late_ball_hit_of_open v x sp rp (fun z _ ap => brownian_late_open_ball hQ hd z ap tp)

end Capacity.Paper62
