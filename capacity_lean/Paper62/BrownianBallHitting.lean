import Paper62.BrownianGreenPotential
import Capacity.BrownianVarianceReplacement

/-! The Newtonian hitting bound for the fresh Brownian test on page 15.
Stop the nonnegative potential at the first sampled visit to the ball. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Classical NNReal ENNReal
namespace Capacity.Paper62
variable {d : ℕ} {Q : Measure (BrownianTrajectory d)}

private theorem green_at_cut (hQ : StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q)
    (z : Space d) (t : ℝ≥0) {δ : ℝ≥0} (hδ : 0 < δ) {S : Set (BrownianTrajectory d)}
    (hS : MeasurableSet[euclideanBrownianPast (fun s (f : BrownianTrajectory d) => f s) t] S) :
    (∫⁻ f in S, radialGreen d ‖z+f (t+δ)‖ ∂Q) ≤ ∫⁻ f in S, radialGreen d ‖z+f t‖ ∂Q := by
  let := hQ.gaussian.isProbabilityMeasure
  let U (f : BrownianTrajectory d) := z+f t
  let F (p : Space d × BrownianTrajectory d) := radialGreen d ‖p.1+p.2 δ‖
  have mF : Measurable F := (measurable_radialGreen d).comp ((measurable_fst.add ((measurable_trajectory_eval δ).comp measurable_snd)).norm)
  have mU : Measurable U := measurable_const.add (measurable_trajectory_eval t)
  have past : Measurable[euclideanBrownianPast (fun s (f : BrownianTrajectory d) => f s) t] U :=
    measurable_const.add (euclideanBrownianPast_eval le_rfl)
  have joint := trajectoryAfter_joint_restrict hQ t past hS
  have mA : Measurable (trajectoryAfter (d := d) t) := measurable_trajectory
    (fun s => (hQ.measurable (t+s)).sub (hQ.measurable t))
  calc
    _ = ∫⁻ p, F p ∂((Q.restrict S).map fun f => (U f,trajectoryAfter t f)) := by
      rw [lintegral_map mF (mU.prodMk mA)]
      apply lintegral_congr; intro f
      change radialGreen d ‖z+f (t+δ)‖ = radialGreen d ‖z+f t+(f (t+δ)-f t)‖
      congr 2; abel
    _ = ∫⁻ u, ∫⁻ f, radialGreen d ‖u+f δ‖ ∂Q ∂((Q.restrict S).map U) := by
      rw [joint,lintegral_prod _ mF.aemeasurable]
    _ ≤ ∫⁻ u, radialGreen d ‖u‖ ∂((Q.restrict S).map U) :=
      lintegral_mono fun u => brownian_green_step hQ u hδ
    _ = _ := lintegral_map ((measurable_radialGreen d).comp measurable_id.norm) mU

/-- Sharp bound on hitting a closed ball on a regular observation grid.
It holds for every horizon and every positive mesh. -/
theorem brownian_grid_ball_hit (hQ : StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q)
    (hd : 3 ≤ d) (z : Space d) (hz : 0 < ‖z‖) {r : ℝ} (hr : 0 < r)
    {δ : ℝ≥0} (hδ : 0 < δ) (H : ℕ) :
    Q {f | ∃ j ≤ H, ‖z+f (j*δ)‖ ≤ r} ≤ ENNReal.ofReal ((r/‖z‖)^(d-2)) := by
  let := hQ.gaussian.isProbabilityMeasure
  let E (n : ℕ) := {f : BrownianTrajectory d | ∀ j ≤ n, r < ‖z+f (j*δ)‖}
  let V (n : ℕ) (f : BrownianTrajectory d) :=
    if f ∈ E n then radialGreen d ‖z+f (n*δ)‖ else radialGreen d r
  have mE (n : ℕ) : MeasurableSet (E n) := by
    simp only [E,ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_lt measurable_const ((measurable_const.add (measurable_trajectory_eval (j*δ))).norm)
  have past (n : ℕ) : MeasurableSet[euclideanBrownianPast (fun s (f : BrownianTrajectory d) => f s) (n*δ)] (E n) := by
    let := euclideanBrownianPast (fun s (f : BrownianTrajectory d) => f s) ((n:ℝ≥0)*δ)
    simp only [E,ofPred_forall]
    apply MeasurableSet.iInter; intro j; apply MeasurableSet.iInter; intro hj
    have time : (j:ℝ≥0)*δ ≤ (n:ℝ≥0)*δ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hδ.le
    have m := euclideanBrownianPast_eval (V := fun s (f : BrownianTrajectory d) => f s) time
    exact measurableSet_lt measurable_const ((measurable_const.add m).norm)
  have sub (n : ℕ) : E (n+1) ⊆ E n := fun _ hf j hj => hf j (Nat.le_succ_of_le hj)
  have low (n : ℕ) : (∫⁻ f, V n f ∂Q) ≤ radialGreen d ‖z‖ := by
    induction n with
    | zero =>
      apply le_trans (lintegral_mono_ae (g := fun _ => radialGreen d ‖z‖) ?_) (by simp)
      filter_upwards [hQ.zero_ae] with f hf
      by_cases h : f ∈ E 0
      · simp [V,h,hf]
      · have near : ‖z‖ ≤ r := by simpa [E,hf] using h
        simpa [V,h] using radialGreen_antitone (d := d) (norm_nonneg z) near
    | succ n ih =>
      apply le_trans _ ih
      rw [← lintegral_add_compl (V (n+1)) (mE n),← lintegral_add_compl (V n) (mE n)]
      apply add_le_add
      · calc
          _ ≤ ∫⁻ f in E n, radialGreen d ‖z+f ((n+1:ℕ)*δ)‖ ∂Q := by
            apply setLIntegral_mono' (mE n)
            intro f hf
            by_cases good : f ∈ E (n+1)
            · simp [V,good]
            · have near : ‖z+f ((n+1:ℕ)*δ)‖ ≤ r := le_of_not_gt fun far => good (fun j hj => by
                rcases Nat.lt_or_eq_of_le hj with lo|rfl
                · exact hf j (Nat.le_of_lt_succ lo)
                · exact far)
              simpa [V,good] using radialGreen_antitone (d := d) (norm_nonneg _) near
          _ ≤ ∫⁻ f in E n, radialGreen d ‖z+f (n*δ)‖ ∂Q := by
            simpa only [Nat.cast_add,Nat.cast_one,add_mul,one_mul] using green_at_cut hQ z (n*δ) hδ (past n)
          _ = _ := setLIntegral_congr_fun (mE n) fun f hf => by simp [V,hf]
      · apply setLIntegral_mono' (mE n).compl
        intro f hf
        have hn : f ∉ E n := hf
        have hn' : f ∉ E (n+1) := fun h => hn (sub n h)
        simp [V,hn,hn']
  have event : {f : BrownianTrajectory d | ∃ j ≤ H, ‖z+f (j*δ)‖ ≤ r} = (E H)ᶜ := by ext f; simp [E]
  have nonzero : radialGreen d r ≠ 0 := by
    rw [radialGreen_eq hd hr,ne_eq,ENNReal.ofReal_eq_zero,not_le]
    have dr : (3:ℝ) ≤ d := by exact_mod_cast hd
    exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.Gamma_pos_of_pos (by linarith))
  have finite : radialGreen d r ≠ ∞ := by rw [radialGreen_eq hd hr]; exact ENNReal.ofReal_ne_top
  rw [event,← ENNReal.mul_le_mul_iff_left nonzero finite,← radialGreen_ratio hd hr hz,mul_comm]
  calc
    _ = ∫⁻ _ in (E H)ᶜ, radialGreen d r ∂Q := by simp
    _ = ∫⁻ f in (E H)ᶜ, V H f ∂Q := setLIntegral_congr_fun (mE H).compl fun f hf => by
      simp [V,show f ∉ E H from hf]
    _ ≤ ∫⁻ f, V H f ∂Q := lintegral_mono' Measure.restrict_le_self le_rfl
    _ ≤ _ := low H

end Capacity.Paper62
