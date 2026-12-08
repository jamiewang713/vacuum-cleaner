import Paper62.BrownianInwardStop

/-! Split the finite expected heat occupation at the first visit to a
remote ball and bound its post-hit contribution by the boundary potential. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace Capacity.Paper62

private theorem heat_radius_mono {d : ℕ} {e r R : ℝ} (ep : 0<e) (rp : 0≤r) (le : r≤R) :
    radialHeatKernel d e R≤radialHeatKernel d e r :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (neg_le_neg (pow_le_pow_left₀ rp le 2)) (by positivity))) (by positivity)

private theorem heatOccupation_split {d : ℕ} (z : Space d) (f : BrownianTrajectory d) {r e : ℝ}
    (rp : 0<r) (ep : 0<e) (H u : ℝ≥0) (before : ∀ s<u, r≤‖z+f s‖)
    (atCut : u<H → ‖z+f u‖=r) :
    heatOccupation z e (Ioo 0 (H:ℝ)) f ≤ ENNReal.ofReal (radialHeatKernel d e r)*ENNReal.ofReal H+
      if u<H then heatOccupation (z+f u) e (Ioi 0) (trajectoryAfter u f) else 0 := by
  let k (t : ℝ) := ENNReal.ofReal (radialHeatKernel d e ‖z+f t.toNNReal‖)
  let c := ENNReal.ofReal (radialHeatKernel d e r)
  let g (t : ℝ) := (Ioi (0:ℝ)).indicator (fun v : ℝ => ENNReal.ofReal (radialHeatKernel d e
    ‖(z+f u)+trajectoryAfter u f v.toNNReal‖)) t
  have pre (t : ℝ) (tp : 0<t) (lt : t<(u:ℝ)) : k t≤c := ENNReal.ofReal_le_ofReal (heat_radius_mono ep rp.le
    (before t.toNNReal ((Real.toNNReal_lt_iff_lt_coe tp.le).mpr lt)))
  have price : (∫⁻ _ in Ioo (0:ℝ) (H:ℝ), c)=c*ENNReal.ofReal H := by simp [Real.volume_Ioo]
  by_cases hit : u<H
  · rw [if_pos hit]
    have moved : (∫⁻ t : ℝ, g (t+(-(u:ℝ))))=heatOccupation (z+f u) e (Ioi 0) (trajectoryAfter u f) := by
      rw [lintegral_add_right_eq_self]; exact lintegral_indicator measurableSet_Ioi _
    change (∫⁻ t in Ioo (0:ℝ) (H:ℝ), k t)≤_
    calc
      _ ≤ ∫⁻ t in Ioo (0:ℝ) (H:ℝ), c+g (t+(-(u:ℝ))) := by
        apply setLIntegral_mono' measurableSet_Ioo
        intro t ht
        rcases lt_trichotomy t (u:ℝ) with less|eq|more
        · exact (pre t ht.1 less).trans (le_add_right le_rfl)
        · subst t
          simp only [k,Real.toNNReal_coe,atCut hit,c]; exact le_add_right le_rfl
        · have after : 0<t+(-(u:ℝ)) := by linarith only [more]
          have time : u+(t+(-(u:ℝ))).toNNReal=t.toNNReal := by
            apply NNReal.eq; push_cast [Real.coe_toNNReal _ after.le,Real.coe_toNNReal _ ht.1.le]; ring
          have eq : g (t+(-(u:ℝ)))=k t := by
            dsimp only [g]
            rw [indicator_of_mem (mem_Ioi.mpr after)]
            simp only [trajectoryAfter,ContinuousMap.coe_mk,time,k]
            rw [show z + f u + (f t.toNNReal - f u) = z + f t.toNNReal by abel]
          rw [eq]; exact le_add_left le_rfl
      _ ≤ _ := by
        rw [lintegral_add_left measurable_const,price]
        exact add_le_add le_rfl ((lintegral_mono' Measure.restrict_le_self le_rfl).trans_eq moved)
  · rw [if_neg hit,add_zero,← price]
    apply setLIntegral_mono' measurableSet_Ioo
    intro t ht
    exact pre t ht.1 (ht.2.trans_le (by exact_mod_cast le_of_not_gt hit))

set_option maxHeartbeats 450000 in
theorem finite_heat_before_ball_hit {d : ℕ} {Q : Measure (BrownianTrajectory d)}
    (br : StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q)
    (z : Space d) {r e : ℝ} (rp : 0<r) (outside : r<‖z‖) (ep : 0<e) (H : ℝ≥0) :
    (∫⁻ t in Ioo (0:ℝ) (H:ℝ), ENNReal.ofReal (radialHeatKernel d (e+t) ‖z‖)) ≤
      ENNReal.ofReal (radialHeatKernel d e r)*ENNReal.ofReal H+
      radialGreen d r*Q {f | ∃ s : ℝ≥0, ‖z+f s‖≤r} := by
  let := br.gaussian.isProbabilityMeasure
  obtain ⟨τ,mτ,_,bound,restart⟩ := brownian_inward_stop br z rp outside H
  let O := ℝ≥0 × BrownianTrajectory d
  let obs (f : BrownianTrajectory d) : O := (τ f,trajectoryBefore (τ f) f)
  let more (f : BrownianTrajectory d) := trajectoryAfter (τ f) f
  let pay (p : O × BrownianTrajectory d) := if p.1.1<H then heatOccupation (z+p.1.2 p.1.1) e (Ioi 0) p.2 else 0
  have mo : Measurable obs := mτ.prodMk (continuous_trajectoryBefore.measurable.comp (mτ.prodMk measurable_id))
  have mm : Measurable more := continuous_trajectoryAfter.measurable.comp (mτ.prodMk measurable_id)
  have mPay : Measurable pay := by
    have ev : Measurable (fun p : O × BrownianTrajectory d => p.1.2 p.1.1) :=
      (continuous_eval : Continuous (fun p : BrownianTrajectory d × ℝ≥0 => p.1 p.2)).measurable.comp
        ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst))
    have args : Measurable (fun p : O × BrownianTrajectory d => (z+p.1.2 p.1.1,p.2)) :=
      (measurable_const.add ev).prodMk measurable_snd
    have mF : Measurable (fun p : O × BrownianTrajectory d => heatOccupation (z+p.1.2 p.1.1) e (Ioi 0) p.2) :=
      (measurable_heatOccupation (d:=d) e (Ioi 0)).comp (f:=fun p : O × BrownianTrajectory d => (z+p.1.2 p.1.1,p.2)) args
    have mT : MeasurableSet {p : O × BrownianTrajectory d | p.1.1<H} :=
      measurableSet_lt (measurable_fst.comp measurable_fst) measurable_const
    exact Measurable.ite mT mF measurable_const
  let A := {f | τ f<H}
  have mA : MeasurableSet A := measurableSet_lt mτ measurable_const
  have fee : (∫⁻ f, pay (obs f,more f) ∂Q)≤radialGreen d r*Q A := by
    have eq := congrArg (fun ν => ∫⁻ p, pay p ∂ν) restart
    change (∫⁻ p, pay p ∂Q.map (fun f => (obs f,more f)))=∫⁻ p, pay p ∂(Q.map obs).prod Q at eq
    rw [lintegral_map mPay (mo.prodMk mm),lintegral_prod _ mPay.aemeasurable,
      lintegral_map mPay.lintegral_prod_right' mo] at eq
    rw [eq,← lintegral_indicator_const (μ:=Q) mA (radialGreen d r)]
    apply lintegral_mono_ae
    filter_upwards [bound] with f bf
    by_cases hit : τ f<H
    · rw [indicator_of_mem (show f∈A from hit)]
      change (∫⁻ y, (if τ f<H then heatOccupation (z+trajectoryBefore (τ f) f (τ f)) e (Ioi 0) y else 0) ∂Q)≤_
      simp only [if_pos hit,trajectoryBefore,ContinuousMap.coe_mk,min_self]
      simpa only [bf.2 hit] using heatOccupation_mean_le_green br (z+f (τ f)) ep
    · rw [indicator_of_notMem (show f∉A from hit)]
      simp [pay,obs,hit]
  have hitBound : Q A≤Q {f | ∃ s : ℝ≥0, ‖z+f s‖≤r} := by
    apply measure_mono_ae
    filter_upwards [bound] with f bf hit
    exact ⟨τ f,(bf.2 hit).le⟩
  rw [← heatOccupation_mean br z ep measurableSet_Ioo (fun _ ht => ht.1)]
  calc
    _ ≤ ∫⁻ f, ENNReal.ofReal (radialHeatKernel d e r)*ENNReal.ofReal H+pay (obs f,more f) ∂Q := by
      apply lintegral_mono_ae
      filter_upwards [bound] with f bf
      simpa only [pay,obs,more,trajectoryBefore,ContinuousMap.coe_mk,min_self] using
        heatOccupation_split z f rp ep H (τ f) bf.1 bf.2
    _ ≤ _ := by
      rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
      exact add_le_add le_rfl (fee.trans (by gcongr))

end Capacity.Paper62
