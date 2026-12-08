import Capacity.H2DensityStatement
import Capacity.DemonRadialCovering

/-! From the proposed demon H2 to actual ordinary-walk radial density.
All local probabilities are discharged by H2; the remaining premises in the
finite-scale theorem are deterministic covering, clock, and volume inequalities. -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Classical ENNReal Topology

namespace Capacity

theorem H2DensityAtScale.local_radial_density_le
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (hc : Measurable config) (hd : 0 < d)
    {p : H2DensityParameters} {T : ℝ} (hH2 : H2DensityAtScale μ config p T)
    (start x : Space d) (L H : ℕ)
    (hwindow : p.window T ≤ L) (hmajority : 2 * L < 3 * p.window T)
    (hspend : ((H + L : ℕ) : ℝ) < (Real.sqrt T) ^ 2 * Real.log (Real.sqrt T) ^ 3)
    (hinner : Real.sqrt T / d ≤ H2DensityParameters.innerRadius d T) :
    poissonGreedyLaw μ config start
      {w | (w, w) ∈ Demon.localRadialDensityFailure (ball x (Real.sqrt T / d))
        0 p.cutoff L H (Real.sqrt T / d) p.radius p.growth
        H2DensityParameters.firstVolume p.largerVolume} ≤
      ENNReal.ofReal (Real.exp (-p.tailConstant * Real.log T ^ 2)) := by
  let : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  let π := Demon.stay (ball x (Real.sqrt T)) Unit
  have hh := hH2 Unit (Measure.dirac ()) x start π
  rw [Measure.dirac_prod, Measure.map_apply measurable_prodMk_left
    (Demon.measurableSet_h2DensityFailure p T x hc π start)] at hh
  have hevent : MeasurableSet
      {w : Path d | (w, w) ∈ Demon.localRadialDensityFailure
        (ball x (Real.sqrt T / d)) 0 p.cutoff L H (Real.sqrt T / d)
        p.radius p.growth H2DensityParameters.firstVolume p.largerVolume} :=
    (Demon.measurableSet_localRadialDensityFailure isOpen_ball.measurableSet
      0 p.cutoff L H (Real.sqrt T / d) p.radius p.growth
      H2DensityParameters.firstVolume p.largerVolume).preimage
        (measurable_id.prodMk measurable_id)
  rw [poissonGreedyLaw, Measure.map_apply_of_aemeasurable
    (hProcess.greedyPath_aemeasurable start) hevent]
  apply le_trans (measure_mono_ae ?_) hh
  filter_upwards [hProcess.ae_infinite hd] with ω hi
  rintro ⟨s, hs, hx, hbad⟩
  have hp : Demon.path (config ω).1 π () start = greedyPath (config ω).1 start :=
    funext (fun k => (Demon.stay_eq_greedy (config ω).2 hi () start k).1)
  refine ⟨s, ?_, ?_, ?_⟩
  · apply le_regionSpendingTime_of_level
    exact (show ((s + p.window T : ℕ) : ℝ) ≤ H + L by exact_mod_cast
      (show s + p.window T ≤ H + L by omega)).trans_lt (by exact_mod_cast hspend)
  · change Demon.path (config ω).1 π () start s ∈ _
    rw [hp]
    exact ball_subset_ball hinner (by simpa only [Nat.zero_add] using hx)
  · have hcount : p.count T
        (Demon.observation config π start (s + p.window T) ((), ω)).2 s (p.window T) =
        p.count T (greedyPath (config ω).1 start, greedyPath (config ω).1 start)
          s (p.window T) := by
      change p.count T (Demon.observed (s + p.window T)
        (Demon.record (config ω).1 π () start (s + p.window T))) s (p.window T) = _
      rw [Demon.observed_stay_eq_diagonal (config ω).2 hi () start,
        p.count_observed T _ s (p.window T) (s + p.window T) le_rfl]
    rw [hcount]
    have hmono := p.count_mono_window T
      (greedyPath (config ω).1 start, greedyPath (config ω).1 start) s hwindow
    change 2 * p.count T
      (greedyPath (config ω).1 start, greedyPath (config ω).1 start) s L ≤ L at hbad
    omega

/-- A finite-scale implication with no unproved local-density probability premise.
The radius tested in H2, sqrt(T)/d, is also the covering mesh radius. -/
theorem UnitPoissonCountLaw.radial_density_le_of_h2
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (hc : Measurable config) (hd : 0 < d)
    {p : H2DensityParameters} {T : ℝ} (hH2 : H2DensityAtScale μ config p T)
    (start : Space d) (L H m Q : ℕ) (J : ℝ)
    (hm : H + L ≤ m) (hR : 0 < Real.sqrt T / d) (hM : 0 ≤ p.growth) (hJ : 0 < J)
    (hscale : (m : ℝ) * J ≤ (Q : ℝ) * (Real.sqrt T / d))
    (hvolume : (2 * (m : ℝ≥0∞) + 1) * volume (ball (0 : Space d) (Real.sqrt d + J)) ≤
      ENNReal.ofReal (p.growth * (Real.sqrt T / d) ^ ((d : ℝ) / 2)))
    (hwindow : p.window T ≤ L) (hmajority : 2 * L < 3 * p.window T)
    (hspend : ((H + L : ℕ) : ℝ) < (Real.sqrt T) ^ 2 * Real.log (Real.sqrt T) ^ 3)
    (hinner : Real.sqrt T / d ≤ H2DensityParameters.innerRadius d T) :
    poissonGreedyLaw μ config start
      {w | (w, w) ∈ Demon.radialGeometryDensityFailure 0 p.cutoff L H
        p.radius p.growth H2DensityParameters.firstVolume p.largerVolume} ≤
      occupancyJumpError d m J + ((4 * d * Q + 3 : ℕ) : ℝ≥0∞) ^ d *
        ENNReal.ofReal (Real.exp (-p.tailConstant * Real.log T ^ 2)) := by
  let R := Real.sqrt T / d
  let I := occupancyGridIndices d Q
  let A := fun k => ball (occupancyGridCenter start R k) R
  let D := fun k => ball (occupancyGridCenter start R k) (Real.sqrt T)
  have hcover : ∀ z ∈ closedBall start ((m : ℝ) * J), ∃ k ∈ I, z ∈ A k := by
    intro z hz
    obtain ⟨k, hk, hdist⟩ := occupancyGrid_center_covers hd start Q hR z
      ((closedBall_subset_closedBall hscale) hz)
    exact ⟨k, hk, show dist z (occupancyGridCenter start R k) < R by linarith⟩
  have h := hProcess.radial_density_le_local_demons
    (ρ := p.radius) (v := H2DensityParameters.firstVolume) (V := p.largerVolume)
    hc hd start 0 p.cutoff L H m
    (by simpa using hm) hR.le hM hJ hvolume I A D
    (fun _ _ => isOpen_ball.measurableSet) (fun _ _ => isOpen_ball.measurableSet) hcover
  apply h.trans
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ _k ∈ I, ENNReal.ofReal (Real.exp (-p.tailConstant * Real.log T ^ 2)) := by
      apply Finset.sum_le_sum
      intro k hk
      rw [hProcess.stay_observation_event_law hc hd isOpen_ball.measurableSet start m
        (Demon.measurableSet_localRadialDensityFailure isOpen_ball.measurableSet
          0 p.cutoff L H R p.radius p.growth H2DensityParameters.firstVolume p.largerVolume)
        (fun r => Demon.localRadialDensityFailure_observed_iff r (A k) 0 p.cutoff L H m
          (by simpa using hm) R p.radius p.growth H2DensityParameters.firstVolume p.largerVolume)]
      exact hH2.local_radial_density_le hProcess hc hd start (occupancyGridCenter start R k)
        L H hwindow hmajority hspend hinner
    _ = _ := by simp [I, occupancyGridIndices_card]

end Capacity
