import Capacity.CleanerRoute
import Capacity.PrefixConcatenation
import Capacity.PoissonTranslation
import Capacity.BrownianLocality

/-! A common macroscopic route for the actual cleaner after a deterministic
restart. Fresh section bounds follow from Brownian comparison and Poisson
translation. The concatenation failure is subtracted unconditionally. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Metric
open scoped NNReal ENNReal
namespace Capacity
universe u

def commonCleanerRoute {d : ℕ} (center : Space d) (r R : ℝ) (N H : ℕ) : Set (Path d) :=
  {v | (∀ n : ℕ, 30 * r ^ 2 ≤ (n : ℝ) → n ≤ H →
      7 * (if n ≤ ⌊r ^ (5 / 2 : ℝ)⌋₊ then r else (n : ℝ) ^ (2 / 5 : ℝ)) <
        dist (v (N + n)) center) ∧
    (∀ n : ℕ, R ^ 2 / 2 ≤ (n : ℝ) → n ≤ H → ‖v (N + n)‖ ≤ 5 * R / 8)}

theorem measurableSet_commonCleanerRoute {d : ℕ} (center : Space d)
    (r R : ℝ) (N H : ℕ) : MeasurableSet (commonCleanerRoute center r R N H) := by
  unfold commonCleanerRoute
  simp only [Set.ofPred_and, Set.ofPred_forall]
  apply MeasurableSet.inter
  · exact MeasurableSet.iInter fun n : ℕ ↦ MeasurableSet.iInter fun _ : 30 * r ^ 2 ≤ (n : ℝ) ↦
      MeasurableSet.iInter fun _ : n ≤ H ↦ measurableSet_lt measurable_const
        ((measurable_pi_apply (N + n)).dist measurable_const)
  · exact MeasurableSet.iInter fun n : ℕ ↦ MeasurableSet.iInter fun _ : R ^ 2 / 2 ≤ (n : ℝ) ↦
      MeasurableSet.iInter fun _ : n ≤ H ↦ measurableSet_le
        (measurable_pi_apply (N + n)).norm measurable_const

theorem commonCleanerRoute_of_fresh {d : ℕ} (p : Parameters d)
    (hd : 64 ≤ d) (hscale : Real.exp ((d : ℝ) ^ 5) ≤ p.r)
    (hrR : p.r * (d : ℝ) ≤ p.R) {N H : ℕ}
    (hN : (N : ℝ) ≤ p.r ^ 2 / 2) (hH : (H : ℝ) ≤ 2 * p.R ^ 2)
    (center : Space d) (uv : Path d × Path d)
    (hfresh : (fun n ↦ uv.1 N + uv.2 n) ∈ freshCleanerRoute center p.r p.R H)
    (hgood : uv ∉ prefixDiscrepancy N (N + H) (fun k ↦ ((N : ℝ) + k) ^ (3 * p.xi))) :
    uv.1 ∈ commonCleanerRoute center p.r p.R N H := by
  obtain ⟨hr, hrR', hR⟩ := route_strong_scale_outer_radius hd hscale hrR
  obtain ⟨_, _, hα0, hα⟩ := p.local_exclusion_error_exponents (by omega)
  have hNmax : 2 * (N : ℝ) ≤ 2 * p.r ^ 2 := by nlinarith [sq_nonneg p.r]
  have hclose (n : ℕ) (hn : 1 ≤ n) (hnH : n ≤ H) :
      dist (uv.1 (N + n)) (uv.1 N + uv.2 n) ≤ (2 * (N : ℝ) + n) ^ (3 * p.xi) := by
    have h := le_of_not_gt (fun hh ↦ hgood ⟨N + n, by omega, hh⟩)
    rw [prefixJoin_eq_suffix N uv hn] at h
    have heq : (N : ℝ) + ((N + n : ℕ) : ℝ) = 2 * (N : ℝ) + n := by push_cast; ring
    simpa only [heq] using h
  refine ⟨?_, ?_⟩
  · intro n hn hnH
    have hn1 : 1 ≤ n := by
      have : (1 : ℝ) ≤ n := by nlinarith [sq_nonneg (p.r - 1)]
      exact_mod_cast this
    have hfar := hfresh.1 n hn hnH
    have herr := p.route_concat_exclusion_margin (by omega) hr
      (show 0 ≤ 2 * (N : ℝ) by positivity) hNmax n
    have hc := hclose n hn1 hnH
    have ht := dist_triangle (uv.1 N + uv.2 n) (uv.1 (N + n)) center
    rw [dist_comm (uv.1 N + uv.2 n) (uv.1 (N + n))] at ht
    linarith
  · intro n hn hnH
    have hn1 : 1 ≤ n := by
      have hR2 : (2 : ℝ) ≤ p.R := by nlinarith [hR]
      have : (1 : ℝ) ≤ n := by nlinarith
      exact_mod_cast this
    have hnmax : (n : ℝ) ≤ 2 * p.R ^ 2 :=
      (by exact_mod_cast hnH : (n : ℝ) ≤ H).trans hH
    have herr := route_inner_discrepancy_bound hr hrR' hR
      (show 0 ≤ 2 * (N : ℝ) by positivity) hNmax
      (show (0 : ℝ) ≤ n by positivity) hnmax hα0 hα
    have hc := hclose n hn1 hnH
    have hin := hfresh.2 n hn hnH
    have ht := dist_triangle (uv.1 (N + n)) (uv.1 N + uv.2 n) 0
    simp only [dist_zero_right] at ht
    linarith

theorem poisson_common_cleaner_route_raw
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (p : Parameters d) (hp : p.AdmissibleScales)
    {Cb cb Cc cc varianceLo varianceHi : ℝ}
    (hCb : 0 < Cb) (hcb : 0 < cb) (hCc : 0 ≤ Cc) (hvLo : 0 < varianceLo)
    (hvHi : 0 ≤ varianceHi)
    (hd : cleanerRouteDimension Cb cb varianceLo varianceHi ≤ d)
    (hscale : Real.exp ((d : ℝ) ^ 5) ≤ p.r)
    (hBrownian : BrownianCleanerEstimate.{u} (poissonGreedyLaw μ config) ⌊2 * p.R ^ 2⌋₊
      p.xi Cb cb varianceLo varianceHi)
    (hConcat : PrefixConcatenationEstimate (poissonGreedyLaw μ config) ⌊3 * p.R ^ 2⌋₊
      p.xi Cc cc) (start : Space d) (hstart : start ∈ ball p.x (5 * p.r / 4))
    (hcenter : ‖p.x‖ ≤ p.R) :
    Real.exp (-brownianRouteCost (Real.sqrt varianceLo) (Real.sqrt varianceHi) * (d : ℝ) ^ 2) / 4 -
        (4 * varianceHi * d * p.r ^ (-1 / 2 : ℝ) + Cb * Real.exp (-cb * Real.log p.r ^ 2)) -
        Cc * Real.exp (-cc * Real.log (p.localExitTime : ℝ) ^ 2) ≤
      (poissonGreedyLaw μ config start).real
        (commonCleanerRoute p.x p.r p.R p.localExitTime ⌊2 * p.R ^ 2⌋₊) := by
  let law := poissonGreedyLaw μ config
  let := hProcess.isProbabilityMeasure
  let := hProcess.greedyLaw_isProbabilityMeasure start
  let := hProcess.greedyLaw_isProbabilityMeasure 0
  let N := p.localExitTime
  let H := ⌊2 * p.R ^ 2⌋₊
  let q := Real.exp (-brownianRouteCost (Real.sqrt varianceLo) (Real.sqrt varianceHi) * (d : ℝ) ^ 2) / 4
  let S : Set (Path d) := {v | v N ∈ ball p.x (2 * p.r)}
  let E : Set (Path d × Path d) := {uv | (fun n ↦ uv.1 N + uv.2 n) ∈ freshCleanerRoute p.x p.r p.R H}
  have hdroute : brownianRouteDimension (Real.sqrt varianceLo) (Real.sqrt varianceHi) ≤ d :=
    (le_max_left _ _).trans hd
  have hdlarge : 3000000 ≤ d := (le_max_left _ _).trans hdroute
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hrR : p.r * (d : ℝ) ≤ p.R := (le_div_iff₀ hd0).mp hp.2.2.2.1
  obtain ⟨hr, hrR', _⟩ := route_strong_scale_outer_radius (by omega : 64 ≤ d) hscale hrR
  obtain ⟨hN4, _, _, hNhalf, _, _⟩ := p.localExitTime_bounds hp
  have hN : (N : ℝ) ≤ p.r ^ 2 / 2 :=
    (by exact_mod_cast hNhalf : (N : ℝ) ≤ (⌊p.r ^ 2 / 2⌋₊ : ℝ)).trans
      (Nat.floor_le (by positivity))
  have hH : (H : ℝ) ≤ 2 * p.R ^ 2 := Nat.floor_le (by positivity)
  have hNH : N + H ≤ ⌊3 * p.R ^ 2⌋₊ := by
    apply Nat.le_floor
    push_cast
    nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ p.r) hrR' 2]
  have hHmin : ⌊p.r ^ 2⌋₊ ≤ H := Nat.floor_mono (by
    nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ p.r) hrR' 2])
  obtain ⟨γ, hγ, herror⟩ := hConcat start N H (by omega) hNH
  let := hγ.probability
  have hS : MeasurableSet S := measurableSet_ball.preimage (measurable_pi_apply N)
  have hEvent := measurableSet_freshCleanerRoute p.x p.r p.R H
  have hE : MeasurableSet E := hEvent.preimage (by fun_prop)
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q ≤ 1 := by
    have hC := brownianRouteCost_pos (Real.sqrt varianceLo) (Real.sqrt varianceHi)
    have he := Real.exp_le_one_iff.mpr (show -brownianRouteCost (Real.sqrt varianceLo)
      (Real.sqrt varianceHi) * (d : ℝ) ^ 2 ≤ 0 from
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hC.le) (sq_nonneg _))
    dsimp [q]
    linarith
  have hprod := hγ.fresh_step_lower hS hE
    (fun v ↦ by simp only [S, mem_ofPred_eq, freezePath, min_self])
    (fun v w ↦ by simp only [E, mem_ofPred_eq, freezePath, min_self]) (ENNReal.ofReal q) (by
      intro v hv
      let := hProcess.greedyLaw_isProbabilityMeasure (v N)
      have hstart' : ‖p.x - v N‖ ≤ 2 * p.r := by
        have h := (show dist (v N) p.x < 2 * p.r from hv).le
        simpa only [dist_eq_norm, norm_sub_rev] using h
      have hlower := brownian_cleaner_route_uniform p hBrownian hCb hcb hvLo hd hscale hrR
        hHmin (v N) p.x hcenter hstart' hH
      have hlaw : law (v N) = (law 0).map (fun w : Path d ↦ fun n ↦ v N + w n) :=
        congrFun hProcess.poissonGreedyLaw_eq_translatedFreshLaw (v N)
      have hmass : ENNReal.ofReal q ≤ law (v N) (freshCleanerRoute p.x p.r p.R H) := by
        exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr hlower
      rw [hlaw, Measure.map_apply (by fun_prop) hEvent] at hmass
      exact hmass)
  let A : Set (Path d × Path d) := {uv | uv.1 ∈ S ∧ uv ∈ E}
  let F : Set (Path d × Path d) := prefixDiscrepancy N (N + H) (fun k ↦ ((N : ℝ) + k) ^ (3 * p.xi))
  have hprodR : q * (law start).real S ≤ γ.real A := by
    have h := ENNReal.toReal_mono (measure_ne_top γ _) hprod
    simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal hq0] using h
  have hlocal : (law start).real Sᶜ ≤
      4 * varianceHi * d * p.r ^ (-1 / 2 : ℝ) + Cb * Real.exp (-cb * Real.log p.r ^ 2) := by
    calc
      _ = μ.real {ω | greedyPath (config ω).1 start ∉ S} :=
        (hProcess.greedyPath_hasLaw start).measureReal_eq hS.compl |>.symm
      _ ≤ _ := by
        apply (measureReal_mono ?_).trans
          (p.poisson_locality_before_earlier_exit_enlarged_start hProcess hp hCb.le hcb.le hvHi hBrownian start hstart)
        intro ω hω
        exact ⟨N, le_rfl, hω⟩
  have hF : γ.real F ≤ Cc * Real.exp (-cc * Real.log (N : ℝ) ^ 2) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top herror
    simpa only [Measure.real, ENNReal.toReal_ofReal (mul_nonneg hCc (Real.exp_pos _).le)] using h
  have hsub : A \ F ⊆ Prod.fst ⁻¹' commonCleanerRoute p.x p.r p.R N H := by
    rintro uv ⟨⟨_, hfresh⟩, hgood⟩
    exact commonCleanerRoute_of_fresh p (by omega) hscale hrR hN hH p.x uv hfresh hgood
  have htarget : γ.real (Prod.fst ⁻¹' commonCleanerRoute p.x p.r p.R N H) =
      (law start).real (commonCleanerRoute p.x p.r p.R N H) := by
    dsimp only [law]
    rw [← hγ.actual_law]
    simp only [Measure.real]
    rw [Measure.map_apply measurable_fst
      (measurableSet_commonCleanerRoute p.x p.r p.R N H)]
  have hmain : q - (4 * varianceHi * d * p.r ^ (-1 / 2 : ℝ) +
      Cb * Real.exp (-cb * Real.log p.r ^ 2)) ≤ q * (law start).real S := by
    have huniv : (law start).real univ = 1 := by simp [Measure.real]
    rw [measureReal_compl hS, huniv] at hlocal
    have hS1 : (law start).real S ≤ 1 := measureReal_le_one
    nlinarith [mul_nonneg (sub_nonneg.mpr hq1) (sub_nonneg.mpr hS1)]
  calc
    _ ≤ γ.real A - γ.real F := sub_le_sub (hmain.trans hprodR) hF
    _ ≤ γ.real (A \ F) := le_measureReal_sdiff
    _ ≤ γ.real (Prod.fst ⁻¹' commonCleanerRoute p.x p.r p.R N H) :=
      ENNReal.toReal_mono (measure_ne_top γ _) (measure_mono hsub)
    _ = _ := htarget

end Capacity
