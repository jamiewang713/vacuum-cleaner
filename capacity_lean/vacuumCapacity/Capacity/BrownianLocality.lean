import Capacity.BrownianEarlyLastExit
import Capacity.LocalExitScales

/-! Locality up to floor(r^(3/2)) from one stated Brownian coupling.
This avoids a dimension-uniform confinement claim through r^2. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Metric
open scoped NNReal ENNReal
namespace Capacity
universe u

theorem measurableSet_max_displacement {d : ℕ} (K : ℕ) (a : ℝ) (start : Space d) :
    MeasurableSet {v : Path d | ∃ k ≤ K, a ≤ dist (v k) start} := by
  simp only [Set.ofPred_exists, Set.ofPred_and]
  exact MeasurableSet.iUnion (fun k ↦ (MeasurableSet.const _).inter
    (measurableSet_le measurable_const ((measurable_pi_apply k).dist measurable_const)))

theorem brownian_cleaner_max_displacement_of_margin
    {d : ℕ} {law : Parameters.FreshLaw d} {H K : ℕ}
    {ξ Cb cb varianceLo varianceHi a b : ℝ}
    (hBrownian : BrownianCleanerEstimate.{u} law H ξ Cb cb varianceLo varianceHi)
    (hCb : 0 ≤ Cb) (hK : 1 ≤ K) (hKH : K ≤ H) (hb : 0 < b)
    (herror : ∀ k : ℕ, k ≤ K → ((K : ℝ) + k) ^ (1 / 3 + 5 * ξ) ≤ a - b)
    (start : Space d) :
    (law start).real {v | ∃ k ≤ K, a ≤ dist (v k) start} ≤
      varianceHi * d * K / b ^ 2 + Cb * Real.exp (-cb * Real.log (K : ℝ) ^ 2) := by
  obtain ⟨q, _, hvHi, hbad⟩ := hBrownian start K hK hKH
  have hσ := q.sigma_pos
  let := q.probability
  let E := q.bad H (fun s ↦ ((K : ℝ) + s) ^ (1 / 3 + 5 * ξ))
  let F := {ω | ∃ s ∈ Icc (0 : ℝ≥0) (K : ℝ≥0), b / q.σ ≤ ‖q.B s ω‖}
  let S : Set (Path d) := {v | ∃ k ≤ K, a ≤ dist (v k) start}
  have hsub : q.W ⁻¹' S ⊆ F ∪ E := by
    rintro ω ⟨k, hk, hdisp⟩
    by_cases hE : ω ∈ E
    · exact Or.inr hE
    have hclose : dist (q.W ω k) (start + q.σ • q.B k ω) ≤ a - b :=
      (le_of_not_gt (fun hh ↦ hE ⟨k, hk.trans hKH, hh⟩)).trans (herror k hk)
    have ht := dist_triangle (q.W ω k) (start + q.σ • q.B k ω) start
    have he : dist (start + q.σ • q.B k ω) start = q.σ * ‖q.B k ω‖ := by
      simp [dist_eq_norm, norm_smul, Real.norm_of_nonneg hσ.le]
    rw [he] at ht
    refine Or.inl ⟨k, ⟨zero_le, by exact_mod_cast hk⟩, ?_⟩
    apply (div_le_iff₀ hσ).mpr
    nlinarith
  have hF := euclidean_brownian_maximal_bound q.gaussian q.mean q.covariance
    q.continuous_paths q.brownian_measurable (K : ℝ≥0) (show 0 < b / q.σ by positivity)
  have hFbound : q.μ.real F ≤ varianceHi * d * K / b ^ 2 := by
    apply hF.trans
    simp only [Fintype.card_fin, NNReal.coe_natCast]
    calc
      _ = ((d : ℝ) * K / b ^ 2) * q.σ ^ 2 := by field_simp
      _ ≤ ((d : ℝ) * K / b ^ 2) * varianceHi :=
        mul_le_mul_of_nonneg_left hvHi (by positivity)
      _ = _ := by ring
  have hEbound : q.μ.real E ≤ Cb * Real.exp (-cb * Real.log (K : ℝ) ^ 2) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad
    simpa only [E, Measure.real, ENNReal.toReal_ofReal (mul_nonneg hCb (Real.exp_pos _).le)] using h
  calc
    _ = q.μ.real (q.W ⁻¹' S) := (q.actual_law.measureReal_eq (measurableSet_max_displacement _ _ _)).symm
    _ ≤ q.μ.real (F ∪ E) := measureReal_mono hsub
    _ ≤ q.μ.real F + q.μ.real E := measureReal_union_le _ _
    _ ≤ _ := add_le_add hFbound hEbound

theorem brownian_cleaner_max_displacement
    {d : ℕ} {law : Parameters.FreshLaw d} {H K : ℕ}
    {ξ Cb cb varianceLo varianceHi a : ℝ}
    (hBrownian : BrownianCleanerEstimate.{u} law H ξ Cb cb varianceLo varianceHi)
    (hCb : 0 ≤ Cb) (hK : 1 ≤ K) (hKH : K ≤ H) (ha : 0 < a)
    (herror : ∀ k : ℕ, k ≤ K → ((K : ℝ) + k) ^ (1 / 3 + 5 * ξ) ≤ a / 2)
    (start : Space d) :
    (law start).real {v | ∃ k ≤ K, a ≤ dist (v k) start} ≤
      4 * varianceHi * d * K / a ^ 2 + Cb * Real.exp (-cb * Real.log (K : ℝ) ^ 2) := by
  have h := brownian_cleaner_max_displacement_of_margin hBrownian hCb hK hKH
    (show 0 < a / 2 by positivity) (a := a)
    (fun k hk => by simpa only [show a - a / 2 = a / 2 by ring] using herror k hk) start
  convert h using 1
  ring

/-- The same locality error holds for every start in B(x,5r/4). The Brownian
part uses radius r/2 and the coupling discrepancy uses the proved r/4 margin. -/
theorem Parameters.poisson_locality_before_earlier_exit_enlarged_start
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (p : Parameters d) (hp : p.AdmissibleScales) {Cb cb varianceLo varianceHi : ℝ}
    (hCb : 0 ≤ Cb) (hcb : 0 ≤ cb) (hvHi : 0 ≤ varianceHi)
    (hBrownian : BrownianCleanerEstimate.{u} (poissonGreedyLaw μ config) ⌊2 * p.R ^ 2⌋₊
      p.xi Cb cb varianceLo varianceHi) (start : Space d)
    (hstart : start ∈ ball p.x (5 * p.r / 4)) :
    μ.real {ω | ∃ k ≤ p.localExitTime, greedyPath (config ω).1 start k ∉ ball p.x (2 * p.r)} ≤
      4 * varianceHi * d * p.r ^ (-1 / 2 : ℝ) + Cb * Real.exp (-cb * Real.log p.r ^ 2) := by
  let := hProcess.isProbabilityMeasure
  obtain ⟨hN4, hrN, _, _, _, hNH⟩ := p.localExitTime_bounds hp
  have hr1 := (p.admissible_scale_bounds hp).1
  have hr : 0 < p.r := zero_lt_one.trans_le hr1
  have hsub : {ω | ∃ k ≤ p.localExitTime, greedyPath (config ω).1 start k ∉ ball p.x (2 * p.r)} ⊆
      {ω | ∃ k ≤ p.localExitTime, 3 * p.r / 4 ≤ dist (greedyPath (config ω).1 start k) start} := by
    rintro ω ⟨k, hk, hout⟩
    have hdist : 2 * p.r ≤ dist (greedyPath (config ω).1 start k) p.x := le_of_not_gt hout
    have hs : dist start p.x < 5 * p.r / 4 := hstart
    have ht := dist_triangle (greedyPath (config ω).1 start k) start p.x
    exact ⟨k, hk, by linarith⟩
  apply (measureReal_mono hsub).trans
  rw [(hProcess.greedyPath_hasLaw start).measureReal_eq (measurableSet_max_displacement _ _ _)]
  have hbound := brownian_cleaner_max_displacement_of_margin hBrownian hCb
    (by omega : 1 ≤ p.localExitTime) hNH (show 0 < p.r / 2 by positivity)
    (a := 3 * p.r / 4)
    (fun k hk => by simpa only [show 3 * p.r / 4 - p.r / 2 = p.r / 4 by ring] using
      p.localExitTime_brownian_error_quarter hp hk) start
  apply hbound.trans
  apply add_le_add
  · calc
      _ = 4 * varianceHi * d * p.localExitTime / p.r ^ (2 : ℕ) := by ring
      _ ≤ 4 * varianceHi * d * p.r ^ (3 / 2 : ℝ) / p.r ^ (2 : ℕ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity))
          (by positivity)) (sq_nonneg _)
      _ = 4 * varianceHi * d * (p.r ^ (3 / 2 : ℝ) / p.r ^ (2 : ℕ)) := by ring
      _ = _ := by rw [← Real.rpow_natCast p.r 2, ← Real.rpow_sub hr]; norm_num
  · apply mul_le_mul_of_nonneg_left _ hCb
    apply Real.exp_le_exp.mpr
    have hl := Real.log_le_log hr hrN
    have hs := pow_le_pow_left₀ (Real.log_nonneg hr1) hl 2
    nlinarith [mul_le_mul_of_nonneg_left hs hcb]

theorem Parameters.poisson_locality_before_earlier_exit
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (p : Parameters d) (hp : p.AdmissibleScales) {Cb cb varianceLo varianceHi : ℝ}
    (hCb : 0 ≤ Cb) (hcb : 0 ≤ cb) (hvHi : 0 ≤ varianceHi)
    (hBrownian : BrownianCleanerEstimate.{u} (poissonGreedyLaw μ config) ⌊2 * p.R ^ 2⌋₊
      p.xi Cb cb varianceLo varianceHi) (start : Space d) (hstart : start ∈ p.localBall) :
    μ.real {ω | ∃ k ≤ p.localExitTime, greedyPath (config ω).1 start k ∉ ball p.x (2 * p.r)} ≤
      4 * varianceHi * d * p.r ^ (-1 / 2 : ℝ) + Cb * Real.exp (-cb * Real.log p.r ^ 2) := by
  apply p.poisson_locality_before_earlier_exit_enlarged_start hProcess hp hCb hcb hvHi hBrownian start
  have hr := (p.admissible_scale_bounds hp).1
  exact (ball_subset_ball (by linarith : p.r ≤ 5 * p.r / 4)) hstart

end Capacity
