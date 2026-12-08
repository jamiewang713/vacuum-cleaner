import Capacity.H2DensityError
import Capacity.DemonDensityRetryRate
import Capacity.InductionHypotheses

/-! Prefix-preserving concatenation from the proposed H2 and radial H1.
The only fixed-parameter assumption beyond positivity, normalization, and
scale separation is an explicit numerical restart budget. All geometric
density probabilities are derived from H2 at the strict smaller scale m/16. -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Classical ENNReal Topology

namespace Capacity

/-- Fixed numerical conditions for the implication, not additional
probabilistic hypotheses. Their feasibility is a separate parameter problem. -/
structure H2ConcatenationConditions (d : ℕ) (p : H2DensityParameters) (η : ℝ) : Prop where
  dimension : 12 ≤ d
  cutoff_pos : 0 < p.cutoff
  radius_pos : 0 < p.radius
  growth_pos : 0 < p.growth
  radius_volume : volume (ball (0 : Space d) p.radius) = d
  separation : 4 * Real.sqrt d ≤ (p.cutoff : ℝ) ^ (1 / 4 : ℝ)
  exponent_pos : 0 < p.exponent
  exponent_le_one : p.exponent ≤ 1
  tail_pos : 0 < p.tailConstant
  eta_pos : 0 < η
  restart_budget : Demon.radialConcentrationError d p.cutoff p.radius η p.growth
    H2DensityParameters.firstVolume p.largerVolume ≤ 1 / 4

namespace H2DensityParameters

def concatenationRate (p : H2DensityParameters) : ℝ := min (p.tailConstant / 16) (Real.log 2)

theorem concatenationRate_pos (p : H2DensityParameters) (hc : 0 < p.tailConstant) :
    0 < p.concatenationRate := lt_min (by positivity) (Real.log_pos (by norm_num))

theorem restart_budget_le_rate {d : ℕ} {p : H2DensityParameters} {η : ℝ}
    (hp : H2ConcatenationConditions d p η) :
    2 * Demon.radialConcentrationError d p.cutoff p.radius η p.growth
        firstVolume p.largerVolume ≤ ENNReal.ofReal (Real.exp (-p.concatenationRate)) := by
  calc
    _ ≤ 2 * (1 / 4 : ℝ≥0∞) := mul_le_mul' le_rfl hp.restart_budget
    _ = ENNReal.ofReal (Real.exp (-Real.log 2)) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      rw [ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
      rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv, ← mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul] <;> norm_num
    _ ≤ _ := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (neg_le_neg (min_le_right _ _)))

theorem local_window_displacement_eventually (p : H2DensityParameters)
    (hε : 0 < p.exponent) {B : ℝ} (hB : 0 < B) :
    ∀ᶠ m : ℕ in atTop,
      2 * (B * ((p.window (h2LocalScale m) : ℝ) + 2)) *
        ((radialRetryAttempts m : ℝ) + 1) * ((p.window (h2LocalScale m) : ℝ) + 1) ≤
      (m : ℝ) ^ (2 * p.exponent) := by
  filter_upwards [radialRetry_displacement_eventually hε hB] with m hm
  apply le_trans ?_ hm
  have hL : (p.window (h2LocalScale m) : ℝ) ≤ radialRetryWindow p.exponent m :=
    by exact_mod_cast p.window_local_le_retry hε.le m
  gcongr

theorem local_window_jump_error_eventually (p : H2DensityParameters)
    (hε : 0 < p.exponent) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop,
      ((m : ℝ) + 1) * Real.exp (-(p.window (h2LocalScale m) : ℝ) / 2) ≤
        Real.exp (-c * Real.log (m : ℝ) ^ 2) := by
  filter_upwards [p.retry_le_window_local_eventually hε,
    radialRetry_jump_error_eventually (by linarith : 0 < p.exponent / 2) hc] with m hL hm
  apply le_trans ?_ hm
  have hLR : (radialRetryWindow (p.exponent / 2) m : ℝ) ≤ p.window (h2LocalScale m) :=
    by exact_mod_cast hL
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr (by linarith)

end H2DensityParameters

/-- A quantitative single-horizon conclusion on the actual fixed prefix
coupling. Only H2 at m/16 and H1 through the comparison length are used. -/
theorem UnitPoissonCountLaw.h2_prefix_fine_rate_eventually
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config)
    {p : H2DensityParameters} {η : ℝ} (hp : H2ConcatenationConditions d p η) :
    ∀ᶠ m : ℕ in atTop, ∀ (start : Space d) (n T : ℕ) (T₀ : ℝ),
      n + T = m → RadialH1 (poissonGreedyLaw μ config) T₀ → p.cutoff ≤ T →
      (T : ℝ) ≤ T₀ → H2DensityAtScale μ config p (h2LocalScale m) →
      Demon.cleanerPrefixCoupling μ config univ start n
        (prefixDiscrepancy n m (fun _ => (m : ℝ) ^ (2 * p.exponent))) ≤
      ENNReal.ofReal (7 * Real.exp (-p.concatenationRate * Real.log (m : ℝ) ^ 2)) := by
  obtain ⟨B, hB, hevent⟩ := hProcess.demon_prefix_error_eventually_linear_gap
    hc hp.dimension hp.cutoff_pos hp.radius_pos hp.growth_pos.le hp.radius_volume hp.separation
  have hcpos := p.concatenationRate_pos hp.tail_pos
  filter_upwards [(p.window_local_tendsto hp.exponent_pos).eventually hevent,
    p.local_window_displacement_eventually hp.exponent_pos hB,
    p.local_window_jump_error_eventually hp.exponent_pos hcpos,
    hProcess.radial_density_eventually_of_h2 hc (by have := hp.dimension; omega) p
      hp.radius_pos hp.growth_pos hp.radius_volume hp.exponent_pos hp.exponent_le_one hp.tail_pos]
    with m hcouple hdisp hvoid hden start n T T₀ hm hH1 hNT hT hH2
  have h := hcouple start n T (radialRetryAttempts m) η
    H2DensityParameters.firstVolume p.largerVolume T₀ hH1 hNT hT hp.eta_pos
  rw [hm] at h
  have hdensity : ∀ z, Demon.radialDensityProbability μ config z p.cutoff
      (p.window (h2LocalScale m)) m p.radius p.growth
      H2DensityParameters.firstVolume p.largerVolume ≤
      ENNReal.ofReal (Real.exp (-p.concatenationRate * Real.log (m : ℝ) ^ 2)) := by
    intro z
    apply (hden z hH2).trans
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hmin : p.concatenationRate ≤ p.tailConstant / 16 := min_le_left _ _
    nlinarith [mul_le_mul_of_nonneg_right hmin (sq_nonneg (Real.log (m : ℝ)))]
  have hv : ((m + 1 : ℕ) : ℝ≥0∞) *
      ENNReal.ofReal (Real.exp (-(p.window (h2LocalScale m) : ℝ) / 2)) ≤
      ENNReal.ofReal (Real.exp (-p.concatenationRate * Real.log (m : ℝ) ^ 2)) := by
    rw [← ENNReal.ofReal_natCast (m + 1), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by simpa only [Nat.cast_add, Nat.cast_one] using hvoid)
  apply (measure_mono (prefixDiscrepancy_mono_error (fun _ _ => hdisp))).trans h |>.trans
  calc
    _ ≤ ENNReal.ofReal (Real.exp (-p.concatenationRate * Real.log (m : ℝ) ^ 2)) +
        2 * (ENNReal.ofReal (Real.exp (-p.concatenationRate * Real.log (m : ℝ) ^ 2)) +
          ENNReal.ofReal (Real.exp (-p.concatenationRate * Real.log (m : ℝ) ^ 2))) +
        2 * ENNReal.ofReal (Real.exp (-p.concatenationRate * Real.log (m : ℝ) ^ 2)) := by
      rw [mul_assoc (2 : ℝ≥0∞) _ _]
      exact add_le_add (add_le_add
        (radialRetry_failure_pow_le hcpos.le (p.restart_budget_le_rate hp) m)
        (mul_le_mul' le_rfl (add_le_add (hdensity start) (hdensity 0))))
        (mul_le_mul' le_rfl hv)
    _ = _ := by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]; ring

/-- The revised induction input: radial and spatial H1 through H, with the
spatial constant fixed across horizons, and nine-tenths demon H2 below H.
Concatenation itself only needs the radial component of H1. -/
structure CleanerInductionHypotheses {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (config : Ω → Configuration d) (p : H2DensityParameters)
    (H C_H : ℝ) : Prop where
  h1 : CleanerH1 (poissonGreedyLaw μ config) H C_H
  demon_density : H2DensityBelow μ config p H

/-- Full concatenation, uniform in the induction horizon. The fresh suffix
is independent of the exact retained prefix. Every call to H2 is at m/16,
where m ≤ H + cutoff ≤ 2H. Small scales are absorbed into the constant. -/
theorem UnitPoissonCountLaw.prefixConcatenation_of_h1_h2
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config)
    {p : H2DensityParameters} {η : ℝ} (hp : H2ConcatenationConditions d p η) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℕ, p.cutoff ≤ H →
      RadialH1 (poissonGreedyLaw μ config) H → H2DensityBelow μ config p H →
      PrefixConcatenationEstimate (poissonGreedyLaw μ config) H (2 * p.exponent)
        C p.concatenationRate := by
  have hevent := hProcess.h2_prefix_fine_rate_eventually hc hp
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp
    (hevent.and ((eventually_ge_atTop (max p.cutoff 2)).and
      (h2LocalScale_tendsto.eventually (eventually_ge_atTop p.minScale))))
  let c := p.concatenationRate
  let ξ := 2 * p.exponent
  have hξ : 0 < ξ := by dsimp [ξ]; have := hp.exponent_pos; positivity
  have hcpos : 0 < c := p.concatenationRate_pos hp.tail_pos
  let C := 7 + Real.exp (c * Real.log (m₀ : ℝ) ^ 2)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨prefixTimeProfileConstant C c, ?_, ?_⟩
  · have hden : 0 < 1 - Real.exp (-c * Real.log 2 ^ 2) := by
      apply sub_pos.mpr
      apply Real.exp_lt_one_iff.mpr
      have hl : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
      nlinarith [mul_pos hcpos (sq_pos_of_pos hl)]
    unfold prefixTimeProfileConstant
    positivity
  intro H hNH hH1 hH2
  apply prefixConcatenationEstimate_of_fixed_couplings hξ.le hC.le hcpos
    (Demon.cleanerPrefixCoupling μ config univ)
    (fun start n => hProcess.demon_cleanerPrefixCoupling_law hc
      (by have := hp.dimension; omega) MeasurableSet.univ start n)
  intro start n u hn hnu hu
  let γ := Demon.cleanerPrefixCoupling μ config univ start n
  let := (hProcess.demon_cleanerPrefixCoupling_law hc
    (by have := hp.dimension; omega) MeasurableSet.univ start n).probability
  have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast (show 1 ≤ u by omega)
  have hu0 : (0 : ℝ) < u := by linarith
  by_cases hum : m₀ ≤ u
  · let T := max p.cutoff (u - n)
    let m := n + T
    have hNT : p.cutoff ≤ T := le_max_left _ _
    have hum' : u ≤ m := by dsimp [m, T]; omega
    have hmlo : m₀ ≤ m := hum.trans hum'
    have hmhi : m ≤ H + p.cutoff := by dsimp [m, T]; omega
    have huN : p.cutoff ≤ u := (le_max_left p.cutoff 2).trans (hm₀ u hum).2.1
    have hu2 : 2 ≤ u := (le_max_right p.cutoff 2).trans (hm₀ u hum).2.1
    have hm2 : m ≤ 2 * u := by dsimp [m, T]; omega
    have hlocal : H2DensityAtScale μ config p (h2LocalScale m) := by
      apply hH2 _ (hm₀ m hmlo).2.2
      have hmH : (m : ℝ) ≤ H + p.cutoff := by exact_mod_cast hmhi
      have hNH' : (p.cutoff : ℝ) ≤ H := by exact_mod_cast hNH
      have hH0 : (0 : ℝ) < H := by
        exact_mod_cast (show 0 < H by have := hp.cutoff_pos; omega)
      unfold h2LocalScale
      nlinarith
    have hb := (hm₀ m hmlo).1 start n T H rfl hH1 hNT
      (by exact_mod_cast (show T ≤ H by dsimp [T]; omega)) hlocal
    have hthreshold : (m : ℝ) ^ ξ ≤ (u : ℝ) ^ (2 * ξ) := by
      have hm2R : (m : ℝ) ≤ 2 * (u : ℝ) := by exact_mod_cast hm2
      have hu2R : (2 : ℝ) ≤ u := by exact_mod_cast hu2
      calc
        _ ≤ ((u : ℝ) ^ 2) ^ ξ := Real.rpow_le_rpow (Nat.cast_nonneg _) (by nlinarith) hξ.le
        _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; norm_num
    have hsub : prefixDiscrepancy (d := d) n u (fun _ => (u : ℝ) ^ (2 * ξ)) ⊆
        prefixDiscrepancy n m (fun _ => (m : ℝ) ^ ξ) := by
      rintro q ⟨k, hk, he⟩
      exact ⟨k, hk.trans hum', hthreshold.trans_lt he⟩
    apply (measure_mono hsub).trans hb |>.trans
    apply ENNReal.ofReal_le_ofReal
    have hlog : Real.log (u : ℝ) ≤ Real.log (m : ℝ) :=
      Real.log_le_log hu0 (by exact_mod_cast hum')
    have hsq := pow_le_pow_left₀ (Real.log_nonneg hu1) hlog 2
    have hex : Real.exp (-c * Real.log (m : ℝ) ^ 2) ≤ Real.exp (-c * Real.log (u : ℝ) ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hsq hcpos.le])
    exact mul_le_mul (by dsimp [C]; exact le_add_of_nonneg_right (Real.exp_pos _).le)
      hex (Real.exp_pos _).le hC.le
  · have humR : (u : ℝ) ≤ m₀ := by exact_mod_cast (show u ≤ m₀ by omega)
    have hlog := Real.log_le_log hu0 humR
    have hsq := pow_le_pow_left₀ (Real.log_nonneg hu1) hlog 2
    have hex : 1 ≤ Real.exp (c * Real.log (m₀ : ℝ) ^ 2) * Real.exp (-c * Real.log (u : ℝ) ^ 2) := by
      rw [← Real.exp_add]
      apply Real.one_le_exp_iff.mpr
      nlinarith [mul_le_mul_of_nonneg_left hsq hcpos.le]
    apply (prob_le_one : γ _ ≤ 1).trans
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    exact hex.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (Real.exp_pos _).le)

/-- The packaged induction-hypothesis interface. -/
theorem UnitPoissonCountLaw.prefixConcatenation_of_inductionHypotheses
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config)
    {p : H2DensityParameters} {η : ℝ} (hp : H2ConcatenationConditions d p η) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℕ, p.cutoff ≤ H →
      ∀ C_H : ℝ, CleanerInductionHypotheses μ config p H C_H →
      PrefixConcatenationEstimate (poissonGreedyLaw μ config) H (2 * p.exponent)
        C p.concatenationRate := by
  obtain ⟨C, hC, h⟩ := hProcess.prefixConcatenation_of_h1_h2 hc hp
  exact ⟨C, hC, fun H hNH _ hIH => h H hNH hIH.h1.radial hIH.demon_density⟩

end Capacity
