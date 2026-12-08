import Capacity.DemonRetryScale
import Capacity.PrefixDyadic

/-! The fine once-style prefix rate from actual radial density probabilities.
The density hypothesis is still a geometric theorem to be proved; jump tails
and numerical retry parameters are derived here, not additional premises. -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Classical ENNReal Topology

namespace Capacity

theorem UnitPoissonCountLaw.demon_prefix_fine_rate_eventually
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 12 ≤ d)
    {N : ℕ} {ρ M ξ c : ℝ} (hN : 0 < N) (hρ : 0 < ρ) (hM : 0 ≤ M)
    (hvol : volume (ball (0 : Space d) ρ) = d)
    (hscale : 4 * Real.sqrt d ≤ (N : ℝ) ^ (1 / 4 : ℝ)) (hξ : 0 < ξ) (hcpos : 0 < c) :
    ∀ᶠ m : ℕ in atTop,
      ∀ (start : Space d) (n T : ℕ) (η : ℝ) (v V : ℝ≥0∞) (T₀ : ℝ),
      n + T = m → RadialH1 (poissonGreedyLaw μ config) T₀ → N ≤ T →
      (T : ℝ) ≤ T₀ → 0 < η →
      2 * Demon.radialConcentrationError d N ρ η M v V ≤ ENNReal.ofReal (Real.exp (-c)) →
      Demon.radialDensityProbability μ config start N (radialRetryWindow ξ m) m ρ M v V ≤
        ENNReal.ofReal (Real.exp (-c * Real.log (m : ℝ) ^ 2)) →
      Demon.radialDensityProbability μ config 0 N (radialRetryWindow ξ m) m ρ M v V ≤
        ENNReal.ofReal (Real.exp (-c * Real.log (m : ℝ) ^ 2)) →
      Demon.cleanerPrefixCoupling μ config univ start n
        (prefixDiscrepancy n m (fun _ => (m : ℝ) ^ (2 * ξ))) ≤
          ENNReal.ofReal (7 * Real.exp (-c * Real.log (m : ℝ) ^ 2)) := by
  obtain ⟨B, hB, hevent⟩ := hProcess.demon_prefix_error_eventually_linear_gap hc hd hN hρ hM hvol hscale
  filter_upwards [(radialRetryWindow_tendsto hξ).eventually hevent,
    radialRetry_displacement_eventually hξ hB, radialRetry_jump_error_eventually hξ hcpos]
    with m hcouple hdisp hvoid start n T η v V T₀ hm hH1 hNT hT hη hq hden₁ hden₂
  have h := hcouple start n T (radialRetryAttempts m) η v V T₀ hH1 hNT hT hη
  rw [hm] at h
  have hv : ((m + 1 : ℕ) : ℝ≥0∞) *
      ENNReal.ofReal (Real.exp (-(radialRetryWindow ξ m : ℝ) / 2)) ≤
        ENNReal.ofReal (Real.exp (-c * Real.log (m : ℝ) ^ 2)) := by
    rw [← ENNReal.ofReal_natCast (m + 1), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by simpa only [Nat.cast_add, Nat.cast_one] using hvoid)
  apply (measure_mono (prefixDiscrepancy_mono_error (fun _ _ => hdisp))).trans h |>.trans
  calc
    _ ≤ ENNReal.ofReal (Real.exp (-c * Real.log (m : ℝ) ^ 2)) +
        2 * (ENNReal.ofReal (Real.exp (-c * Real.log (m : ℝ) ^ 2)) +
          ENNReal.ofReal (Real.exp (-c * Real.log (m : ℝ) ^ 2))) +
        2 * ENNReal.ofReal (Real.exp (-c * Real.log (m : ℝ) ^ 2)) := by
      rw [mul_assoc (2 : ℝ≥0∞) _ _]
      exact add_le_add (add_le_add (radialRetry_failure_pow_le hcpos.le hq m)
        (mul_le_mul' le_rfl (add_le_add hden₁ hden₂))) (mul_le_mul' le_rfl hv)
    _ = _ := by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]; ring

/-- The full quantitative prefix interface, including all short comparison
intervals and positive split times. The fixed extra N in the input horizon
lets a short comparison use a coupling attempt of length at least N. -/
theorem UnitPoissonCountLaw.demon_prefixConcatenationEstimate_of_radial_density
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 12 ≤ d)
    {N : ℕ} {ρ M ξ c η : ℝ} {v V : ℝ≥0∞}
    (hN : 0 < N) (hρ : 0 < ρ) (hM : 0 ≤ M)
    (hvol : volume (ball (0 : Space d) ρ) = d)
    (hscale : 4 * Real.sqrt d ≤ (N : ℝ) ^ (1 / 4 : ℝ))
    (hξ : 0 < ξ) (hcpos : 0 < c) (hη : 0 < η)
    (hq : 2 * Demon.radialConcentrationError d N ρ η M v V ≤ ENNReal.ofReal (Real.exp (-c))) :
    ∃ m₀ : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (H : ℕ) (T₀ : ℝ),
      RadialH1 (poissonGreedyLaw μ config) T₀ → ((max H N : ℕ) : ℝ) ≤ T₀ →
      (∀ (start : Space d) (m : ℕ), m₀ ≤ m → m ≤ H + N →
        Demon.radialDensityProbability μ config start N (radialRetryWindow (ξ / 2) m) m ρ M v V ≤
          ENNReal.ofReal (Real.exp (-c * Real.log (m : ℝ) ^ 2))) →
      PrefixConcatenationEstimate (poissonGreedyLaw μ config) H ξ (prefixTimeProfileConstant C c) c := by
  have hevent := hProcess.demon_prefix_fine_rate_eventually hc hd hN hρ hM hvol hscale
    (by linarith : 0 < ξ / 2) hcpos
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (hevent.and (eventually_ge_atTop (max N 2)))
  let C := 7 + Real.exp (c * Real.log (m₀ : ℝ) ^ 2)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨m₀, C, hC, ?_⟩
  intro H T₀ hH1 hHT hden
  apply prefixConcatenationEstimate_of_fixed_couplings hξ.le hC.le hcpos
    (Demon.cleanerPrefixCoupling μ config univ)
    (fun start n => hProcess.demon_cleanerPrefixCoupling_law hc (by omega) MeasurableSet.univ start n)
  intro start n u hn hnu hu
  let γ := Demon.cleanerPrefixCoupling μ config univ start n
  let := (hProcess.demon_cleanerPrefixCoupling_law hc (by omega) MeasurableSet.univ start n).probability
  have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast (show 1 ≤ u by omega)
  have hu0 : (0 : ℝ) < u := by linarith
  by_cases hum : m₀ ≤ u
  · let T := max N (u - n)
    let m := n + T
    have hNT : N ≤ T := le_max_left _ _
    have hum' : u ≤ m := by dsimp [m, T]; omega
    have hmlo : m₀ ≤ m := hum.trans hum'
    have hmhi : m ≤ H + N := by dsimp [m, T]; omega
    have huN : N ≤ u := (le_max_left N 2).trans (hm₀ u hum).2
    have hu2 : 2 ≤ u := (le_max_right N 2).trans (hm₀ u hum).2
    have hm2 : m ≤ 2 * u := by dsimp [m, T]; omega
    have hb := (hm₀ m hmlo).1 start n T η v V T₀ rfl hH1 hNT
      ((by exact_mod_cast (show T ≤ max H N by dsimp [T]; omega) :
        (T : ℝ) ≤ (max H N : ℕ)).trans hHT)
      hη hq (hden start m hmlo hmhi) (hden 0 m hmlo hmhi)
    rw [show 2 * (ξ / 2) = ξ by ring] at hb
    have hthreshold : (m : ℝ) ^ ξ ≤ (u : ℝ) ^ (2 * ξ) := by
      have hm2R : (m : ℝ) ≤ 2 * (u : ℝ) := by exact_mod_cast hm2
      have hu2R : (2 : ℝ) ≤ u := by exact_mod_cast hu2
      calc
        _ ≤ ((u : ℝ) ^ 2) ^ ξ := Real.rpow_le_rpow (Nat.cast_nonneg _) (by nlinarith) hξ.le
        _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; norm_num
    have hsub : prefixDiscrepancy (d := d) n u (fun _ => (u : ℝ) ^ (2 * ξ)) ⊆
        prefixDiscrepancy n m (fun _ => (m : ℝ) ^ ξ) := by
      rintro p ⟨k, hk, he⟩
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

end Capacity
