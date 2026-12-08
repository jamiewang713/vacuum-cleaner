import Capacity.DemonInitialDensity

/-! Instantiate the geometric window and fresh-volume terms in the canonical
prefix coupling on polynomial initial horizons. H1 remains an explicit
assumption, and its cutoff scale is verified. There are no unestimated geometric event
probabilities in the resulting bound. -/

noncomputable section
open MeasureTheory Set Metric
open scoped Classical ENNReal

namespace Capacity

theorem freshJumpVolume_half_of_local_volume {d : ℕ} (w : Path d) (n : ℕ) (ρ : ℝ)
    (hlocal : volume (ball (w n) ρ ∩ closure (pathHistory w n)) ≤
      volume (ball (0 : Space d) ρ) / 2) :
    (volume (ball (0 : Space d) ρ)).toReal / 2 ≤ freshJumpVolume n ρ w := by
  have hi : volume (ball (w n) ρ ∩ closure (pathHistory w n)) ≠ ∞ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_left)
  have hf : volume (ball (w n) ρ \ closure (pathHistory w n)) ≠ ∞ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono sdiff_subset)
  have hdiff : volume (ball (w n) ρ \ closure (pathHistory w n)) =
      volume (ball (w n) ρ) - volume (ball (w n) ρ ∩ closure (pathHistory w n)) :=
    ENNReal.eq_sub_of_add_eq hi (measure_sdiff_add_inter _ isClosed_closure.measurableSet)
  have hbound : volume (ball (0 : Space d) ρ) / 2 ≤
      volume (ball (w n) ρ \ closure (pathHistory w n)) := by
    rw [hdiff, Measure.addHaar_ball_center volume (w n) ρ]
    calc
      _ = volume (ball (0 : Space d) ρ) - volume (ball (0 : Space d) ρ) / 2 :=
        (ENNReal.sub_half measure_ball_lt_top.ne).symm
      _ ≤ _ := tsub_le_tsub_left hlocal _
  simpa only [freshJumpVolume, ENNReal.toReal_div, ENNReal.toReal_ofNat] using
    ENNReal.toReal_mono hf hbound

theorem freshVolumeDeficit_subset_initialGeometryFailure {d : ℕ}
    (n T m N : ℕ) (hm : n + T ≤ m) (ρ M : ℝ) (v V : ℝ≥0∞)
    (hv : v ≤ volume (ball (0 : Space d) ρ) / 2) :
    freshVolumeDeficit (d := d) n T ρ ((volume (ball (0 : Space d) ρ)).toReal / 2) ⊆
      initialGeometryFailure m N ρ M v V := by
  rintro w ⟨i, hi, hbad⟩
  refine ⟨n + i, by omega, ?_⟩
  intro hg
  have hlocal : volume (ball (w (n + i)) ρ ∩ closure (pathHistory w (n + i))) ≤
      volume (ball (0 : Space d) ρ) / 2 := by
    simpa only [Demon.history_diagonal] using hg.first_volume.trans hv
  exact (not_lt_of_ge (freshJumpVolume_half_of_local_volume w (n + i) ρ hlocal)) hbad

theorem UnitPoissonCountLaw.initial_fresh_volume_deficit_le
    {d p m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config)
    (hd : 384 ≤ d) (hp : p + 1 ≤ d) (hm : m ≤ d ^ p)
    (start : Space d) (n T : ℕ) (hwindow : n + T ≤ m)
    {ρ : ℝ} (hρ : 0 < ρ) (hv : volume (ball (0 : Space d) ρ) = d)
    {v V : ℝ≥0∞}
    (hfirst : (m : ℝ≥0∞) * (ENNReal.ofReal (Real.sqrt 3 / 2) ^ d *
      volume (ball (0 : Space d) ρ)) ≤ v)
    (hlarger : (m : ℝ≥0∞) * volume (ball (0 : Space d) ρ) ≤ V)
    (hhalf : v ≤ (d : ℝ≥0∞) / 2) :
    poissonGreedyLaw μ config start (freshVolumeDeficit n T ρ ((d : ℝ) / 2)) ≤
      finiteComparisonError d m ρ := by
  have hsub := freshVolumeDeficit_subset_initialGeometryFailure (d := d) n T m (d ^ 12) hwindow
    ρ 1 v V (by simpa only [hv] using hhalf)
  simp only [hv, ENNReal.toReal_natCast] at hsub
  exact (measure_mono hsub).trans
    (hProcess.initial_geometry_failure_le hd hp hm start hρ hv hfirst hlarger)

/-- A concrete initial-regime bound on the same prefix-preserving coupling.
The four geometry probabilities are replaced by four copies of one explicit
finite comparison error. No independence between those events is used. -/
theorem UnitPoissonCountLaw.demon_initial_prefix_error_le
    {d p m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config)
    (hd : 384 ≤ d) (hp : p + 1 ≤ d) (hm : m ≤ d ^ p)
    {T₀ C : ℝ} (hH1 : H1 (poissonGreedyLaw μ config) T₀ C)
    (start : Space d) (n T L K : ℕ) (hL : 0 < L) (hwindow : n + (T + L) ≤ m)
    (hNT : d ^ 12 ≤ T) (hT : (T : ℝ) < T₀)
    {ρ : ℝ} (hρ : 0 < ρ) (hv : volume (ball (0 : Space d) ρ) = d)
    {v V : ℝ≥0∞}
    (hfirst : (m : ℝ≥0∞) * (ENNReal.ofReal (Real.sqrt 3 / 2) ^ d *
      volume (ball (0 : Space d) ρ)) ≤ v)
    (hlarger : (m : ℝ≥0∞) * volume (ball (0 : Space d) ρ) ≤ V)
    (hhalf : v ≤ (d : ℝ≥0∞) / 2) :
    Demon.cleanerPrefixCoupling μ config univ start n
      (prefixDiscrepancy n (n + T) (fun _ => 2 * ρ * (K + 1) * (L + 1))) ≤
      (2 * Demon.concentrationHistoryError d (d ^ 12) ρ ρ C 1 v V) ^ K +
        4 * finiteComparisonError d m ρ +
        2 * (T : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-((d : ℝ) / 2))) := by
  have hden₁ := hProcess.initial_density_failure_le hc hd hp hm start n L T hL hwindow
    hρ hv hfirst hlarger
  have hden₂ := hProcess.initial_density_failure_le hc hd hp hm 0 0 L T hL (by omega)
    hρ hv hfirst hlarger
  simp only [Nat.zero_add] at hden₂
  have hfresh₁ := hProcess.initial_fresh_volume_deficit_le hd hp hm start n T (by omega)
    hρ hv hfirst hlarger hhalf
  have hfresh₂ := hProcess.initial_fresh_volume_deficit_le hd hp hm 0 0 T (by omega)
    hρ hv hfirst hlarger hhalf
  have h := hProcess.demon_prefix_error_le_original_density (v := v) (V := V)
    hc (by omega) hH1 start n T L K
    (by positivity : 0 < d ^ 12) hNT hT hρ hρ (by norm_num : (0 : ℝ) ≤ 1) hρ.le
    ((d : ℝ) / 2) (Demon.polynomial_restart_scale (by omega))
  apply h.trans
  calc
    _ ≤ (2 * Demon.concentrationHistoryError d (d ^ 12) ρ ρ C 1 v V) ^ K +
        (finiteComparisonError d m ρ + finiteComparisonError d m ρ) +
        (finiteComparisonError d m ρ + finiteComparisonError d m ρ +
          2 * (T : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-((d : ℝ) / 2)))) :=
      add_le_add (add_le_add le_rfl (add_le_add hden₁ hden₂))
        (add_le_add (add_le_add hfresh₁ hfresh₂) le_rfl)
    _ = _ := by ring

end Capacity
