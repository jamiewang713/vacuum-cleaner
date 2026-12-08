import Capacity.DemonRadialDensity
import Capacity.DemonThickenedHistoryVolume

/-! Finite-radius restart geometry, with the complete swept history retained.
The radius cutoff is removed by a bound on total thickened volume. This is
the large-radius part of the local-to-global argument in once.pdf Lemma 3.2. -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Classical ENNReal Topology

namespace Capacity

theorem radial_volume_growth_on_Icc_iff_rat {d : ℕ} (A : Set (Space d))
    (u : Space d) (L R M α : ℝ) (hα : 0 ≤ α) :
    (∀ s : ℝ, L ≤ s → s ≤ R →
      volume (A ∩ ball u s) ≤ ENNReal.ofReal (M * s ^ α)) ↔
    (L ≤ R → volume (A ∩ ball u R) ≤ ENNReal.ofReal (M * R ^ α)) ∧
      ∀ q : ℚ, L < (q : ℝ) → (q : ℝ) < R →
        volume (A ∩ ball u (q : ℝ)) ≤ ENNReal.ofReal (M * (q : ℝ) ^ α) := by
  constructor
  · intro h
    exact ⟨fun hLR => h R hLR le_rfl, fun q hL hR => h q hL.le hR.le⟩
  · rintro ⟨hend, hrat⟩ s hL hR
    rcases hR.eq_or_lt with h | h
    · subst s
      exact hend hL
    obtain ⟨q, _, hq, hlim⟩ := Real.exists_seq_rat_strictAnti_tendsto s
    have hc : Continuous (fun x : ℝ => ENNReal.ofReal (M * x ^ α)) :=
      ENNReal.continuous_ofReal.comp (continuous_const.mul (Real.continuous_rpow_const hα))
    apply le_of_tendsto_of_tendsto tendsto_const_nhds (hc.continuousAt.tendsto.comp hlim)
    filter_upwards [hlim.eventually (gt_mem_nhds h)] with i hi
    exact (measure_mono (inter_subset_inter_right A (ball_subset_ball (hq i).le))).trans
      (hrat (q i) (hL.trans_lt (hq i)) hi)

namespace Demon

structure FiniteRadiusHistoryGeometry {d : ℕ} (r : Record d) (n N : ℕ)
    (R ρ M : ℝ) (v V : ℝ≥0∞) : Prop where
  first_volume : volume (ball (r.2 n) ρ ∩ closure (history r n)) ≤ v
  larger_volume : volume (ball (r.2 n) ((N : ℝ) * ρ) ∩ closure (history r n)) ≤ V
  growth : ∀ s : ℝ, (N : ℝ) ^ (1 / 4 : ℝ) / 2 ≤ s → s ≤ R →
    volume (cthickening (Real.sqrt d) (history r n) ∩ ball (r.2 n) s) ≤
      ENNReal.ofReal (M * s ^ ((d : ℝ) / 2))

theorem measurableSet_finiteRadiusHistoryGeometry {d : ℕ} (n N : ℕ)
    (R ρ M : ℝ) (v V : ℝ≥0∞) :
    MeasurableSet {r : Record d | FiniteRadiusHistoryGeometry r n N R ρ M v V} := by
  have hg : MeasurableSet {r : Record d | ∀ s : ℝ,
      (N : ℝ) ^ (1 / 4 : ℝ) / 2 ≤ s → s ≤ R →
      volume (cthickening (Real.sqrt d) (history r n) ∩ ball (r.2 n) s) ≤
        ENNReal.ofReal (M * s ^ ((d : ℝ) / 2))} := by
    simp_rw [radial_volume_growth_on_Icc_iff_rat _ _ _ R M ((d : ℝ) / 2) (by positivity)]
    apply MeasurableSet.inter
    · change MeasurableSet {r : Record d | (N : ℝ) ^ (1 / 4 : ℝ) / 2 ≤ R →
        volume (cthickening (Real.sqrt d) (history r n) ∩ ball (r.2 n) R) ≤
          ENNReal.ofReal (M * R ^ ((d : ℝ) / 2))}
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter (fun _ : (N : ℝ) ^ (1 / 4 : ℝ) / 2 ≤ R => measurableSet_le
        (measurable_local_thickened_history_volume n (Real.sqrt d) R) measurable_const)
    · change MeasurableSet {r : Record d | ∀ q : ℚ,
        (N : ℝ) ^ (1 / 4 : ℝ) / 2 < (q : ℝ) → (q : ℝ) < R →
        volume (cthickening (Real.sqrt d) (history r n) ∩ ball (r.2 n) (q : ℝ)) ≤
          ENNReal.ofReal (M * (q : ℝ) ^ ((d : ℝ) / 2))}
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter (fun q : ℚ => MeasurableSet.iInter
        (fun _ : (N : ℝ) ^ (1 / 4 : ℝ) / 2 < (q : ℝ) =>
        MeasurableSet.iInter (fun _ : (q : ℝ) < R => measurableSet_le
          (measurable_local_thickened_history_volume n (Real.sqrt d) q) measurable_const)))
  have heq : {r : Record d | FiniteRadiusHistoryGeometry r n N R ρ M v V} =
      {r | volume (ball (r.2 n) ρ ∩ closure (history r n)) ≤ v} ∩
      ({r | volume (ball (r.2 n) ((N : ℝ) * ρ) ∩ closure (history r n)) ≤ V} ∩
      {r | ∀ s : ℝ, (N : ℝ) ^ (1 / 4 : ℝ) / 2 ≤ s → s ≤ R →
        volume (cthickening (Real.sqrt d) (history r n) ∩ ball (r.2 n) s) ≤
          ENNReal.ofReal (M * s ^ ((d : ℝ) / 2))}) := by
    ext r
    exact ⟨fun h => ⟨h.first_volume, h.larger_volume, h.growth⟩,
      fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
  rw [heq]
  exact (measurableSet_le (measurable_local_closed_history_volume n ρ) measurable_const).inter
    ((measurableSet_le (measurable_local_closed_history_volume n ((N : ℝ) * ρ)) measurable_const).inter hg)

theorem finiteRadiusHistoryGeometry_observed_iff {d : ℕ} (r : Record d) (n N : ℕ)
    (R ρ M : ℝ) (v V : ℝ≥0∞) :
    FiniteRadiusHistoryGeometry (observed n r) n N R ρ M v V ↔
      FiniteRadiusHistoryGeometry r n N R ρ M v V := by
  have hx := observed_endpoint n r
  have hh := history_observed n r
  constructor <;> intro h <;> refine ⟨?_, ?_, ?_⟩
  · simpa only [hx, hh] using h.first_volume
  · simpa only [hx, hh] using h.larger_volume
  · simpa only [hx, hh] using h.growth
  · simpa only [hx, hh] using h.first_volume
  · simpa only [hx, hh] using h.larger_volume
  · simpa only [hx, hh] using h.growth

theorem finiteRadiusHistoryGeometry_congr_observed {d : ℕ} {r s : Record d}
    {n : ℕ} (heq : observed n r = observed n s) (N : ℕ) (R ρ M : ℝ) (v V : ℝ≥0∞) :
    FiniteRadiusHistoryGeometry r n N R ρ M v V ↔
      FiniteRadiusHistoryGeometry s n N R ρ M v V := by
  have h := congrArg (fun a => FiniteRadiusHistoryGeometry a n N R ρ M v V) heq
  simpa only [finiteRadiusHistoryGeometry_observed_iff] using iff_of_eq h

theorem FiniteRadiusHistoryGeometry.to_radial_of_total_volume {d n N : ℕ}
    {r : Record d} {R ρ M : ℝ} {v V : ℝ≥0∞}
    (h : FiniteRadiusHistoryGeometry r n N R ρ M v V) (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hmass : volume (cthickening (Real.sqrt d) (history r n)) ≤
      ENNReal.ofReal (M * R ^ ((d : ℝ) / 2))) :
    RadialHistoryGeometry r n N ρ M v V := by
  refine ⟨h.first_volume, h.larger_volume, ?_⟩
  intro s hs
  by_cases hsR : s ≤ R
  · exact h.growth s hs hsR
  · exact (measure_mono inter_subset_left).trans (hmass.trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hR (le_of_not_ge hsR) (by positivity)) hM)))

theorem FiniteRadiusHistoryGeometry.to_radial_of_step_cap {d n m N : ℕ}
    (hd : 0 < d) {r : Record d} (hn : n ≤ m) {R ρ M J : ℝ} {v V : ℝ≥0∞}
    (h : FiniteRadiusHistoryGeometry r n N R ρ M v V)
    (hR : 0 ≤ R) (hM : 0 ≤ M) (hJ : 0 ≤ J)
    (hcap : ∀ i < m, dist (r.1 i) (r.2 (i + 1)) ≤ J)
    (hvolume : (2 * (m : ℝ≥0∞) + 1) * volume (ball (0 : Space d) (Real.sqrt d + J)) ≤
      ENNReal.ofReal (M * R ^ ((d : ℝ) / 2))) :
    RadialHistoryGeometry r n N ρ M v V := by
  apply h.to_radial_of_total_volume hR hM
  exact (thickened_history_volume_le hd r n hJ (Real.sqrt_nonneg _)
    (fun i hi => hcap i (hi.trans_le hn))).trans
      ((mul_le_mul' (by exact_mod_cast
        (show 2 * n + 1 ≤ 2 * m + 1 by omega)) le_rfl).trans hvolume)

end Demon
end Capacity
