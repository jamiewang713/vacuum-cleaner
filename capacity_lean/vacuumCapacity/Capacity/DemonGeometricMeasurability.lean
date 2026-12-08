import Capacity.DemonConcentrationError
import Capacity.DemonHistoryTopology
import Mathlib.Topology.Instances.Real.Lemmas

/-! The complete geometric restart condition is measurable in the observed
record. Testing its growth bound at rational radii is exactly equivalent to
testing every real radius, with no loss in the bound or at the lower cutoff. -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Classical ENNReal Topology

namespace Capacity

theorem radial_volume_growth_iff_rat {d : ℕ} (A : Set (Space d)) (u : Space d)
    (L M α : ℝ) (hα : 0 ≤ α) :
    (∀ s : ℝ, L ≤ s → volume (A ∩ ball u s) ≤ ENNReal.ofReal (M * s ^ α)) ↔
      ∀ q : ℚ, L < (q : ℝ) → volume (A ∩ ball u (q : ℝ)) ≤
        ENNReal.ofReal (M * (q : ℝ) ^ α) := by
  constructor
  · intro h q hq
    exact h q hq.le
  · intro h s hs
    obtain ⟨q, _, hq, hlim⟩ := Real.exists_seq_rat_strictAnti_tendsto s
    have hc : Continuous (fun x : ℝ => ENNReal.ofReal (M * x ^ α)) :=
      ENNReal.continuous_ofReal.comp (continuous_const.mul (Real.continuous_rpow_const hα))
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds (hc.continuousAt.tendsto.comp hlim)
    intro i
    exact (measure_mono (inter_subset_inter_right A (ball_subset_ball (hq i).le))).trans
      (h (q i) (hs.trans_lt (hq i)))

namespace Demon

theorem measurableSet_mem_cthickening_history {d : ℕ} (n : ℕ) (b : ℝ) :
    MeasurableSet {p : Record d × Space d | p.2 ∈ cthickening b (history p.1 n)} := by
  simpa only [mem_cthickening_iff] using
    measurableSet_le (continuous_infEDist_history n).measurable
      (measurable_const (a := ENNReal.ofReal b))

theorem measurable_local_closed_history_volume {d : ℕ} (n : ℕ) (ρ : ℝ) :
    Measurable (fun r : Record d => volume (ball (r.2 n) ρ ∩ closure (history r n))) := by
  have hb : MeasurableSet {p : Record d × Space d | p.2 ∈ ball (p.1.2 n) ρ} :=
    measurableSet_lt (measurable_snd.dist
      (((measurable_pi_apply n).comp measurable_snd).comp measurable_fst)) measurable_const
  exact measurable_measure_prodMk_left (hb.inter (measurableSet_mem_closure_history n))

theorem measurable_local_thickened_history_volume {d : ℕ} (n : ℕ) (b ρ : ℝ) :
    Measurable (fun r : Record d => volume (cthickening b (history r n) ∩ ball (r.2 n) ρ)) := by
  have hb : MeasurableSet {p : Record d × Space d | p.2 ∈ ball (p.1.2 n) ρ} :=
    measurableSet_lt (measurable_snd.dist
      (((measurable_pi_apply n).comp measurable_snd).comp measurable_fst)) measurable_const
  exact measurable_measure_prodMk_left ((measurableSet_mem_cthickening_history n b).inter hb)

theorem measurableSet_history_growth {d : ℕ} (n : ℕ) (b L M α : ℝ) (hα : 0 ≤ α) :
    MeasurableSet {r : Record d | ∀ s : ℝ, L ≤ s →
      volume (cthickening b (history r n) ∩ ball (r.2 n) s) ≤ ENNReal.ofReal (M * s ^ α)} := by
  simp_rw [radial_volume_growth_iff_rat _ _ L M α hα]
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro q
  apply MeasurableSet.iInter
  intro _
  exact measurableSet_le (measurable_local_thickened_history_volume n b q) measurable_const

theorem measurableSet_concentrationHistoryGeometry {d : ℕ} (n N : ℕ)
    (ρ M : ℝ) (v V : ℝ≥0∞) :
    MeasurableSet {r : Record d | ConcentrationHistoryGeometry r n N ρ M v V} := by
  have heq : {r : Record d | ConcentrationHistoryGeometry r n N ρ M v V} =
      {r | volume (ball (r.2 n) ρ ∩ closure (history r n)) ≤ v} ∩
      ({r | volume (ball (r.2 n) ((N : ℝ) * ρ) ∩ closure (history r n)) ≤ V} ∩
      {r | ∀ s : ℝ, Real.sqrt (N : ℝ) ≤ s →
        volume (cthickening (Real.sqrt d) (history r n) ∩ ball (r.2 n) s) ≤
          ENNReal.ofReal (M * s ^ ((d : ℝ) / 2))}) := by
    ext r
    exact ⟨fun h => ⟨h.first_volume, h.larger_volume, h.growth⟩,
      fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
  rw [heq]
  exact (measurableSet_le (measurable_local_closed_history_volume n ρ) measurable_const).inter
    ((measurableSet_le (measurable_local_closed_history_volume n ((N : ℝ) * ρ)) measurable_const).inter
      (measurableSet_history_growth n (Real.sqrt d) (Real.sqrt N) M ((d : ℝ) / 2) (by positivity)))

theorem concentrationHistoryGeometry_observed_iff {d : ℕ} (r : Record d) (n N : ℕ)
    (ρ M : ℝ) (v V : ℝ≥0∞) :
    ConcentrationHistoryGeometry (observed n r) n N ρ M v V ↔
      ConcentrationHistoryGeometry r n N ρ M v V := by
  have hx := observed_endpoint n r
  have hh := history_observed n r
  constructor <;> intro h <;> refine ⟨?_, ?_, ?_⟩
  · simpa only [hx, hh] using h.first_volume
  · simpa only [hx, hh] using h.larger_volume
  · simpa only [hx, hh] using h.growth
  · simpa only [hx, hh] using h.first_volume
  · simpa only [hx, hh] using h.larger_volume
  · simpa only [hx, hh] using h.growth

theorem concentrationHistoryGeometry_measurable_past
    {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (config : Ω → Configuration d) {D : Set (Space d)} (π : Policy d D E)
    (start : Space d) (n N : ℕ) (ρ M : ℝ) (v V : ℝ≥0∞) :
    MeasurableSet[processInformation config π start n]
      {p : E × Ω | ConcentrationHistoryGeometry (observation config π start n p).2 n N ρ M v V} :=
  (measurableSet_concentrationHistoryGeometry n N ρ M v V).preimage
    (measurable_snd.comp (comap_measurable (observation config π start n)))

end Demon
end Capacity
