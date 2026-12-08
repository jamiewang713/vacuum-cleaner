import Capacity.DemonGoodWindowJump
import Capacity.DemonRadialDensity

/-! Frequent actual radial good times control every ordinary-cleaner jump.
This reuses the conditional fresh-configuration law; it never bounds the
total age of the saved history or forgets old exterior search balls. -/

noncomputable section
open MeasureTheory Set Metric
open scoped Classical ENNReal

namespace Capacity
namespace Demon

theorem windowJumpGood_zero {d : ℕ} (hd : 0 < d) (r : Record d) (L : ℕ) (J a : ℝ)
    (ha : ENNReal.ofReal a ≤ volume (ball (0 : Space d) (J / 2))) :
    WindowJumpGood r 0 L J a := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hz : volume (closure (history r 0) ∩ ball (r.2 0) (((L : ℝ) + 2) * J)) = 0 :=
    measure_mono_null inter_subset_left (by simp [history])
  simpa only [WindowJumpGood, hz, add_zero] using ha

theorem measurableSet_goodWindowJump {d : ℕ} (n L : ℕ) (J a : ℝ) :
    MeasurableSet {w : Path d | WindowJumpGood (w, w) n L J a ∧
      (fun k => w (n + k)) ∈ finiteJumpEvent L J} :=
  ((measurableSet_windowJumpGood n L J a).preimage (measurable_id.prodMk measurable_id)).inter
    ((measurableSet_finiteJumpEvent L J).preimage
      (measurable_pi_lambda _ (fun k => measurable_pi_apply (n + k))))

theorem finiteJumpEvent_subset_radial_density_union {d : ℕ} (hd : 0 < d)
    (N L m : ℕ) (hL : 0 < L) {ρ M J a : ℝ} {v V : ℝ≥0∞}
    (hscale : (N : ℝ) ^ (1 / 4 : ℝ) / 2 ≤ ((L : ℝ) + 2) * J)
    (hvolume : ENNReal.ofReal a + ENNReal.ofReal (M * (((L : ℝ) + 2) * J) ^ ((d : ℝ) / 2)) ≤
      volume (ball (0 : Space d) (J / 2))) :
    finiteJumpEvent m J ⊆
      {w : Path d | (w, w) ∈ radialGeometryDensityFailure 0 N L m ρ M v V} ∪
        ⋃ s ∈ Finset.range (m + 1), {w : Path d | WindowJumpGood (w, w) s L J a ∧
          (fun k => w (s + k)) ∈ finiteJumpEvent L J} := by
  intro w hw
  by_cases hbad : (w, w) ∈ radialGeometryDensityFailure 0 N L m ρ M v V
  · exact Or.inl hbad
  right
  obtain ⟨k, hk, hjump⟩ := hw
  have hrecent : ∃ s ≤ k, k - s < L ∧ WindowJumpGood (w, w) s L J a := by
    by_cases hkL : k < L
    · refine ⟨0, Nat.zero_le _, by omega, windowJumpGood_zero hd (w, w) L J a ?_⟩
      exact le_trans le_self_add hvolume
    · have hpos : 0 < radialHistoryGeometryCount (w, w) 0 N ρ M v V (k - L) L := by
        by_contra h
        apply hbad
        refine ⟨k - L, by omega, ?_⟩
        omega
      obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos
      obtain ⟨hs, hg⟩ := Finset.mem_filter.mp hs
      have hs' := Finset.mem_Ioc.mp hs
      refine ⟨s, by omega, by omega, ?_⟩
      exact (show RadialHistoryGeometry (w, w) s N ρ M v V by
        simpa only [Nat.zero_add] using hg).windowJumpGood hscale hvolume
  obtain ⟨s, hsk, hgap, hgood⟩ := hrecent
  apply mem_iUnion₂.mpr
  refine ⟨s, Finset.mem_range.mpr (by omega), hgood, k - s, hgap, ?_⟩
  simpa only [Nat.add_sub_of_le hsk, ← Nat.add_assoc] using hjump

end Demon

theorem UnitPoissonCountLaw.greedy_good_window_jump_le
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (start : Space d) (n L : ℕ) {J a : ℝ} (hJ : 0 < J) :
    poissonGreedyLaw μ config start {w | Demon.WindowJumpGood (w, w) n L J a ∧
      (fun k => w (n + k)) ∈ finiteJumpEvent L J} ≤ erasedOccupancyError d L a := by
  have : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  let π := Demon.stay (univ : Set (Space d)) Unit
  let P : Set (Unit × Demon.Record d) := {o | Demon.WindowJumpGood o.2 n L J a}
  have hP : MeasurableSet P := (Demon.measurableSet_windowJumpGood n L J a).preimage measurable_snd
  have h := hProcess.stay_good_window_jump_past_le hc hd (Measure.dirac ()) MeasurableSet.univ
    start n L hJ hP (fun _ ho => ho)
  have hE : MeasurableSet {p : Unit × Ω | Demon.observation config π start n p ∈ P ∧
      (fun k => greedyPath (config p.2).1 start (n + k)) ∈ finiteJumpEvent L J} :=
    (hP.preimage (Demon.measurable_observation hc π MeasurableSet.univ start n)).inter
      ((measurableSet_finiteJumpEvent L J).preimage (measurable_pi_lambda _
        (fun k => measurable_greedyPath_eval (hc.comp measurable_snd) measurable_const (n + k))))
  have hb : ((Measure.dirac ()).prod μ) {p : Unit × Ω |
      Demon.observation config π start n p ∈ P ∧
      (fun k => greedyPath (config p.2).1 start (n + k)) ∈ finiteJumpEvent L J} ≤
      erasedOccupancyError d L a :=
    h.trans ((mul_le_mul' prob_le_one le_rfl).trans_eq (one_mul _))
  rw [Measure.dirac_prod, Measure.map_apply measurable_prodMk_left hE] at hb
  rw [poissonGreedyLaw, Measure.map_apply_of_aemeasurable
    (hProcess.greedyPath_aemeasurable start) (Demon.measurableSet_goodWindowJump n L J a)]
  apply (measure_mono_ae _).trans hb
  filter_upwards [hProcess.ae_infinite hd] with ω hi
  rintro ⟨hgood, hjump⟩
  refine ⟨?_, hjump⟩
  change Demon.WindowJumpGood
    (Demon.observed n (Demon.record (config ω).1 π () start n)) n L J a
  rw [Demon.observed_stay_eq_diagonal (config ω).2 hi () start n,
    Demon.windowJumpGood_observed_iff]
  exact hgood

/-- All jumps are controlled by the same radial density input already used
in the coupling. The remaining premise is a deterministic scale inequality,
not a new probabilistic heavy-ball or fresh-volume assumption. -/
theorem UnitPoissonCountLaw.finite_jump_le_radial_density
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (start : Space d) (N L m : ℕ) (hL : 0 < L) {ρ M J a : ℝ} {v V : ℝ≥0∞}
    (hJ : 0 < J) (hscale : (N : ℝ) ^ (1 / 4 : ℝ) / 2 ≤ ((L : ℝ) + 2) * J)
    (hvolume : ENNReal.ofReal a + ENNReal.ofReal (M * (((L : ℝ) + 2) * J) ^ ((d : ℝ) / 2)) ≤
      volume (ball (0 : Space d) (J / 2))) :
    poissonGreedyLaw μ config start (finiteJumpEvent m J) ≤
      poissonGreedyLaw μ config start
        {w | (w, w) ∈ Demon.radialGeometryDensityFailure 0 N L m ρ M v V} +
      ((m + 1 : ℕ) : ℝ≥0∞) * erasedOccupancyError d L a := by
  apply (measure_mono (Demon.finiteJumpEvent_subset_radial_density_union hd N L m hL hscale hvolume)).trans
  apply (measure_union_le _ _).trans
  apply add_le_add le_rfl
  apply (measure_biUnion_finset_le _ _).trans
  calc
    _ ≤ ∑ _s ∈ Finset.range (m + 1), erasedOccupancyError d L a :=
      Finset.sum_le_sum (fun s _ => hProcess.greedy_good_window_jump_le hc hd start s L hJ)
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end Capacity
