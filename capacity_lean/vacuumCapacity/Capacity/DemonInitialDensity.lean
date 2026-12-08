import Capacity.DemonInitialGeometry
import Capacity.DemonGeometricDensity

/-! Transfer simultaneous initial geometric control to the actual saved
records used in the prefix coupling. Every positive-length comparison window
in the controlled initial interval has all of its times good. -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Classical ENNReal Topology

namespace Capacity
namespace Demon

theorem observed_stay_eq_diagonal {d : ℕ} {D : Set (Space d)}
    {E : Type*} [MeasurableSpace E] {S : Set (Space d)}
    (hl : LocallyFiniteConfiguration S) (hi : S.Infinite)
    (e : E) (start : Space d) (m : ℕ) :
    observed m (record S (stay D E) e start m) =
      observed m (greedyPath S start, greedyPath S start) := by
  apply observed_eq_of_prefix_eq
  · intro i hi'
    rw [record_center_lt S (stay D E) e start hi', center_stay]
    exact (stay_eq_greedy hl hi e start i).1
  · intro i hi'
    exact (record_endpoint_le S (stay D E) e start hi').trans
      (stay_eq_greedy hl hi e start i).1

theorem geometryDensityFailure_observed_iff {d : ℕ} (r : Record d)
    (n N L T m : ℕ) (hm : n + (T + L) ≤ m) (ρ M : ℝ) (v V : ℝ≥0∞) :
    observed m r ∈ geometryDensityFailure n N L T ρ M v V ↔
      r ∈ geometryDensityFailure n N L T ρ M v V := by
  have hc (s : ℕ) (hs : s ≤ T) :
      historyGeometryCount (observed m r) n N ρ M v V s L =
        historyGeometryCount r n N ρ M v V s L := by
    unfold historyGeometryCount
    congr 1
    apply Finset.filter_congr
    intro t ht
    have ht' := (Finset.mem_Ioc.mp ht).2
    exact concentrationHistoryGeometry_congr_observed
      (observed_nested (by omega : n + t ≤ m) r) N ρ M v V
  constructor <;> rintro ⟨s, hs, h⟩ <;> refine ⟨s, hs, ?_⟩
  · rwa [hc s hs] at h
  · rwa [hc s hs]

theorem geometryDensityFailure_diagonal_subset {d : ℕ}
    (n N L T m : ℕ) (hL : 0 < L) (hm : n + (T + L) ≤ m)
    (ρ M : ℝ) (v V : ℝ≥0∞) :
    {w : Path d | (w, w) ∈ geometryDensityFailure n N L T ρ M v V} ⊆
      initialGeometryFailure m N ρ M v V := by
  rintro w ⟨s, hs, hbad⟩
  by_contra hgood
  have hg : ∀ i ≤ m, ConcentrationHistoryGeometry (w, w) i N ρ M v V := by
    intro i hi
    by_contra h
    exact hgood ⟨i, hi, h⟩
  have hc : historyGeometryCount (w, w) n N ρ M v V s L = L := by
    unfold historyGeometryCount
    rw [Finset.filter_eq_self.mpr (fun t ht => hg (n + t) (by
      have ht' := (Finset.mem_Ioc.mp ht).2
      omega))]
    simp
  rw [hc] at hbad
  omega

end Demon

/-- The saved-record density event in the canonical coupling is bounded by
the simultaneous path-geometry failure, without an extra union bound. -/
theorem UnitPoissonCountLaw.initial_density_failure_le_geometry
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (start : Space d) (n N L T m : ℕ) (hL : 0 < L) (hm : n + (T + L) ≤ m)
    (ρ M : ℝ) (v V : ℝ≥0∞) :
    ((Measure.dirac ()).prod μ)
      {p | (Demon.observation config (Demon.stay univ Unit) start (n + (T + L)) p).2 ∈
        Demon.geometryDensityFailure n N L T ρ M v V} ≤
      poissonGreedyLaw μ config start (initialGeometryFailure m N ρ M v V) := by
  have : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  have htest : MeasurableSet {p : Unit × Ω |
      (Demon.observation config (Demon.stay univ Unit) start (n + (T + L)) p).2 ∈
        Demon.geometryDensityFailure n N L T ρ M v V} :=
    (Demon.measurableSet_geometryDensityFailure n N L T ρ M v V).preimage
      (measurable_snd.comp (Demon.measurable_observation hc _ MeasurableSet.univ _ _))
  rw [Measure.dirac_prod, Measure.map_apply measurable_prodMk_left htest]
  change μ {ω | Demon.observedRecord (Demon.stay univ Unit) () start (n + (T + L))
      (config ω) ∈ Demon.geometryDensityFailure n N L T ρ M v V} ≤ _
  rw [poissonGreedyLaw, Measure.map_apply_of_aemeasurable
    (hProcess.greedyPath_aemeasurable start) (measurableSet_initialGeometryFailure m N ρ M v V)]
  apply measure_mono_ae
  filter_upwards [hProcess.ae_infinite hd] with ω hi
  intro h
  change Demon.observed (n + (T + L))
    (Demon.record (config ω).1 (Demon.stay univ Unit) () start (n + (T + L))) ∈ _ at h
  rw [Demon.observed_stay_eq_diagonal (config ω).2 hi () start (n + (T + L))] at h
  have hdiag := (Demon.geometryDensityFailure_observed_iff
    (greedyPath (config ω).1 start, greedyPath (config ω).1 start) n N L T
    (n + (T + L)) le_rfl ρ M v V).mp h
  exact Demon.geometryDensityFailure_diagonal_subset n N L T m hL hm ρ M v V hdiag

theorem UnitPoissonCountLaw.initial_density_failure_le
    {d p m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config)
    (hd : 384 ≤ d) (hp : p + 1 ≤ d) (hm : m ≤ d ^ p)
    (start : Space d) (n L T : ℕ) (hL : 0 < L) (hwindow : n + (T + L) ≤ m)
    {ρ : ℝ} (hρ : 0 < ρ) (hv : volume (ball (0 : Space d) ρ) = d)
    {v V : ℝ≥0∞}
    (hfirst : (m : ℝ≥0∞) * (ENNReal.ofReal (Real.sqrt 3 / 2) ^ d *
      volume (ball (0 : Space d) ρ)) ≤ v)
    (hlarger : (m : ℝ≥0∞) * volume (ball (0 : Space d) ρ) ≤ V) :
    ((Measure.dirac ()).prod μ)
      {p | (Demon.observation config (Demon.stay univ Unit) start (n + (T + L)) p).2 ∈
        Demon.geometryDensityFailure n (d ^ 12) L T ρ 1 v V} ≤
      finiteComparisonError d m ρ :=
  (hProcess.initial_density_failure_le_geometry hc (by omega) start n (d ^ 12) L T m
    hL hwindow ρ 1 v V).trans
      (hProcess.initial_geometry_failure_le hd hp hm start hρ hv hfirst hlarger)

theorem initial_density_eventually_good (p k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ {Ω : Type*} [MeasurableSpace Ω]
      (μ : Measure Ω) (config : Ω → Configuration d), UnitPoissonCountLaw μ config →
      Measurable config → ∀ (start : Space d) (n L T m : ℕ) (ρ : ℝ),
      0 < L → n + (T + L) ≤ m → m ≤ d ^ p → 0 < ρ →
      volume (ball (0 : Space d) ρ) = d →
      ((Measure.dirac ()).prod μ)
        {a | (Demon.observation config (Demon.stay univ Unit) start (n + (T + L)) a).2 ∈
          Demon.geometryDensityFailure n (d ^ 12) L T ρ 1
            (ENNReal.ofReal (ε / (d : ℝ) ^ k)) ((d : ℝ≥0∞) ^ (p + 1))} ≤
        ENNReal.ofReal (ε / (d : ℝ) ^ k) := by
  filter_upwards [initial_geometry_eventually_good p k hε, eventually_ge_atTop 1]
    with d he hd Ω _ μ config hProcess hc start n L T m ρ hL hwindow hm hρ hv
  exact (hProcess.initial_density_failure_le_geometry hc (by omega) start n (d ^ 12) L T m
    hL hwindow ρ 1 _ _).trans (he μ config hProcess start m ρ hm hρ hv)

end Capacity
