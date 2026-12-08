import Capacity.DemonFiniteRadiusGeometry
import Capacity.DemonRadialInitialDensity
import Capacity.PoissonOccupancyScale

/-! Local finite-radius density events and their transfer to the ordinary
cleaner. Domains do not erase exterior search balls or compress the clock.
Local density probabilities remain explicit; no form of H2 is assumed here. -/

noncomputable section
open MeasureTheory Set Metric
open scoped Classical ENNReal

namespace Capacity
namespace Demon

def finiteRadiusGeometryCount {d : ℕ} (r : Record d) (n N : ℕ)
    (R ρ M : ℝ) (v V : ℝ≥0∞) (s L : ℕ) : ℕ :=
  ((Finset.Ioc s (s + L)).filter
    (fun t => FiniteRadiusHistoryGeometry r (n + t) N R ρ M v V)).card

theorem measurable_finiteRadiusGeometryCount {d : ℕ} (n N : ℕ)
    (R ρ M : ℝ) (v V : ℝ≥0∞) (s L : ℕ) :
    Measurable (fun r : Record d => finiteRadiusGeometryCount r n N R ρ M v V s L) := by
  simp only [finiteRadiusGeometryCount, Finset.card_filter]
  exact Finset.measurable_sum _ (fun t _ =>
    measurable_const.ite (measurableSet_finiteRadiusHistoryGeometry (n + t) N R ρ M v V)
      measurable_const)

/-- A window is tested when its starting endpoint lies in A. The geometry
tests throughout the window use the full accumulated exploration record. -/
def localRadialDensityFailure {d : ℕ} (A : Set (Space d)) (n N L T : ℕ)
    (R ρ M : ℝ) (v V : ℝ≥0∞) : Set (Record d) :=
  {r | ∃ s ≤ T, r.2 (n + s) ∈ A ∧ 2 * finiteRadiusGeometryCount r n N R ρ M v V s L ≤ L}

theorem measurableSet_localRadialDensityFailure {d : ℕ} {A : Set (Space d)}
    (hA : MeasurableSet A) (n N L T : ℕ) (R ρ M : ℝ) (v V : ℝ≥0∞) :
    MeasurableSet (localRadialDensityFailure A n N L T R ρ M v V) := by
  unfold localRadialDensityFailure
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro s
  by_cases hs : s ≤ T
  · simp only [hs, true_and]
    exact (hA.preimage ((measurable_pi_apply (n + s)).comp measurable_snd)).inter
      (measurableSet_le (measurable_const.mul
        (measurable_finiteRadiusGeometryCount n N R ρ M v V s L)) measurable_const)
  · simp only [hs, false_and, Set.ofPred_false]
    exact MeasurableSet.empty

theorem localRadialDensityFailure_observed_iff {d : ℕ} (r : Record d)
    (A : Set (Space d)) (n N L T m : ℕ) (hm : n + (T + L) ≤ m)
    (R ρ M : ℝ) (v V : ℝ≥0∞) :
    observed m r ∈ localRadialDensityFailure A n N L T R ρ M v V ↔
      r ∈ localRadialDensityFailure A n N L T R ρ M v V := by
  have hc (s : ℕ) (hs : s ≤ T) :
      finiteRadiusGeometryCount (observed m r) n N R ρ M v V s L =
        finiteRadiusGeometryCount r n N R ρ M v V s L := by
    unfold finiteRadiusGeometryCount
    congr 1
    apply Finset.filter_congr
    intro t ht
    have ht' := (Finset.mem_Ioc.mp ht).2
    exact finiteRadiusHistoryGeometry_congr_observed
      (observed_nested (by omega : n + t ≤ m) r) N R ρ M v V
  have hx (s : ℕ) (hs : s ≤ T) : (observed m r).2 (n + s) = r.2 (n + s) := by
    simp only [observed, min_eq_left (show n + s ≤ m by omega)]
  constructor <;> rintro ⟨s, hs, hA, hbad⟩ <;> refine ⟨s, hs, ?_, ?_⟩
  · rwa [hx s hs] at hA
  · rwa [hc s hs] at hbad
  · rwa [hx s hs]
  · rwa [hc s hs]

/-- Deterministic local-to-global density inclusion. One common step-cap
event provides both spatial range and the large-radius geometry. -/
theorem radialDensityFailure_subset_jump_union_local {d : ℕ} (hd : 0 < d)
    (start : Space d) (n N L T m : ℕ) (hm : n + (T + L) ≤ m)
    {R ρ M J : ℝ} {v V : ℝ≥0∞} (hR : 0 ≤ R) (hM : 0 ≤ M) (hJ : 0 ≤ J)
    (hvolume : (2 * (m : ℝ≥0∞) + 1) * volume (ball (0 : Space d) (Real.sqrt d + J)) ≤
      ENNReal.ofReal (M * R ^ ((d : ℝ) / 2)))
    {ι : Type*} (I : Finset ι) (A : ι → Set (Space d))
    (hcover : ∀ z ∈ closedBall start ((m : ℝ) * J), ∃ i ∈ I, z ∈ A i)
    (w : Path d) (hstart : w 0 = start)
    (hbad : (w, w) ∈ radialGeometryDensityFailure n N L T ρ M v V) :
    w ∈ finiteJumpEvent m J ∨
      (w, w) ∈ ⋃ i ∈ I, localRadialDensityFailure (A i) n N L T R ρ M v V := by
  by_cases hjump : w ∈ finiteJumpEvent m J
  · exact Or.inl hjump
  right
  have hcap : ∀ j < m, dist (w j) (w (j + 1)) ≤ J :=
    fun j hj => (lt_of_not_ge (fun h => hjump ⟨j, hj, h⟩)).le
  obtain ⟨s, hs, hbad⟩ := hbad
  have hdist : dist (w (n + s)) start ≤ (m : ℝ) * J := by
    have h := dist_le_steps_mul w hcap (Nat.zero_le (n + s)) (by omega : n + s ≤ m)
    simp only [Nat.sub_zero, hstart] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast
      (show n + s ≤ m by omega)) hJ)
  obtain ⟨i, hi, hiA⟩ := hcover _ hdist
  apply mem_iUnion₂.mpr
  refine ⟨i, hi, s, hs, hiA, ?_⟩
  have hcount : finiteRadiusGeometryCount (w, w) n N R ρ M v V s L ≤
      radialHistoryGeometryCount (w, w) n N ρ M v V s L := by
    apply Finset.card_le_card
    intro t ht
    obtain ⟨ht, hg⟩ := Finset.mem_filter.mp ht
    refine Finset.mem_filter.mpr ⟨ht, ?_⟩
    exact hg.to_radial_of_step_cap hd (by have := (Finset.mem_Ioc.mp ht).2; omega)
      hR hM hJ hcap hvolume
  omega

end Demon

/-- Every finite observed-record event has exactly its ordinary-cleaner law
under the stay policy, for any measurable domain. -/
theorem UnitPoissonCountLaw.stay_observation_event_law
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    {D : Set (Space d)} (hD : MeasurableSet D) (start : Space d) (m : ℕ)
    {B : Set (Demon.Record d)} (hB : MeasurableSet B)
    (hobs : ∀ r, Demon.observed m r ∈ B ↔ r ∈ B) :
    ((Measure.dirac ()).prod μ)
      {p | (Demon.observation config (Demon.stay D Unit) start m p).2 ∈ B} =
      poissonGreedyLaw μ config start {w | (w, w) ∈ B} := by
  have : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  have htest : MeasurableSet {p : Unit × Ω |
      (Demon.observation config (Demon.stay D Unit) start m p).2 ∈ B} :=
    hB.preimage (measurable_snd.comp (Demon.measurable_observation hc _ hD _ _))
  rw [Measure.dirac_prod, Measure.map_apply measurable_prodMk_left htest]
  change μ {ω | Demon.observedRecord (Demon.stay D Unit) () start m (config ω) ∈ B} = _
  have hdiag : MeasurableSet {w : Path d | (w, w) ∈ B} :=
    hB.preimage (measurable_id.prodMk measurable_id)
  rw [poissonGreedyLaw, Measure.map_apply_of_aemeasurable
    (hProcess.greedyPath_aemeasurable start) hdiag]
  apply measure_congr
  filter_upwards [hProcess.ae_infinite hd] with ω hi
  apply propext
  change Demon.observed m (Demon.record (config ω).1 (Demon.stay D Unit) () start m) ∈ B ↔ _
  rw [Demon.observed_stay_eq_diagonal (config ω).2 hi () start m]
  exact hobs _

theorem UnitPoissonCountLaw.radial_density_le_local_demons
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (start : Space d) (n N L T m : ℕ) (hm : n + (T + L) ≤ m)
    {R ρ M J : ℝ} {v V : ℝ≥0∞} (hR : 0 ≤ R) (hM : 0 ≤ M) (hJ : 0 < J)
    (hvolume : (2 * (m : ℝ≥0∞) + 1) * volume (ball (0 : Space d) (Real.sqrt d + J)) ≤
      ENNReal.ofReal (M * R ^ ((d : ℝ) / 2)))
    {ι : Type*} (I : Finset ι) (A D : ι → Set (Space d))
    (hA : ∀ i ∈ I, MeasurableSet (A i)) (hD : ∀ i ∈ I, MeasurableSet (D i))
    (hcover : ∀ z ∈ closedBall start ((m : ℝ) * J), ∃ i ∈ I, z ∈ A i) :
    poissonGreedyLaw μ config start
      {w | (w, w) ∈ Demon.radialGeometryDensityFailure n N L T ρ M v V} ≤
      occupancyJumpError d m J + ∑ i ∈ I, ((Measure.dirac ()).prod μ)
        {p | (Demon.observation config (Demon.stay (D i) Unit) start m p).2 ∈
          Demon.localRadialDensityFailure (A i) n N L T R ρ M v V} := by
  have : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  have hsub : {w | (w, w) ∈ Demon.radialGeometryDensityFailure n N L T ρ M v V}
      ≤ᵐ[poissonGreedyLaw μ config start] (finiteJumpEvent m J ∪
        ⋃ i ∈ I, {w | (w, w) ∈ Demon.localRadialDensityFailure (A i) n N L T R ρ M v V} :
          Set (Path d)) := by
    filter_upwards [hProcess.greedyLaw_starts_ae start] with w hw
    intro h
    rcases Demon.radialDensityFailure_subset_jump_union_local hd start n N L T m hm
      hR hM hJ.le hvolume I A hcover w hw h with hj | hl
    · exact Or.inl hj
    · right
      obtain ⟨i, hi, hlocal⟩ := mem_iUnion₂.mp hl
      exact mem_iUnion₂.mpr ⟨i, hi, hlocal⟩
  apply (measure_mono_ae hsub).trans
  apply (measure_union_le _ _).trans
  apply add_le_add (hProcess.finite_jump_probability_le_occupancy hd start m hJ)
  apply (measure_biUnion_finset_le _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  exact (hProcess.stay_observation_event_law hc hd (hD i hi) start m
    (Demon.measurableSet_localRadialDensityFailure (hA i hi) n N L T R ρ M v V)
    (fun r => Demon.localRadialDensityFailure_observed_iff r (A i) n N L T m hm R ρ M v V)).symm.le

end Capacity
