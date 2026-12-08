import Capacity.DemonGeometricWindows

/-! Reduce missing joint geometric windows to density failures under the
two original demon laws. A terminal record determines every earlier geometry
test, since search centers and swept history are retained. No independence
between the two coupled histories, and no density estimate, is assumed. -/

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped Classical ENNReal

namespace Capacity
namespace Demon

theorem coherent_records_observed {d : ℕ} (n : ℕ) (r : ℕ → Record d)
    (h : ∀ k, observed (n + k) (r (k + 1)) = observed (n + k) (r k))
    {j k : ℕ} (hjk : j ≤ k) : observed (n + j) (r k) = observed (n + j) (r j) := by
  induction k with
  | zero =>
      have : j = 0 := by omega
      subst j
      rfl
  | succ k ih =>
      by_cases heq : j = k + 1
      · subst j; rfl
      · have hjk' : j ≤ k := by omega
        have he := congrArg (observed (n + j)) (h k)
        simp only [observed_nested (Nat.add_le_add_left hjk' n)] at he
        exact he.trans (ih hjk')

theorem concentrationHistoryGeometry_congr_observed {d : ℕ} {r s : Record d}
    {n : ℕ} (heq : observed n r = observed n s) (N : ℕ) (ρ M : ℝ) (v V : ℝ≥0∞) :
    ConcentrationHistoryGeometry r n N ρ M v V ↔ ConcentrationHistoryGeometry s n N ρ M v V := by
  have h := congrArg (fun a => ConcentrationHistoryGeometry a n N ρ M v V) heq
  simpa only [concentrationHistoryGeometry_observed_iff] using iff_of_eq h

theorem commonStepRun_geometry_iff_earlier {d : ℕ} {E : Type*} [MeasurableSpace E]
    {D : Set (Space d)} (π : Policy d D E) (n : ℕ) (o : E × Record d)
    (Q : ℕ → Configuration d) {t K : ℕ} (htK : t ≤ K)
    (N : ℕ) (ρ M : ℝ) (v V : ℝ≥0∞) :
    ConcentrationHistoryGeometry (commonStepRun π n o Q K).2 (n + t) N ρ M v V ↔
      ConcentrationHistoryGeometry (commonStepRun π n o Q t).2 (n + t) N ρ M v V :=
  concentrationHistoryGeometry_congr_observed
    (coherent_records_observed n (fun k => (commonStepRun π n o Q k).2)
      (commonStepRun_coherent π n o Q) htK) N ρ M v V

def historyGeometryCount {d : ℕ} (r : Record d) (n N : ℕ) (ρ M : ℝ)
    (v V : ℝ≥0∞) (s L : ℕ) : ℕ :=
  ((Finset.Ioc s (s + L)).filter
    (fun t => ConcentrationHistoryGeometry r (n + t) N ρ M v V)).card

theorem measurable_historyGeometryCount {d : ℕ} (n N : ℕ) (ρ M : ℝ)
    (v V : ℝ≥0∞) (s L : ℕ) :
    Measurable (fun r : Record d => historyGeometryCount r n N ρ M v V s L) := by
  simp only [historyGeometryCount, Finset.card_filter]
  exact Finset.measurable_sum _ (fun t _ =>
    measurable_const.ite (measurableSet_concentrationHistoryGeometry (n + t) N ρ M v V)
      measurable_const)

def geometryDensityFailure {d : ℕ} (n N L T : ℕ) (ρ M : ℝ) (v V : ℝ≥0∞) : Set (Record d) :=
  {r | ∃ s ≤ T, 2 * historyGeometryCount r n N ρ M v V s L ≤ L}

theorem measurableSet_geometryDensityFailure {d : ℕ} (n N L T : ℕ)
    (ρ M : ℝ) (v V : ℝ≥0∞) :
    MeasurableSet (geometryDensityFailure (d := d) n N L T ρ M v V) := by
  unfold geometryDensityFailure
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro s
  by_cases hs : s ≤ T
  · simp only [hs, true_and]
    exact measurableSet_le (measurable_const.mul (measurable_historyGeometryCount n N ρ M v V s L))
      measurable_const
  · simp only [hs, false_and, Set.ofPred_false]
    exact MeasurableSet.empty

theorem pairConcentration_missing_windows_subset
    {d : ℕ} {Ω E₁ E₂ : Type*} [MeasurableSpace E₁] [MeasurableSpace E₂]
    (config : Ω → Configuration d) {D₁ D₂ : Set (Space d)}
    (π₁ : Policy d D₁ E₁) (n₁ : ℕ) (π₂ : Policy d D₂ E₂) (n₂ N L T : ℕ)
    (ρ M : ℝ) (v V : ℝ≥0∞) :
    {p : PairSample d E₁ E₂ Ω | ¬ HasGoodWindows
      (pairConcentrationGood config π₁ n₁ π₂ n₂ N ρ M v V) L T p} ⊆
      {p | (commonStepRun π₁ n₁ p.1.1 (fun j => config (p.2 j)) (T + L)).2 ∈
        geometryDensityFailure n₁ N L T ρ M v V} ∪
      {p | (commonStepRun π₂ n₂ p.1.2 (fun j => config (p.2 j)) (T + L)).2 ∈
        geometryDensityFailure n₂ N L T ρ M v V} := by
  intro p hp
  by_contra hbad
  have h₁ : ∀ s ≤ T, L < 2 * historyGeometryCount
      (commonStepRun π₁ n₁ p.1.1 (fun j => config (p.2 j)) (T + L)).2 n₁ N ρ M v V s L := by
    intro s hs
    exact lt_of_not_ge (fun h => hbad (Or.inl ⟨s, hs, h⟩))
  have h₂ : ∀ s ≤ T, L < 2 * historyGeometryCount
      (commonStepRun π₂ n₂ p.1.2 (fun j => config (p.2 j)) (T + L)).2 n₂ N ρ M v V s L := by
    intro s hs
    exact lt_of_not_ge (fun h => hbad (Or.inr ⟨s, hs, h⟩))
  let G₁ := fun t => {q : PairSample d E₁ E₂ Ω |
    ConcentrationHistoryGeometry (commonStepRun π₁ n₁ q.1.1 (fun j => config (q.2 j)) (T + L)).2
      (n₁ + t) N ρ M v V}
  let G₂ := fun t => {q : PairSample d E₁ E₂ Ω |
    ConcentrationHistoryGeometry (commonStepRun π₂ n₂ q.1.2 (fun j => config (q.2 j)) (T + L)).2
      (n₂ + t) N ρ M v V}
  have hwin := hasGoodWindows_inter_of_majorities G₁ G₂ L T p h₁ h₂
  apply hp
  intro s hs
  obtain ⟨t, hst, htL, ht₁, ht₂⟩ := hwin s hs
  refine ⟨t, hst, htL, ?_⟩
  change let o := noiseRun (pairSearchSample config π₁ n₁ π₂ n₂) p.1 p.2 t
    ConcentrationHistoryGeometry o.1.2 (n₁ + t) N ρ M v V ∧
      ConcentrationHistoryGeometry o.2.2 (n₂ + t) N ρ M v V
  rw [pairSearchRun_eq]
  exact ⟨(commonStepRun_geometry_iff_earlier π₁ n₁ p.1.1 _ (by omega : t ≤ T + L) N ρ M v V).mp ht₁,
    (commonStepRun_geometry_iff_earlier π₂ n₂ p.1.2 _ (by omega : t ≤ T + L) N ρ M v V).mp ht₂⟩

end Demon

theorem UnitPoissonCountLaw.demon_sample_geometry_density_law
    {d : ℕ} {Ω A E : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (ν : Measure E) [IsProbabilityMeasure ν]
    {D : Set (Space d)} (π : Demon.Policy d D E) (hD : MeasurableSet D)
    (start : Space d) (n N L T : ℕ) (ρ M : ℝ) (v V : ℝ≥0∞)
    (σ : Measure A) [IsProbabilityMeasure σ] {u : A → E × Demon.Record d} (hu : Measurable u)
    (hσ : σ.map u = (ν.prod μ).map (Demon.observation config π start n)) :
    (σ.prod (Measure.infinitePi (fun _ : ℕ => μ)))
      {p | (Demon.commonStepRun π n (u p.1) (fun j => config (p.2 j)) (T + L)).2 ∈
        Demon.geometryDensityFailure n N L T ρ M v V} =
      (ν.prod μ) {p | (Demon.observation config π start (n + (T + L)) p).2 ∈
        Demon.geometryDensityFailure n N L T ρ M v V} := by
  have hR : Measurable (fun p : A × (ℕ → Ω) =>
      Demon.commonStepRun π n (u p.1) (fun j => config (p.2 j)) (T + L)) := by
    simp_rw [Demon.commonStepRun_eq_noiseRun]
    exact (measurable_noiseRun_joint _ (Demon.measurable_searchSample hc π hD n) (T + L)).comp
      ((hu.comp measurable_fst).prodMk measurable_snd)
  have htest := (Demon.measurableSet_geometryDensityFailure n N L T ρ M v V).preimage
    (measurable_snd : Measurable (Prod.snd : E × Demon.Record d → Demon.Record d))
  have h := congrArg (fun m : Measure (E × Demon.Record d) =>
      m (Prod.snd ⁻¹' Demon.geometryDensityFailure n N L T ρ M v V))
    (hProcess.demon_sample_mixture_record_law hc hd ν π hD start n σ hu hσ (T + L))
  rw [Measure.map_apply hR htest,
    Measure.map_apply (Demon.measurable_observation hc π hD start (n + (T + L))) htest] at h
  exact h

theorem UnitPoissonCountLaw.demon_geometric_windows_le_density_failures
    {d : ℕ} {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E₁] [MeasurableSpace E₂]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (ν₁ : Measure E₁) [IsProbabilityMeasure ν₁] (ν₂ : Measure E₂) [IsProbabilityMeasure ν₂]
    {D₁ D₂ : Set (Space d)}
    (π₁ : Demon.Policy d D₁ E₁) (hD₁ : MeasurableSet D₁) (start₁ : Space d) (n₁ : ℕ)
    (π₂ : Demon.Policy d D₂ E₂) (hD₂ : MeasurableSet D₂) (start₂ : Space d) (n₂ N L T : ℕ)
    (ρ M : ℝ) (v V : ℝ≥0∞)
    (σ : Measure ((E₁ × Demon.Record d) × (E₂ × Demon.Record d))) [IsProbabilityMeasure σ]
    (hσ₁ : σ.map Prod.fst = (ν₁.prod μ).map (Demon.observation config π₁ start₁ n₁))
    (hσ₂ : σ.map Prod.snd = (ν₂.prod μ).map (Demon.observation config π₂ start₂ n₂)) :
    (σ.prod (Measure.infinitePi (fun _ : ℕ => μ))) {p | ¬ HasGoodWindows
      (Demon.pairConcentrationGood config π₁ n₁ π₂ n₂ N ρ M v V) L T p} ≤
      (ν₁.prod μ) {p | (Demon.observation config π₁ start₁ (n₁ + (T + L)) p).2 ∈
        Demon.geometryDensityFailure n₁ N L T ρ M v V} +
      (ν₂.prod μ) {p | (Demon.observation config π₂ start₂ (n₂ + (T + L)) p).2 ∈
        Demon.geometryDensityFailure n₂ N L T ρ M v V} := by
  apply (measure_mono (Demon.pairConcentration_missing_windows_subset config π₁ n₁ π₂ n₂
    N L T ρ M v V)).trans
  apply (measure_union_le _ _).trans
  exact (add_le_add
    (hProcess.demon_sample_geometry_density_law hc hd ν₁ π₁ hD₁ start₁ n₁ N L T ρ M v V
      σ measurable_fst hσ₁).le
    (hProcess.demon_sample_geometry_density_law hc hd ν₂ π₂ hD₂ start₂ n₂ N L T ρ M v V
      σ measurable_snd hσ₂).le)

theorem UnitPoissonCountLaw.demon_prefix_error_le_original_density
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 8 ≤ d)
    {T₀ C : ℝ} (hH1 : H1 (poissonGreedyLaw μ config) T₀ C)
    (start : Space d) (n T L K : ℕ) {N : ℕ} {ρ η M J : ℝ} {v V : ℝ≥0∞}
    (hN : 0 < N) (hNT : N ≤ T) (hT : (T : ℝ) < T₀)
    (hρ : 0 < ρ) (hη : 0 < η) (hM : 0 ≤ M) (hJ : 0 ≤ J) (a : ℝ)
    (hscale : 3 * Real.sqrt d ≤ (N : ℝ) ^ (1 / 2 - 4 * (1 / (100 * (d : ℝ))))) :
    Demon.cleanerPrefixCoupling μ config univ start n
      (prefixDiscrepancy n (n + T) (fun _ => 2 * J * (K + 1) * (L + 1))) ≤
      (2 * Demon.concentrationHistoryError d N ρ η C M v V) ^ K +
        (((Measure.dirac ()).prod μ)
          {p | (Demon.observation config (Demon.stay univ Unit) start (n + (T + L)) p).2 ∈
            Demon.geometryDensityFailure n N L T ρ M v V} +
          ((Measure.dirac ()).prod μ)
          {p | (Demon.observation config (Demon.stay univ Unit) 0 (T + L) p).2 ∈
            Demon.geometryDensityFailure 0 N L T ρ M v V}) +
        (poissonGreedyLaw μ config start (freshVolumeDeficit n T J a) +
          poissonGreedyLaw μ config 0 (freshVolumeDeficit 0 T J a) +
          2 * (T : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-a))) := by
  let σ := Demon.cleanerSavedPairLaw μ config univ start n
  have : IsProbabilityMeasure σ :=
    Demon.cleanerSavedPairLaw_probability μ hc MeasurableSet.univ start n
  have hσ₂ : σ.map Prod.snd = ((Measure.dirac ()).prod μ).map
      (Demon.observation config (Demon.stay univ Unit) 0 0) := by
    calc
      _ = σ.map (fun _ => Demon.initialObservation () (0 : Space d)) :=
        Measure.map_congr (Demon.cleanerSavedPairLaw_snd_ae μ hc MeasurableSet.univ start n)
      _ = _ := by
        have ho : Demon.observation config (Demon.stay univ Unit) 0 0 =
            fun _ : Unit × Ω => Demon.initialObservation () (0 : Space d) := by
          funext p
          rw [Demon.observation_zero]
        rw [ho]
        simp only [Measure.map_const, measure_univ, one_smul]
  have hwin := hProcess.demon_geometric_windows_le_density_failures hc (by omega)
    (Measure.dirac ()) (Measure.dirac ())
    (Demon.stay univ Unit) MeasurableSet.univ start n
    (Demon.stay univ Unit) MeasurableSet.univ 0 0 N L T ρ M v V σ
    (Demon.cleanerSavedPairLaw_fst μ hc MeasurableSet.univ start n) hσ₂
  simp only [Nat.zero_add] at hwin
  exact (hProcess.demon_prefix_error_le_geometric_windows hc hd hH1 start n T L K
    hN hNT hT hρ hη hM hJ a hscale).trans
    (add_le_add (add_le_add le_rfl hwin) le_rfl)

end Capacity
