import Paper62.AnalyticReward
import Paper62.ProtectedHistoryReward

/-! Backward optimization on finite histories of the protected game.
The optimized value is defined using the actual Poisson query transition. -/

noncomputable section
open MeasureTheory Set Metric
open scoped NNReal Classical

namespace Capacity.Paper62

def analyticHistoryReward {d n : ℕ} (v : QueryHistory d n → ℝ) : Prop :=
  let := upgradeStandardBorel (QueryHistory d n)
  ∀ t : ℝ, AnalyticSet {h | t < v h}

theorem analyticHistoryReward.aemeasurable {d n : ℕ} {v : QueryHistory d n → ℝ} (mv : analyticHistoryReward v)
    (ρ : Measure (QueryHistory d n)) [IsFiniteMeasure ρ] : AEMeasurable v ρ := by
  let := upgradeStandardBorel (QueryHistory d n)
  exact aemeasurable_of_analytic_superlevels ρ mv

theorem Measurable.analyticHistoryReward {d n : ℕ} {v : QueryHistory d n → ℝ} (mv : Measurable v) :
    analyticHistoryReward v := by
  let := upgradeStandardBorel (QueryHistory d n)
  exact fun _ => (measurableSet_lt measurable_const mv).analyticSet

abbrev historyBellman {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (cfg : Ω → Configuration d)
    (D : Set (Space d)) (v : QueryHistory d (n+1) → ℝ) :=
  continuationValue (admissibleQueryAction D n) (nextQueryReward μ cfg D v)

variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d}
    {D : Set (Space d)} {v : QueryHistory d (n+1) → ℝ}

theorem nextQueryReward_analytic_superlevels (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg)
    (hD : IsOpen D) (mv : analyticHistoryReward v) (hv : ∀ h, v h ∈ Icc 0 1) :
    let := upgradeStandardBorel (QueryHistory d n)
    ∀ t : ℝ, AnalyticSet {p | t < nextQueryReward μ cfg D v p} := by
  let := upgradeStandardBorel (QueryHistory d n)
  let := upgradeStandardBorel (QueryHistory d (n+1))
  let := hp.isProbabilityMeasure
  let X := QueryHistory d n × (Space d × ℝ≥0)
  let T (p : X × Ω) : QueryHistory d (n+1) := Fin.snoc p.1.1 (queryRecord p.1.2.1 p.1.2.2
    (protectedSearch (unseenRegion D p.1.1) p.1.2.1 p.1.2.2 (cfg p.2)))
  have mT : Measurable T := ProtectedPolicy.measurable_snoc_history measurable_fst.fst
    (ProtectedQuery.measurable_record measurable_fst.snd.fst measurable_fst.snd.snd
    (measurable_protectedSearch (U := fun p : X × Ω => unseenRegion D p.1.1) (hc.comp measurable_snd)
      ((measurableSet_unseenRegion hD.measurableSet).preimage ((measurable_fst.fst.comp measurable_fst).prodMk measurable_snd))
      measurable_fst.snd.fst measurable_fst.snd.snd))
  exact analytic_transition_reward μ mT mv hv

private theorem nextQueryReward_analytic (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg)
    (hD : IsOpen D) (mv : analyticHistoryReward v) (hv : ∀ h, v h ∈ Icc 0 1) :
    let := upgradeStandardBorel (QueryHistory d n)
    ∀ t : ℝ, AnalyticSet {p | p ∈ admissibleQueryAction D n ∧ t < nextQueryReward μ cfg D v p} := by
  let := upgradeStandardBorel (QueryHistory d n)
  exact fun t => analytic_inter (measurableSet_admissibleQueryAction hD n).analyticSet
    (nextQueryReward_analytic_superlevels hp hc hD mv hv t)

theorem historyBellman_analytic (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg) (hD : IsOpen D)
    (he : Dᶜ.Nonempty) (mv : analyticHistoryReward v) (hv : ∀ h, v h ∈ Icc 0 1) :
    analyticHistoryReward (historyBellman μ cfg D v) := by
  let := hp.isProbabilityMeasure
  let := upgradeStandardBorel (QueryHistory d n)
  obtain ⟨e,he⟩ := he
  obtain ⟨a,_,ha⟩ := exists_fallback_action he n
  exact continuationValue_analytic_superlevel (fun p _ => (nextQueryReward_bounds μ cfg D hv p).2)
    (fun h => ⟨a h,ha h⟩) (nextQueryReward_analytic hp hc hD mv hv)

theorem historyBellman_bounds [IsProbabilityMeasure μ] (cfg : Ω → Configuration d) (he : Dᶜ.Nonempty)
    (hv : ∀ h, v h ∈ Icc 0 1) (h : QueryHistory d n) : historyBellman μ cfg D v h ∈ Icc 0 1 := by
  obtain ⟨e,he⟩ := he
  obtain ⟨a,_,ha⟩ := exists_fallback_action he n
  let S := (fun s => nextQueryReward μ cfg D v (h,s)) '' {s | (h,s) ∈ admissibleQueryAction D n}
  have bounded : ∀ r ∈ S, r ≤ 1 := by rintro _ ⟨s,_,rfl⟩; exact (nextQueryReward_bounds μ cfg D hv (h,s)).2
  have mem : nextQueryReward μ cfg D v (h,a h) ∈ S := ⟨a h,ha h,rfl⟩
  exact ⟨(nextQueryReward_bounds μ cfg D hv _).1.trans (le_csSup ⟨1,bounded⟩ mem),csSup_le ⟨_,mem⟩ bounded⟩

/-- A Borel action attaining the optimized numerical continuation
within ε for a prescribed law of histories. It is admissible everywhere. -/
theorem historyBellman_nearOptimal (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg)
    (hD : IsOpen D) (he : Dᶜ.Nonempty) (mv : analyticHistoryReward v) (hv : ∀ h, v h ∈ Icc 0 1)
    (ρ : Measure (QueryHistory d n)) [IsFiniteMeasure ρ] {ε : ℝ} (hε : 0 < ε) :
    ∃ a : QueryHistory d n → Space d × ℝ≥0, Measurable a ∧
      (∀ h, (h,a h) ∈ admissibleQueryAction D n) ∧ ∀ᵐ h ∂ρ,
        historyBellman μ cfg D v h < nextQueryReward μ cfg D v (h,a h) + ε := by
  let := hp.isProbabilityMeasure
  let := upgradeStandardBorel (QueryHistory d n)
  obtain ⟨e,he⟩ := he
  obtain ⟨a,ma,ha⟩ := exists_fallback_action he n
  exact measurable_nearOptimal_continuation ρ (measurableSet_admissibleQueryAction hD n)
    (fun p _ => (nextQueryReward_bounds μ cfg D hv p).2) (nextQueryReward_analytic hp hc hD mv hv) a ma ha hε

end Capacity.Paper62
