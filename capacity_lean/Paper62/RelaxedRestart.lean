import Paper62.RelaxedHistoryHit
import Paper62.FreeWindowMeasurability
import Paper62.CutOverlapGeometry
import Capacity.DemonSampledStopping
import Capacity.DemonInitialDensity

/-! Fresh suffix agreement and two-history trials on the common Poisson innovation stream. -/
noncomputable section
open MeasureTheory Metric Set Filter ProbabilityTheory
open scoped Classical ENNReal
namespace Capacity.Paper62
variable {d : ℕ}

def relaxedFreeRecord (r : Demon.Record d) (n : ℕ) (s₀ : ℝ) : Prop :=
  (∀ i < n, r.1 i = r.2 i) ∧ r.2 n ∉ openSearchHistory r.2 n ∧
  ∀ s, s₀ ≤ s → protectedMass univ (freeQuery r.2) n (ball (r.2 n) s) ≤ ENNReal.ofReal (s^6)

theorem measurableSet_relaxedFreeRecord (n : ℕ) (s₀ : ℝ) :
    MeasurableSet {r : Demon.Record d | relaxedFreeRecord r n s₀} := by
  have centers : MeasurableSet {r : Demon.Record d | ∀ i < n, r.1 i = r.2 i} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => measurableSet_eq_fun
      ((measurable_pi_apply i).comp measurable_fst) ((measurable_pi_apply i).comp measurable_snd)
  have out := ((measurableSet_openSearchHistory (d:=d) n).preimage
    (measurable_snd.prodMk ((measurable_pi_apply n).comp measurable_snd) :
      Measurable (fun r : Demon.Record d => (r.2,r.2 n)))).compl
  exact centers.inter (out.inter ((measurableSet_free_relaxed n s₀).preimage measurable_snd))

theorem relaxed_record_failure.{u} {h η : ℝ} (hh : 0 < h) (gap : 6*h < Real.log 1.02) (hη : 0 < η) :
    ∀ᶠ d : ℕ in atTop, ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → ∀ (r : Demon.Record d) (n M : ℕ), relaxedFreeRecord r n (Real.exp (h*d)) →
      (∀ j ∈ Finset.Ioc (d^100) M, poissonGreedyLaw μ cfg 0 {Y | ‖Y j‖ ≤ (j:ℝ)^(1/4:ℝ)} ≤ ENNReal.ofReal (((j:ℝ)^10)⁻¹)) →
      poissonGreedyLaw μ cfg 0 {Y | (r,Y) ∈ Demon.couplingFailureTest univ n M} ≤ ENNReal.ofReal η := by
  filter_upwards [relaxed_fresh_history_hit.{u} hh gap hη] with d run
  intro Ω _ μ cfg hp r n M ready prior
  rw [free_record_failure_probability hp r n M ready.1]
  exact run hp r.2 n (r.2 n) ready.2.1 ready.2.2 M prior

/-- Every position of the resumed walk agrees with the reference walk through
the chosen horizon, with probability at least seven eighths. -/
theorem relaxed_fresh_suffix_agreement.{u} {h : ℝ} (hh : 0 < h) (gap : 6*h < Real.log 1.02) :
    ∀ᶠ d : ℕ in atTop, ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {cfg : Ω → Configuration d}, UnitPoissonCountLaw μ cfg → Measurable cfg →
      ∀ (r : Demon.Record d) (n M : ℕ), relaxedFreeRecord r n (Real.exp (h*d)) →
      (∀ j ∈ Finset.Ioc (d^100) M, poissonGreedyLaw μ cfg 0 {Y | ‖Y j‖ ≤ (j:ℝ)^(1/4:ℝ)} ≤ ENNReal.ofReal (((j:ℝ)^10)⁻¹)) →
      let π := Demon.stay (univ : Set (Space d)) Unit
      (7/8 : ℝ≥0∞) ≤ (Measure.infinitePi (fun _ : ℕ => μ)) {ω | ∀ k ≤ M,
        Demon.samplePath cfg π n ((),r) ω k = Demon.samplePath cfg π 0 (Demon.initialObservation () (r.2 n)) ω k} := by
  filter_upwards [relaxed_record_failure.{u} hh gap (by norm_num : (0:ℝ)<1/8),eventually_ge_atTop 1] with d run hd
  intro Ω _ μ _ cfg hp hc r n M ready prior π
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let A := {ω | ∀ k ≤ M, Demon.samplePath cfg π n ((),r) ω k = Demon.samplePath cfg π 0 (Demon.initialObservation () (r.2 n)) ω k}
  have mA : MeasurableSet A := by
    simp only [A,ofPred_forall]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => measurableSet_eq_fun
      ((measurable_pi_apply k).comp (Demon.measurable_samplePath hc π MeasurableSet.univ n ((),r)))
      ((measurable_pi_apply k).comp (Demon.measurable_samplePath hc π MeasurableSet.univ 0 _))
  have bad := (hp.demon_sample_disagreement_le hc hd π MeasurableSet.univ n ((),r) M).trans (run hp r n M ready prior)
  have fail : P Aᶜ ≤ ENNReal.ofReal (1/8) := by
    apply (measure_mono ?_).trans bad
    intro ω hω
    change ¬ ∀ k ≤ M, _ at hω
    push Not at hω
    exact hω
  change _ ≤ P A
  rw [← compl_compl A,prob_compl_eq_one_sub mA.compl]
  apply le_trans _ (tsub_le_tsub_left fail 1)
  rw [← ENNReal.ofReal_one,← ENNReal.ofReal_sub 1 (by norm_num),show 1-1/8 = (7/8:ℝ) by norm_num,
    ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat]

/-- The two resumed walks may have different tips and different amounts of old
history. Both use the very same future proposals. -/
theorem relaxed_pair_restart.{u} {h : ℝ} (hh : 0 < h) (gap : 6*h < Real.log 1.02) :
    ∀ᶠ d : ℕ in atTop, ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {cfg : Ω → Configuration d}, UnitPoissonCountLaw μ cfg → Measurable cfg →
      ∀ (r s : Demon.Record d) (n m M : ℕ), relaxedFreeRecord r n (Real.exp (h*d)) → relaxedFreeRecord s m (Real.exp (h*d)) →
      (∀ j ∈ Finset.Ioc (d^100) M, poissonGreedyLaw μ cfg 0 {Y | ‖Y j‖ ≤ (j:ℝ)^(1/4:ℝ)} ≤ ENNReal.ofReal (((j:ℝ)^10)⁻¹)) →
      let π := Demon.stay (univ : Set (Space d)) Unit
      (Measure.infinitePi (fun _ : ℕ => μ)) {ω | ∃ k ≤ M,
        Demon.samplePath cfg π n ((),r) ω k - r.2 n ≠ Demon.samplePath cfg π m ((),s) ω k - s.2 m} ≤ 1/4 := by
  filter_upwards [relaxed_record_failure.{u} hh gap (by norm_num : (0:ℝ)<1/8),eventually_ge_atTop 1] with d run hd
  intro Ω _ μ _ cfg hp hc r s n m M hr hs prior π
  apply (hp.demon_sample_pair_disagreement_le hc hd π MeasurableSet.univ n ((),r) π MeasurableSet.univ m ((),s) M).trans
  apply (add_le_add (run hp r n M hr prior) (run hp s m M hs prior)).trans
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),show (1/8+1/8:ℝ)=1/4 by norm_num,
    ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_one,ENNReal.ofReal_ofNat]

end Capacity.Paper62
