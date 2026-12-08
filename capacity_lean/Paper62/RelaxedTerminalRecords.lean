import Paper62.RelaxedRecordWindows
import Paper62.RelaxedPairAttempts

/-! Both exceptional events for the coupled pair are controlled by ordinary
window failures, with each marginal evaluated on its original Poisson law. -/
noncomputable section
open MeasureTheory Metric Set Filter ProbabilityTheory
open scoped Classical ENNReal
namespace Capacity.Paper62
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

def failedRecordWindows (n T L : ℕ) (b s₀ δ : ℝ) : Set (Demon.Record d) :=
  {r | ∃ u ≤ T, ¬ recordRelaxationWindow r b s₀ δ (n+u) L}

theorem measurableSet_failedRecordWindows (n T L : ℕ) (b s₀ δ : ℝ) :
    MeasurableSet (failedRecordWindows (d:=d) n T L b s₀ δ) := by
  simp only [failedRecordWindows,ofPred_exists,ofPred_and]
  exact MeasurableSet.iUnion fun u => (MeasurableSet.const _).inter
    (measurableSet_recordRelaxationWindow b s₀ δ (n+u) L).compl

theorem terminal_record_window_failure {μ : Measure Ω} [IsProbabilityMeasure μ] {cfg : Ω → Configuration d}
    (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg) (hd : 0 < d)
    {A : Type*} [MeasurableSpace A] (σ : Measure A) [IsProbabilityMeasure σ]
    {f : A → Unit × Demon.Record d} (hf : Measurable f) (x : Space d) (n T L : ℕ) (b s₀ δ : ℝ)
    (initial : σ.map f = ((Measure.dirac ()).prod μ).map (Demon.observation cfg (Demon.stay univ Unit) x n)) :
    let π := Demon.stay (univ : Set (Space d)) Unit
    (σ.prod (Measure.infinitePi (fun _ : ℕ => μ))) {p |
      (Demon.commonStepRun π n (f p.1) (fun j => cfg (p.2 j)) (T+L)).2 ∈ failedRecordWindows n T L b s₀ δ} ≤
      μ {z | ∃ u ≤ n+T, ¬ freeRelaxationWindow (greedyPath (cfg z).1 x) b s₀ δ u L} := by
  intro π
  let B := failedRecordWindows (d:=d) n T L b s₀ δ
  have test := (measurableSet_failedRecordWindows (d:=d) n T L b s₀ δ).preimage
    (measurable_snd : Measurable (Prod.snd : Unit × Demon.Record d → Demon.Record d))
  have mapRun : Measurable (fun p : A × (ℕ → Ω) =>
      Demon.commonStepRun π n (f p.1) (fun j => cfg (p.2 j)) (T+L)) := by
    simp_rw [Demon.commonStepRun_eq_noiseRun]
    exact (measurable_noiseRun_joint _ (Demon.measurable_searchSample hc π MeasurableSet.univ n) (T+L)).comp
      ((hf.comp measurable_fst).prodMk measurable_snd)
  have law := congrArg (fun m : Measure (Unit × Demon.Record d) => m (Prod.snd ⁻¹' B))
    (hp.demon_sample_mixture_record_law hc hd (Measure.dirac ()) π MeasurableSet.univ x n σ hf initial (T+L))
  have obs := Demon.measurable_observation hc π MeasurableSet.univ x (n+(T+L))
  rw [Measure.map_apply mapRun test, Measure.map_apply obs test, Measure.dirac_prod,
    Measure.map_apply measurable_prodMk_left (test.preimage obs)] at law
  apply law.le.trans (measure_mono_ae ?_)
  filter_upwards [hp.ae_infinite hd] with z hi
  change Demon.observed (n+(T+L)) (Demon.record (cfg z).1 π () x (n+(T+L))) ∈ B → _
  rintro ⟨u,hu,fail⟩
  exact ⟨n+u,by omega,fun good => fail (record_window_of_original (cfg z).2 hi x _ _ _ (by omega) b s₀ δ good)⟩

omit [MeasurableSpace Ω] in
private theorem sample_from_terminal {cfg : Ω → Configuration d} (n : ℕ)
    (o : Unit × Demon.Record d) (ω : ℕ → Ω) {k H : ℕ} (hk : k ≤ H) :
    let π := Demon.stay (univ : Set (Space d)) Unit
    Demon.samplePath cfg π n o ω k = (Demon.commonStepRun π n o (fun j => cfg (ω j)) H).2.2 (n+k) := by
  intro π
  have recs := Demon.coherent_records_observed n (fun j => (Demon.commonStepRun π n o (fun t => cfg (ω t)) j).2)
    (Demon.commonStepRun_coherent π n o _) hk
  simpa only [Demon.samplePath,Demon.observed_endpoint] using (congrArg (fun r : Demon.Record d => r.2 (n+k)) recs).symm

omit [MeasurableSpace Ω] in
theorem paired_windows_of_terminal (cfg : Ω → Configuration d) (n m T L : ℕ) (hL : 0 < L) (b s₀ δ : ℝ)
    (p : Demon.PairSample d Unit Unit Ω) :
    let π := Demon.stay (univ : Set (Space d)) Unit
    let Q := fun j => cfg (p.2 j)
    (Demon.commonStepRun π n p.1.1 Q (T+L)).2 ∉ failedRecordWindows n T L b s₀ δ →
    (Demon.commonStepRun π m p.1.2 Q (T+L)).2 ∉ failedRecordWindows m T L b s₀ δ →
    HasGoodWindows (pairedRelaxedTime cfg n m s₀) L T p ∧
      Demon.pairJumpBound cfg π n π m T (4*max s₀ (⌈b^δ⌉₊:ℝ)) p := by
  intro π Q h₁ h₂
  have left (s : ℕ) (hs : s ≤ T) : recordRelaxationWindow
      (Demon.commonStepRun π n p.1.1 Q (T+L)).2 b s₀ δ (n+s) L := by
    by_contra bad; exact h₁ ⟨s,hs,bad⟩
  have right (s : ℕ) (hs : s ≤ T) : recordRelaxationWindow
      (Demon.commonStepRun π m p.1.2 Q (T+L)).2 b s₀ δ (m+s) L := by
    by_contra bad; exact h₂ ⟨s,hs,bad⟩
  constructor
  · intro s hs
    obtain ⟨j,hj,hr,hv⟩ := common_relaxed_landing hL (left s hs) (right s hs)
    let t := s+j+1
    have le : t ≤ T+L := by dsimp [t]; omega
    refine ⟨t,by dsimp [t]; omega,by dsimp [t]; omega,?_⟩
    unfold pairedRelaxedTime
    simp only [mem_ofPred_eq,Demon.pairSearchRun_eq]
    have coherent (a : ℕ) (o : Unit × Demon.Record d) :=
      relaxedFreeRecord_of_observed_eq le_rfl (Demon.coherent_records_observed a
        (fun k => (Demon.commonStepRun π a o Q k).2) (Demon.commonStepRun_coherent π a o Q) le) s₀
    exact ⟨(coherent n p.1.1).mp (by simpa only [t,Nat.add_assoc] using hr),
      (coherent m p.1.2).mp (by simpa only [t,Nat.add_assoc] using hv)⟩
  · intro k hk
    have h (a : ℕ) (o : Unit × Demon.Record d) (window :
        recordRelaxationWindow (Demon.commonStepRun π a o Q (T+L)).2 b s₀ δ (a+k) L) :
        dist (Demon.samplePath cfg π a o p.2 k) (Demon.samplePath cfg π a o p.2 (k+1)) ≤
          4*max s₀ (⌈b^δ⌉₊:ℝ) := by
      rw [sample_from_terminal a o p.2 (H:=T+L) (by omega),sample_from_terminal a o p.2 (H:=T+L) (by omega)]
      simpa only [Nat.add_zero,Nat.add_assoc] using window.1 0 hL
    exact ⟨h n p.1.1 (left k hk.le),h m p.1.2 (right k hk.le)⟩

end Capacity.Paper62
