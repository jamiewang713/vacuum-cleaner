import Capacity.AdaptiveWindowSelection
import Capacity.CountablePoissonSelection

/-! A jump estimate at a non-heavy ball of the actual random greedy history, derived from the
original Poisson laws. The measurable branch selection and its erasure invariance are
proved in AdaptiveWindowSelection. No conditional freshness premise is introduced. -/

noncomputable section

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology

namespace Capacity

theorem UnitPoissonCountLaw.configuration_event_nullMeasurable {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) {B : Set (Configuration d)}
    (hB : MeasurableSet B) : NullMeasurableSet {ω | config ω ∈ B} μ := by
  have hm : @MeasurableSet Ω
      (inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω μ))) {ω | config ω ∈ B} :=
    hB.preimage hProcess.configuration_measurable_completion
  exact hm

theorem UnitPoissonCountLaw.void_inter_of_erase_iff {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (F : PoissonWindow d) (B : Set (Configuration d)) (hB : MeasurableSet B)
    (herase : ∀ q : Configuration d, q.1.Infinite →
      (q ∈ B ↔ restrictConfiguration F.1ᶜ q ∈ B)) :
    μ ({ω | Disjoint (config ω).1 F.1} ∩ {ω | config ω ∈ B}) =
      ENNReal.ofReal (Real.exp (-(volume F.1).toReal)) * μ {ω | config ω ∈ B} := by
  have heq : {ω | config ω ∈ B} =ᵐ[μ]
      {ω | restrictConfiguration F.1ᶜ (config ω) ∈ B} := by
    filter_upwards [hProcess.ae_infinite hd] with ω hinfinite
    exact propext (herase (config ω) hinfinite)
  have hinter : (fun ω => Disjoint (config ω).1 F.1 ∧ config ω ∈ B) =ᵐ[μ]
      (fun ω => Disjoint (config ω).1 F.1 ∧ restrictConfiguration F.1ᶜ (config ω) ∈ B) := by
    filter_upwards [heq] with ω hω
    exact congrArg (fun p : Prop => Disjoint (config ω).1 F.1 ∧ p) hω
  exact (measure_congr hinter).trans
    ((hProcess.void_inter_exterior_configuration F B hB).trans
      (congrArg (fun m : ℝ≥0∞ => ENNReal.ofReal (Real.exp (-(volume F.1).toReal)) * m)
        (measure_congr heq).symm))

theorem UnitPoissonCountLaw.void_inter_freshWindowBranch {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (start : Space d) (n : ℕ) (ρ v : ℝ) (s : FreshWindowIndex d) :
    μ ({ω | Disjoint (config ω).1 (freshCandidateWindow s).1} ∩
      {ω | config ω ∈ freshWindowBranch start n ρ v s}) =
      ENNReal.ofReal (Real.exp (-(volume (freshCandidateWindow s).1).toReal)) *
        μ {ω | config ω ∈ freshWindowBranch start n ρ v s} :=
  hProcess.void_inter_of_erase_iff hd (freshCandidateWindow s)
    (freshWindowBranch start n ρ v s) (freshWindowBranch_measurable start n ρ v s)
    (freshWindowBranch_erase_iff start n ρ v s)

theorem UnitPoissonCountLaw.selected_freshWindow_void_le {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (start : Space d) (n : ℕ) (ρ v : ℝ) :
    μ (⋃ s : FreshWindowIndex d,
      {ω | Disjoint (config ω).1 (freshCandidateWindow s).1} ∩
        {ω | config ω ∈ freshWindowBranch start n ρ v s}) ≤
      ENNReal.ofReal (Real.exp (-v)) := by
  let := hProcess.isProbabilityMeasure
  let B : FreshWindowIndex d → Set Ω := fun s =>
    {ω | config ω ∈ freshWindowBranch start n ρ v s}
  have hm (s) : NullMeasurableSet (B s) μ :=
    hProcess.configuration_event_nullMeasurable (freshWindowBranch_measurable start n ρ v s)
  have hdj : Pairwise (fun s t => Disjoint (B s) (B t)) := by
    intro s t hst
    exact (freshWindowBranch_pairwise_disjoint start n ρ v hst).preimage config
  have hmass : (∑' s, μ (B s)) ≤ 1 := by
    simpa using tsum_measure_le_measure_univ hm
      (fun _ _ hst => (hdj hst).aedisjoint (μ := μ))
  have hterm (s : FreshWindowIndex d) :
      ENNReal.ofReal (Real.exp (-(volume (freshCandidateWindow s).1).toReal)) * μ (B s) ≤
        ENNReal.ofReal (Real.exp (-v)) * μ (B s) := by
    by_cases hsize : v < (volume (freshCandidateWindow s).1).toReal
    · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (Real.exp_le_exp.mpr (neg_le_neg hsize.le))) _
    · have hzero : B s = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        (fun ω hω => hsize hω.1.1)
      simp only [hzero, measure_empty, mul_zero, le_refl]
  calc
    _ ≤ ∑' s, μ ({ω | Disjoint (config ω).1 (freshCandidateWindow s).1} ∩ B s) :=
      measure_iUnion_le _
    _ = ∑' s, ENNReal.ofReal (Real.exp (-(volume (freshCandidateWindow s).1).toReal)) * μ (B s) := by
      apply tsum_congr
      intro s
      exact hProcess.void_inter_freshWindowBranch hd start n ρ v s
    _ ≤ ∑' s, ENNReal.ofReal (Real.exp (-v)) * μ (B s) := ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (Real.exp (-v)) * ∑' s, μ (B s) := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (Real.exp (-v)) * 1 := mul_le_mul_right hmass _
    _ = _ := mul_one _

def adaptiveNonheavyLongJump {d : ℕ} {Ω : Type*} (config : Ω → Configuration d)
    (start : Space d) (n : ℕ) (ρ : ℝ) : Set Ω :=
  {ω | ¬ HeavyIn (inductionHeavyThreshold d) (sweptHistory (config ω).1 start n)
      (greedyPath (config ω).1 start n) ρ ∧
    ρ ≤ dist (greedyPath (config ω).1 start n) (greedyPath (config ω).1 start (n + 1))}

/-- The target event is bounded by a null-measurable countable window cover, so this upper
bound is valid as an outer-measure bound without a measurability premise on relaxation. -/
theorem UnitPoissonCountLaw.adaptive_nonheavy_jump_bound_strict {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (start : Space d) (n : ℕ) {ρ v : ℝ}
    (hρ : inductionMinRadius d ≤ ρ) (hv0 : 0 ≤ v)
    (hv : v < (volume (ball (0 : Space d) ρ)).toReal / 2) :
    μ (adaptiveNonheavyLongJump config start n ρ) ≤ ENNReal.ofReal (Real.exp (-v)) := by
  have hρpos : 0 < ρ :=
    (lt_trans (Real.sqrt_pos.mpr (by exact_mod_cast hd))
      (sqrt_dim_lt_inductionMinRadius hd)).trans_le hρ
  have hsub : adaptiveNonheavyLongJump config start n ρ ≤ᵐ[μ]
      ⋃ s : FreshWindowIndex d,
        {ω | Disjoint (config ω).1 (freshCandidateWindow s).1} ∩
          {ω | config ω ∈ freshWindowBranch start n ρ v s} := by
    filter_upwards [hProcess.ae_infinite hd] with ω hinfinite
    intro hω
    obtain ⟨s, hs⟩ := exists_freshWindowBranch_of_nonheavy hd start n (config ω) hω.1 hρ hv0 hv
    exact mem_iUnion.mpr ⟨s,
      freshWindowEligible.long_step_void start n hρpos s (config ω) hinfinite hs.1 hω.2, hs⟩
  exact (measure_mono_ae hsub).trans (hProcess.selected_freshWindow_void_le hd start n ρ v)

/-- The actual history gives the half-ball exponential bound. Thickened non-heaviness
is required only in the single tested ball, independently of H2's lower radius convention. -/
theorem UnitPoissonCountLaw.adaptive_nonheavy_jump_bound {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (start : Space d) (n : ℕ) {ρ : ℝ}
    (hρ : inductionMinRadius d ≤ ρ) :
    μ (adaptiveNonheavyLongJump config start n ρ) ≤
      ENNReal.ofReal (Real.exp (-(volume (ball (0 : Space d) ρ)).toReal / 2)) := by
  let a := (volume (ball (0 : Space d) ρ)).toReal / 2
  have ha : 0 < a := by
    have h4 := ENNReal.toReal_mono (measure_ball_lt_top.ne :
      volume (ball (0 : Space d) ρ) ≠ ∞) (four_le_volume_tested_ball hd 0 hρ)
    norm_num at h4
    dsimp [a]
    linarith
  have hlim : Tendsto (fun v : ℝ => ENNReal.ofReal (Real.exp (-v))) (𝓝[<] a)
      (𝓝 (ENNReal.ofReal (Real.exp (-a)))) := by
    have hc : Continuous (fun v : ℝ => ENNReal.ofReal (Real.exp (-v))) :=
      ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hbound : ∀ᶠ v : ℝ in 𝓝[<] a,
      μ (adaptiveNonheavyLongJump config start n ρ) ≤ ENNReal.ofReal (Real.exp (-v)) := by
    filter_upwards [nhdsWithin_le_nhds (eventually_ge_nhds ha), self_mem_nhdsWithin] with v hv0 hva
    exact hProcess.adaptive_nonheavy_jump_bound_strict hd start n hρ hv0 hva
  have h := ge_of_tendsto hlim hbound
  simpa only [a, neg_div] using h

theorem UnitPoissonCountLaw.selected_freshWindow_void_le_inter_prefix
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (hd : 0 < d) (start : Space d) (n : ℕ) (ρ v : ℝ)
    {P : Set (Path d)} (hP : MeasurableSet P) :
    μ (⋃ s : FreshWindowIndex d,
      {ω | Disjoint (config ω).1 (freshCandidateWindow s).1} ∩
        {ω | config ω ∈ freshWindowBranch start n ρ v s ∧
          greedyPrefix start n (config ω) ∈ P}) ≤
      ENNReal.ofReal (Real.exp (-v)) * μ {ω | greedyPrefix start n (config ω) ∈ P} := by
  let B : FreshWindowIndex d → Set (Configuration d) := fun s =>
    freshWindowBranch start n ρ v s ∩ (greedyPrefix start n) ⁻¹' P
  have hm (s) : MeasurableSet (B s) :=
    (freshWindowBranch_measurable start n ρ v s).inter
      (hP.preimage (measurable_greedyPrefix start n))
  have hdj : Pairwise (fun s t => Disjoint (B s) (B t)) := by
    intro s t hst
    exact (freshWindowBranch_pairwise_disjoint start n ρ v hst).mono
      inter_subset_left inter_subset_left
  have hmass : (∑' s, μ {ω | config ω ∈ B s}) ≤
      μ {ω | greedyPrefix start n (config ω) ∈ P} := by
    change (∑' s, μ (config ⁻¹' B s)) ≤ _
    rw [← measure_iUnion₀
      (fun s t hst => ((hdj hst).preimage config).aedisjoint (μ := μ))
      (fun s => hProcess.configuration_event_nullMeasurable (hm s))]
    apply measure_mono
    intro ω hω
    obtain ⟨s, hs⟩ := mem_iUnion.mp hω
    exact hs.2
  have hterm (s : FreshWindowIndex d) :
      ENNReal.ofReal (Real.exp (-(volume (freshCandidateWindow s).1).toReal)) *
        μ {ω | config ω ∈ B s} ≤
      ENNReal.ofReal (Real.exp (-v)) * μ {ω | config ω ∈ B s} := by
    by_cases hsize : v < (volume (freshCandidateWindow s).1).toReal
    · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (Real.exp_le_exp.mpr (neg_le_neg hsize.le))) _
    · have hzero : {ω | config ω ∈ B s} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        (fun ω hω => hsize hω.1.1.1)
      simp only [hzero, measure_empty, mul_zero, le_refl]
  calc
    _ ≤ ∑' s, μ ({ω | Disjoint (config ω).1 (freshCandidateWindow s).1} ∩
        {ω | config ω ∈ B s}) := measure_iUnion_le _
    _ = ∑' s, ENNReal.ofReal (Real.exp (-(volume (freshCandidateWindow s).1).toReal)) *
        μ {ω | config ω ∈ B s} := by
      apply tsum_congr
      intro s
      exact hProcess.void_inter_of_erase_iff hd (freshCandidateWindow s) (B s) (hm s)
        (freshWindowBranch_inter_prefix_erase_iff start n ρ v s P)
    _ ≤ ∑' s, ENNReal.ofReal (Real.exp (-v)) * μ {ω | config ω ∈ B s} :=
      ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (Real.exp (-v)) * ∑' s, μ {ω | config ω ∈ B s} := ENNReal.tsum_mul_left
    _ ≤ _ := mul_le_mul_right hmass _

theorem UnitPoissonCountLaw.adaptive_nonheavy_jump_inter_prefix_bound_strict
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (hd : 0 < d) (start : Space d) (n : ℕ) {ρ v : ℝ}
    (hρ : inductionMinRadius d ≤ ρ) (hv0 : 0 ≤ v)
    (hv : v < (volume (ball (0 : Space d) ρ)).toReal / 2)
    {P : Set (Path d)} (hP : MeasurableSet P) :
    μ (adaptiveNonheavyLongJump config start n ρ ∩
      {ω | greedyPrefix start n (config ω) ∈ P}) ≤
      ENNReal.ofReal (Real.exp (-v)) * μ {ω | greedyPrefix start n (config ω) ∈ P} := by
  have hρpos : 0 < ρ :=
    (lt_trans (Real.sqrt_pos.mpr (by exact_mod_cast hd))
      (sqrt_dim_lt_inductionMinRadius hd)).trans_le hρ
  have hsub : (fun ω => ω ∈ adaptiveNonheavyLongJump config start n ρ ∧
      greedyPrefix start n (config ω) ∈ P) ≤ᵐ[μ]
      ⋃ s : FreshWindowIndex d,
        {ω | Disjoint (config ω).1 (freshCandidateWindow s).1} ∩
          {ω | config ω ∈ freshWindowBranch start n ρ v s ∧
            greedyPrefix start n (config ω) ∈ P} := by
    filter_upwards [hProcess.ae_infinite hd] with ω hinfinite
    rintro ⟨hω, hωP⟩
    obtain ⟨s, hs⟩ := exists_freshWindowBranch_of_nonheavy hd start n (config ω) hω.1 hρ hv0 hv
    exact mem_iUnion.mpr ⟨s,
      freshWindowEligible.long_step_void start n hρpos s (config ω) hinfinite hs.1 hω.2,
      hs, hωP⟩
  exact (measure_mono_ae hsub).trans
    (hProcess.selected_freshWindow_void_le_inter_prefix hd start n ρ v hP)

/-- The conditional jump estimate in integral form: every measurable observation of
the revealed prefix can be inserted, with its probability as the multiplier. -/
theorem UnitPoissonCountLaw.adaptive_nonheavy_jump_inter_prefix_bound
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (hd : 0 < d) (start : Space d) (n : ℕ) {ρ : ℝ}
    (hρ : inductionMinRadius d ≤ ρ)
    {P : Set (Path d)} (hP : MeasurableSet P) :
    μ (adaptiveNonheavyLongJump config start n ρ ∩
      {ω | greedyPrefix start n (config ω) ∈ P}) ≤
      ENNReal.ofReal (Real.exp (-(volume (ball (0 : Space d) ρ)).toReal / 2)) *
        μ {ω | greedyPrefix start n (config ω) ∈ P} := by
  let := hProcess.isProbabilityMeasure
  let a := (volume (ball (0 : Space d) ρ)).toReal / 2
  let m := μ {ω | greedyPrefix start n (config ω) ∈ P}
  have hm : m ≠ ∞ := measure_ne_top μ _
  have ha : 0 < a := by
    have h4 := ENNReal.toReal_mono (measure_ball_lt_top.ne :
      volume (ball (0 : Space d) ρ) ≠ ∞) (four_le_volume_tested_ball hd 0 hρ)
    norm_num at h4
    dsimp [a]
    linarith
  have hlim : Tendsto (fun v : ℝ => ENNReal.ofReal (Real.exp (-v)) * m) (𝓝[<] a)
      (𝓝 (ENNReal.ofReal (Real.exp (-a)) * m)) := by
    have hc : Continuous (fun v : ℝ => ENNReal.ofReal (Real.exp (-v))) :=
      ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)
    exact ((ENNReal.continuous_mul_const hm).comp hc).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hbound : ∀ᶠ v : ℝ in 𝓝[<] a,
      μ (adaptiveNonheavyLongJump config start n ρ ∩
        {ω | greedyPrefix start n (config ω) ∈ P}) ≤ ENNReal.ofReal (Real.exp (-v)) * m := by
    filter_upwards [nhdsWithin_le_nhds (eventually_ge_nhds ha), self_mem_nhdsWithin] with v hv0 hva
    exact hProcess.adaptive_nonheavy_jump_inter_prefix_bound_strict hd start n hρ hv0 hva hP
  have h := ge_of_tendsto hlim hbound
  simpa only [a, m, neg_div] using h

/-- Information in the path coordinates through n. No future coordinate is included. -/
abbrev greedyPrefixInformation {d : ℕ} {Ω : Type*} (config : Ω → Configuration d)
    (start : Space d) (n : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω => greedyPrefix start n (config ω)) inferInstance

theorem UnitPoissonCountLaw.prefix_event_nullMeasurable {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (start : Space d) (n : ℕ)
    {E : Set Ω} (hE : MeasurableSet[greedyPrefixInformation config start n] E) :
    NullMeasurableSet E μ := by
  obtain ⟨P, hP, hpre⟩ := MeasurableSpace.measurableSet_comap.mp hE
  rw [← hpre]
  exact hProcess.configuration_event_nullMeasurable
    (hP.preimage (measurable_greedyPrefix start n))

theorem UnitPoissonCountLaw.adaptive_nonheavy_jump_inter_event_bound
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (hd : 0 < d) (start : Space d) (n : ℕ) {ρ : ℝ}
    (hρ : inductionMinRadius d ≤ ρ) {E : Set Ω}
    (hE : MeasurableSet[greedyPrefixInformation config start n] E) :
    μ (adaptiveNonheavyLongJump config start n ρ ∩ E) ≤
      ENNReal.ofReal (Real.exp (-(volume (ball (0 : Space d) ρ)).toReal / 2)) * μ E := by
  obtain ⟨P, hP, hpre⟩ := MeasurableSpace.measurableSet_comap.mp hE
  rw [← hpre]
  exact hProcess.adaptive_nonheavy_jump_inter_prefix_bound hd start n hρ hP

/-- A time selected from the revealed prefix has the same tail bound, without a
factor for the number of possible times. Infinite times contribute no jump event.
The fibre condition is the discrete stopping-time information requirement. -/
theorem UnitPoissonCountLaw.adaptive_nonheavy_jump_at_selected_time
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (hd : 0 < d) (start : Space d) (τ : Ω → ℕ∞)
    (hτ : ∀ n : ℕ, MeasurableSet[greedyPrefixInformation config start n]
      {ω | τ ω = (n : ℕ∞)}) {ρ : ℝ} (hρ : inductionMinRadius d ≤ ρ) :
    μ {ω | ∃ n : ℕ, τ ω = (n : ℕ∞) ∧ ω ∈ adaptiveNonheavyLongJump config start n ρ} ≤
      ENNReal.ofReal (Real.exp (-(volume (ball (0 : Space d) ρ)).toReal / 2)) := by
  let := hProcess.isProbabilityMeasure
  have hmass : (∑' n : ℕ, μ {ω | τ ω = (n : ℕ∞)}) ≤ 1 := by
    have hdj : Pairwise (fun n m : ℕ =>
        Disjoint {ω | τ ω = (n : ℕ∞)} {ω | τ ω = (m : ℕ∞)}) := by
      intro n m hnm
      apply Set.disjoint_left.mpr
      intro ω hn hm
      apply hnm
      exact_mod_cast hn.symm.trans hm
    simpa using tsum_measure_le_measure_univ
      (fun n => hProcess.prefix_event_nullMeasurable start n (hτ n))
      (fun _ _ hnm => (hdj hnm).aedisjoint (μ := μ))
  have heq : {ω | ∃ n : ℕ, τ ω = (n : ℕ∞) ∧
      ω ∈ adaptiveNonheavyLongJump config start n ρ} =
      ⋃ n : ℕ, adaptiveNonheavyLongJump config start n ρ ∩ {ω | τ ω = (n : ℕ∞)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, and_comm]
  rw [heq]
  calc
    _ ≤ ∑' n : ℕ, μ (adaptiveNonheavyLongJump config start n ρ ∩
        {ω | τ ω = (n : ℕ∞)}) := measure_iUnion_le _
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(volume (ball (0 : Space d) ρ)).toReal / 2)) *
        μ {ω | τ ω = (n : ℕ∞)} := ENNReal.tsum_le_tsum
      (fun n => hProcess.adaptive_nonheavy_jump_inter_event_bound hd start n hρ (hτ n))
    _ = ENNReal.ofReal (Real.exp (-(volume (ball (0 : Space d) ρ)).toReal / 2)) *
        ∑' n : ℕ, μ {ω | τ ω = (n : ℕ∞)} := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (Real.exp (-(volume (ball (0 : Space d) ρ)).toReal / 2)) * 1 :=
      mul_le_mul_right hmass _
    _ = _ := mul_one _

theorem UnitPoissonCountLaw.adaptive_nonheavy_jump_before_bound
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (hd : 0 < d) (start : Space d) (N : ℕ) {ρ : ℝ}
    (hρ : inductionMinRadius d ≤ ρ) :
    μ (⋃ n ∈ Finset.range N, adaptiveNonheavyLongJump config start n ρ) ≤
      (N : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(volume (ball (0 : Space d) ρ)).toReal / 2)) := by
  calc
    _ ≤ ∑ n ∈ Finset.range N, μ (adaptiveNonheavyLongJump config start n ρ) :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ _n ∈ Finset.range N,
        ENNReal.ofReal (Real.exp (-(volume (ball (0 : Space d) ρ)).toReal / 2)) :=
      Finset.sum_le_sum (fun n _ => hProcess.adaptive_nonheavy_jump_bound hd start n hρ)
    _ = _ := by simp [nsmul_eq_mul]

/-- H2 may use any lower cutoff: only the one tested radius and the retained
thickened non-heaviness at that radius enter this consequence. -/
theorem UnitPoissonCountLaw.adaptive_relaxedFrom_jump_bound
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (hd : 0 < d) (start : Space d) (n : ℕ) {lower upper ρ : ℝ}
    (hρ : inductionMinRadius d ≤ ρ) (hlo : lower ≤ ρ) (hhi : ρ ≤ upper) :
    μ {ω | ThickRelaxedFrom lower upper (sweptHistory (config ω).1 start n)
        (greedyPath (config ω).1 start n) ∧
      ρ ≤ dist (greedyPath (config ω).1 start n) (greedyPath (config ω).1 start (n + 1))} ≤
      ENNReal.ofReal (Real.exp (-(volume (ball (0 : Space d) ρ)).toReal / 2)) := by
  refine (measure_mono ?_).trans (hProcess.adaptive_nonheavy_jump_bound hd start n hρ)
  intro ω hω
  exact ⟨hω.1 ρ hlo hhi, hω.2⟩

end Capacity
