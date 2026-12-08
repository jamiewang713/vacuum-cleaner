import Capacity.PoissonRegionIndependence
import Mathlib.Probability.Independence.Integration

/-! The marked Poisson exponential, derived from the original finite-window
count laws. No compensator or transition-density assumption is used. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal NNReal Classical
namespace Capacity

theorem poisson_half_power_integral (r : ℝ≥0) :
    ∫ n : ℕ, (1 / 2 : ℝ) ^ n ∂poissonMeasure r = Real.exp (-(r : ℝ) / 2) := by
  rw [integral_poissonMeasure]
  simp only [smul_eq_mul]
  have hsum := (NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) / 2)).mul_left
    (Real.exp (-(r : ℝ)))
  have heq : (fun n : ℕ => (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n.factorial) *
      (1 / 2 : ℝ) ^ n) =
      fun n : ℕ => Real.exp (-(r : ℝ)) * (((r : ℝ) / 2) ^ n / n.factorial) := by
    funext n
    rw [div_eq_mul_inv ((r : ℝ)) 2, mul_pow]
    ring
  rw [heq, hsum.tsum_eq, ← Real.exp_eq_exp_ℝ, ← Real.exp_add]
  congr 1
  ring

def windowTilt {d : ℕ} (E : PoissonWindow d) (q : Configuration d) : ℝ :=
  Real.exp ((volume E.1).toReal / 2) * (1 / 2 : ℝ) ^ configurationCount E q

theorem measurable_windowTilt {d : ℕ} (E : PoissonWindow d) : Measurable (windowTilt E) := by
  exact measurable_const.mul ((measurable_configurationCount E).const_pow (1 / 2 : ℝ))

theorem windowTilt_nonneg {d : ℕ} (E : PoissonWindow d) (q : Configuration d) :
    0 ≤ windowTilt E q := by unfold windowTilt; positivity

theorem windowTilt_le {d : ℕ} (E : PoissonWindow d) (q : Configuration d) :
    windowTilt E q ≤ Real.exp ((volume E.1).toReal / 2) := by
  exact mul_le_of_le_one_right (Real.exp_pos _).le
    (pow_le_one₀ (by norm_num) (by norm_num))

theorem UnitPoissonCountLaw.integrable_windowTilt {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (E : PoissonWindow d) :
    Integrable (fun ω => windowTilt E (config ω)) μ := by
  have : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  have hm : AEMeasurable (fun ω => windowTilt E (config ω)) μ :=
    measurable_const.aemeasurable.mul ((hProcess.count_law E).aemeasurable.const_pow _)
  apply (integrable_const (Real.exp ((volume E.1).toReal / 2))).mono' hm.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (windowTilt_nonneg E (config ω))]
    exact windowTilt_le E (config ω))

theorem UnitPoissonCountLaw.integral_windowTilt {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (E : PoissonWindow d) :
    ∫ ω, windowTilt E (config ω) ∂μ = 1 := by
  unfold windowTilt
  have hi := (hProcess.count_law E).integral_comp
    (f := fun n : ℕ => (1 / 2 : ℝ) ^ n) (.of_discrete)
  simp only [Function.comp_apply] at hi
  rw [integral_const_mul, hi, poisson_half_power_integral,
    poissonWindowRate_coe, ← Real.exp_add]
  rw [show (volume E.1).toReal / 2 + -(volume E.1).toReal / 2 = 0 by ring,
    Real.exp_zero]

theorem configurationCount_split {d : ℕ} (A : Set (Space d)) (hA : MeasurableSet A)
    (E : PoissonWindow d) (q : Configuration d) :
    configurationCount E q =
      configurationCount (windowIntersection A hA E) q +
        configurationCount (windowIntersection Aᶜ hA.compl E) q := by
  have hset : q.1 ∩ E.1 = (q.1 ∩ (E.1 ∩ A)) ∪ (q.1 ∩ (E.1 ∩ Aᶜ)) := by
    ext x
    simp only [mem_inter_iff, mem_union, mem_compl_iff]
    tauto
  unfold configurationCount
  rw [hset]
  exact Set.ncard_union_eq
    (Set.disjoint_left.mpr (by intro x hx hy; exact hy.2.2 hx.2.2))
    (configuration_window_finite q (windowIntersection A hA E))
    (configuration_window_finite q (windowIntersection Aᶜ hA.compl E))

theorem windowTilt_split {d : ℕ} (A : Set (Space d)) (hA : MeasurableSet A)
    (E : PoissonWindow d) (q : Configuration d) :
    windowTilt E q = windowTilt (windowIntersection A hA E) q *
      windowTilt (windowIntersection Aᶜ hA.compl E) q := by
  have hv : (volume E.1).toReal = (volume (E.1 ∩ A)).toReal +
      (volume (E.1 ∩ Aᶜ)).toReal := by
    have he := measure_inter_add_sdiff E.1 hA (μ := volume)
    rw [sdiff_eq_compl_inter, inter_comm Aᶜ E.1] at he
    rw [← he]
    exact ENNReal.toReal_add (poissonWindow_volume_ne_top (windowIntersection A hA E))
      (poissonWindow_volume_ne_top (windowIntersection Aᶜ hA.compl E))
  simp only [windowTilt, configurationCount_split A hA E q, pow_add, hv,
    windowIntersection]
  rw [add_div, Real.exp_add]
  ring

theorem windowTilt_restrict_of_subset {d : ℕ} {A : Set (Space d)} (hA : MeasurableSet A)
    (E : PoissonWindow d) (hE : E.1 ⊆ A) (q : Configuration d) :
    windowTilt E (restrictConfiguration A q) = windowTilt E q := by
  have heq : windowIntersection A hA E = E := Subtype.ext (inter_eq_left.mpr hE)
  unfold windowTilt
  rw [configurationCount_restrict A hA, heq]

/-- Arbitrary measurable observations inside A are unchanged in expectation
by the normalized Poisson exponential of a disjoint bounded window. -/
theorem UnitPoissonCountLaw.integral_mul_windowTilt_disjoint
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (hc : Measurable config) {A : Set (Space d)} (hA : MeasurableSet A)
    (E : PoissonWindow d) (hE : Disjoint A E.1)
    (f : Configuration d → ℝ) (hf : Measurable f) :
    ∫ ω, f (restrictConfiguration A (config ω)) * windowTilt E (config ω) ∂μ =
      ∫ ω, f (restrictConfiguration A (config ω)) ∂μ := by
  have hind := (hProcess.restricted_configurations_independent hA hA.compl
    disjoint_compl_right).comp hf (measurable_windowTilt E)
  have he (q : Configuration d) : windowTilt E (restrictConfiguration Aᶜ q) = windowTilt E q :=
    windowTilt_restrict_of_subset hA.compl E (by
      intro z hz hzA
      exact Set.disjoint_left.mp hE hzA hz) q
  change IndepFun (fun ω => f (restrictConfiguration A (config ω)))
    (fun ω => windowTilt E (restrictConfiguration Aᶜ (config ω))) μ at hind
  simp only [he] at hind
  have hm1 : AEStronglyMeasurable (fun ω => f (restrictConfiguration A (config ω))) μ :=
    (hf.comp ((measurable_restrictConfiguration A hA).comp hc)).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable (fun ω => windowTilt E (config ω)) μ :=
    ((measurable_windowTilt E).comp hc).aestronglyMeasurable
  rw [hind.integral_fun_mul_eq_mul_integral hm1 hm2, hProcess.integral_windowTilt E, mul_one]

/-- The event form of the marked exponential martingale identity. The event
may depend on the entire configuration in A, not only on marked counts. -/
theorem UnitPoissonCountLaw.windowTilt_setIntegral_inter
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (hc : Measurable config) {A : Set (Space d)} (hA : MeasurableSet A)
    (E : PoissonWindow d) {B : Set Ω}
    (hB : MeasurableSet[MeasurableSpace.comap
      (fun ω => restrictConfiguration A (config ω)) inferInstance] B) :
    ∫ ω in B, windowTilt E (config ω) ∂μ =
      ∫ ω in B, windowTilt (windowIntersection A hA E) (config ω) ∂μ := by
  obtain ⟨C, hC, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB
  let F := windowIntersection A hA E
  let G := windowIntersection Aᶜ hA.compl E
  have hf : Measurable (C.indicator (windowTilt F)) := (measurable_windowTilt F).indicator hC
  have hi := hProcess.integral_mul_windowTilt_disjoint hc hA G
    (Set.disjoint_left.mpr (by intro z hz hzG; exact hzG.2 hz)) _ hf
  have hb : MeasurableSet ((fun ω => restrictConfiguration A (config ω)) ⁻¹' C) :=
    hC.preimage ((measurable_restrictConfiguration A hA).comp hc)
  rw [← integral_indicator hb, ← integral_indicator hb]
  convert hi using 1
  · congr 1
    funext ω
    by_cases hω : restrictConfiguration A (config ω) ∈ C
    · simp only [mem_preimage, hω, indicator_of_mem]
      rw [windowTilt_restrict_of_subset hA F inter_subset_right,
        windowTilt_split A hA E]
    · simp [hω]
  · congr 1
    funext ω
    by_cases hω : restrictConfiguration A (config ω) ∈ C
    · simp only [mem_preimage, hω, indicator_of_mem]
      exact (windowTilt_restrict_of_subset hA F inter_subset_right (config ω)).symm
    · simp [hω]

end Capacity
