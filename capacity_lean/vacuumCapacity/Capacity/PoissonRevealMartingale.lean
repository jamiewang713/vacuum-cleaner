import Capacity.PoissonWindowTilt
import Mathlib.Probability.Martingale.OptionalStopping

/-! A marked exponential martingale for deterministic increasing reveal
windows, proved from the original Poisson count laws. The filtration sees
the entire revealed configuration, including unmarked points. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal NNReal Classical
namespace Capacity

theorem restrictConfiguration_restrict_of_subset {d : ℕ} {A B : Set (Space d)}
    (hAB : A ⊆ B) (q : Configuration d) :
    restrictConfiguration A (restrictConfiguration B q) = restrictConfiguration A q := by
  apply Subtype.ext
  change (q.1 ∩ B) ∩ A = q.1 ∩ A
  rw [inter_assoc, inter_eq_right.mpr hAB]

def revealFiltration {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (config : Ω → Configuration d) (hc : Measurable config)
    (E : ℕ → PoissonWindow d) (hE : Monotone (fun n => (E n).1)) :
    Filtration ℕ (inferInstance : MeasurableSpace Ω) where
  seq n := MeasurableSpace.comap (fun ω => restrictConfiguration (E n).1 (config ω)) inferInstance
  mono' := by
    intro i j hij
    apply measurable_iff_comap_le.mp
    have hm := (measurable_restrictConfiguration (E i).1 (E i).2.1).comp
      (comap_measurable (fun ω => restrictConfiguration (E j).1 (config ω)))
    simpa only [Function.comp_def, restrictConfiguration_restrict_of_subset (hE hij)] using hm
  le' n := ((measurable_restrictConfiguration (E n).1 (E n).2.1).comp hc).comap_le

theorem UnitPoissonCountLaw.windowTilt_martingale
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (hc : Measurable config) (E : ℕ → PoissonWindow d)
    (hE : Monotone (fun n => (E n).1)) {M : Set (Space d)} (hM : MeasurableSet M) :
    Martingale (fun n ω => windowTilt (windowIntersection M hM (E n)) (config ω))
      (revealFiltration config hc E hE) μ := by
  have : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  apply martingale_of_setIntegral_eq_succ
  · intro n
    have hm := (measurable_windowTilt (windowIntersection M hM (E n))).comp
      (comap_measurable (fun ω => restrictConfiguration (E n).1 (config ω)))
    have he (q : Configuration d) := windowTilt_restrict_of_subset (E n).2.1
      (windowIntersection M hM (E n)) inter_subset_left q
    simp only [Function.comp_def, he] at hm
    exact hm.stronglyMeasurable
  · intro n
    exact hProcess.integrable_windowTilt _
  · intro n B hB
    have hi := hProcess.windowTilt_setIntegral_inter hc (E n).2.1
      (windowIntersection M hM (E (n + 1))) hB
    have heq : windowIntersection (E n).1 (E n).2.1 (windowIntersection M hM (E (n + 1))) =
        windowIntersection M hM (E n) := by
      apply Subtype.ext
      change ((E (n + 1)).1 ∩ M) ∩ (E n).1 = (E n).1 ∩ M
      ext x
      constructor
      · intro hx; exact ⟨hx.2, hx.1.2⟩
      · intro hx; exact ⟨⟨hE (Nat.le_succ n) hx.1, hx.2⟩, hx.1⟩
    rw [heq] at hi
    exact hi.symm

/-- Bounded stopping of the marked reveal exponential has expectation at most
one. The stopping-time condition is with respect to all revealed points. -/
theorem UnitPoissonCountLaw.stopped_windowTilt_integral_le_one
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (hc : Measurable config) (E : ℕ → PoissonWindow d)
    (hE : Monotone (fun n => (E n).1)) {M : Set (Space d)} (hM : MeasurableSet M)
    (τ : Ω → ℕ∞) (hτ : IsStoppingTime (revealFiltration config hc E hE) τ)
    (N : ℕ) (hN : ∀ ω, τ ω ≤ N) :
    ∫ ω, stoppedValue (fun n ω => windowTilt (windowIntersection M hM (E n)) (config ω)) τ ω ∂μ ≤ 1 := by
  have : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  have hm := hProcess.windowTilt_martingale hc E hE hM
  have hi := hm.submartingale.expected_stoppedValue_mono hτ
    (isStoppingTime_const _ N) hN (fun _ => le_rfl)
  rw [stoppedValue_const, hProcess.integral_windowTilt] at hi
  exact hi

/-- Nonnegative integral form, suitable for taking the radial-mesh limit by
Fatou's lemma. This is a consequence of bounded optional stopping. -/
theorem UnitPoissonCountLaw.stopped_windowTilt_lintegral_le_one
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (hc : Measurable config) (E : ℕ → PoissonWindow d)
    (hE : Monotone (fun n => (E n).1)) {M : Set (Space d)} (hM : MeasurableSet M)
    (σ : Ω → ℕ) (hσ : IsStoppingTime (revealFiltration config hc E hE) (fun ω => (σ ω : ℕ∞)))
    (N : ℕ) (hN : ∀ ω, σ ω ≤ N) :
    ∫⁻ ω, ENNReal.ofReal (windowTilt (windowIntersection M hM (E (σ ω))) (config ω)) ∂μ ≤ 1 := by
  have : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  have hb (ω : Ω) : (σ ω : ℕ∞) ≤ N := by exact_mod_cast hN ω
  have hm := hProcess.windowTilt_martingale hc E hE hM
  have hint := hm.submartingale.integrable_stoppedValue hσ hb
  have hi := hProcess.stopped_windowTilt_integral_le_one hc E hE hM _ hσ N hb
  have heq : stoppedValue (fun n ω => windowTilt (windowIntersection M hM (E n)) (config ω))
      (fun ω => (σ ω : ℕ∞)) =
      fun ω => windowTilt (windowIntersection M hM (E (σ ω))) (config ω) := rfl
  rw [heq] at hint hi
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall (fun ω => windowTilt_nonneg _ _))]
  exact (ENNReal.ofReal_le_ofReal hi).trans_eq ENNReal.ofReal_one

end Capacity
