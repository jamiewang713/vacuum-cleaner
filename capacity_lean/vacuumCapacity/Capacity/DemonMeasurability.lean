import Capacity.DemonDefinition

/-! Measurability of the full-history demon recursion. The history is represented
by its joint membership relation, so no measurable-space structure on arbitrary
sets and no measurability assumption on selected nearest points is required. -/

noncomputable section
open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal Classical

namespace Capacity

/-- Restriction to a measurably moving Borel set is measurable as a configuration. -/
theorem measurable_moving_restrictConfiguration {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {config : Ω → Configuration d} (hc : Measurable config)
    {A : Ω → Set (Space d)} (hA : MeasurableSet {p : Ω × Space d | p.2 ∈ A p.1}) :
    Measurable (fun ω => restrictConfiguration (A ω) (config ω)) := by
  apply (measurable_configuration_iff _).mpr
  intro E
  let κ : Kernel Ω (Space d) :=
    ⟨fun ω => configurationWindowMeasure E (config ω),
      (measurable_configurationWindowMeasure E).comp hc⟩
  have hm := Kernel.measurable_kernel_prodMk_left_of_finite (κ := κ) hA
    (fun ω => configurationWindowMeasure_isFinite E (config ω))
  have heq (ω : Ω) : κ ω (A ω) =
      (configurationCount E (restrictConfiguration (A ω) (config ω)) : ℝ≥0∞) := by
    have hAω : MeasurableSet (A ω) := hA.preimage measurable_prodMk_left
    change configurationWindowMeasure E (config ω) (A ω) = _
    rw [configurationWindowMeasure_apply E _ hAω, configurationCount_restrict _ hAω]
  have hm' : Measurable (fun ω =>
      (configurationCount E (restrictConfiguration (A ω) (config ω)) : ℝ≥0∞)) := by
    have hm0 : Measurable (fun ω => κ ω (A ω)) := hm
    simpa only [heq] using hm0
  apply measurable_to_countable'
  intro k
  convert measurableSet_eq_fun hm' (measurable_const (a := (k : ℝ≥0∞))) using 1
  ext ω
  simp

namespace Demon

variable {d : ℕ} {D : Set (Space d)} {E : Type*} [MeasurableSpace E]

theorem measurable_center (π : Policy d D E) (hD : MeasurableSet D) (n : ℕ) :
    Measurable (fun p : E × Record d => center π n p.1 p.2) := by
  have hx : Measurable (fun p : E × Record d => p.2.2 n) := by fun_prop
  exact Measurable.ite (hD.preimage hx) hx
    ((π.measurable_restart n).comp
      (measurable_fst.prodMk ((measurable_observed n).comp measurable_snd)))

theorem measurable_next (π : Policy d D E) (hD : MeasurableSet D) (n : ℕ) :
    Measurable (fun p : Configuration d × (E × Record d) =>
      next p.1.1 π n p.2.1 p.2.2) := by
  have hhist : MeasurableSet {p : (Configuration d × (E × Record d)) × Space d |
      p.2 ∉ history p.1.2.2 n} :=
    (measurableSet_mem_history n).compl.preimage
      ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
  have hc := measurable_moving_restrictConfiguration
    (measurable_fst : Measurable (fun p : Configuration d × (E × Record d) => p.1))
    (A := fun p => (history p.2.2 n)ᶜ) hhist
  have hcenter : Measurable (fun p : Configuration d × (E × Record d) =>
      center π n p.2.1 p.2.2) := (measurable_center π hD n).comp measurable_snd
  have hv : MeasurableSet {p : (Configuration d × (E × Record d)) × Space d |
      p.2 ∈ (∅ : Finset (Space d))} := by simp
  simpa only [next, restrictConfiguration, sdiff_eq] using
    measurable_nearestUnvisited hc hcenter hv

theorem measurable_advance (π : Policy d D E) (hD : MeasurableSet D) (n : ℕ) :
    Measurable (fun p : Configuration d × (E × Record d) =>
      advance p.1.1 π n p.2.1 p.2.2) := by
  apply Measurable.prodMk
  · apply measurable_pi_lambda
    intro k
    by_cases hk : k = n
    · subst k
      simpa [advance, Function.comp_def] using (measurable_center π hD n).comp measurable_snd
    · simp only [advance, Function.update_of_ne hk]
      fun_prop
  · apply measurable_pi_lambda
    intro k
    by_cases hk : k = n + 1
    · subst k
      simpa [advance] using measurable_next π hD n
    · simp only [advance, Function.update_of_ne hk]
      fun_prop

theorem measurable_record (π : Policy d D E) (hD : MeasurableSet D)
    (start : Space d) (n : ℕ) :
    Measurable (fun p : Configuration d × E => record p.1.1 π p.2 start n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
      exact (measurable_advance π hD n).comp
        (measurable_fst.prodMk (measurable_snd.prodMk ih))

theorem measurable_path (π : Policy d D E) (hD : MeasurableSet D) (start : Space d) :
    Measurable (fun p : Configuration d × E => path p.1.1 π p.2 start) :=
  measurable_pi_lambda _ (fun n =>
    ((measurable_pi_apply n).comp measurable_snd).comp (measurable_record π hD start n))

theorem measurableSet_mem_swept (π : Policy d D E) (hD : MeasurableSet D)
    (start : Space d) (n : ℕ) :
    MeasurableSet {p : (Configuration d × E) × Space d |
      p.2 ∈ swept p.1.1.1 π p.1.2 start n} :=
  (measurableSet_mem_history n).preimage
    (((measurable_record π hD start n).comp measurable_fst).prodMk measurable_snd)

/-- The observed-record information contains the external seed but no future
configuration query. This is a sigma-algebra, not an independence assertion. -/
def information (π : Policy d D E) (start : Space d) (n : ℕ) :
    MeasurableSpace (Configuration d × E) :=
  MeasurableSpace.comap (fun p : Configuration d × E =>
    (p.2, observed n (record p.1.1 π p.2 start n))) inferInstance

theorem center_measurable_information (π : Policy d D E) (hD : MeasurableSet D)
    (start : Space d) (n : ℕ) :
    @Measurable (Configuration d × E) (Space d) (information π start n) _
      (fun p => center π n p.2 (record p.1.1 π p.2 start n)) := by
  have ho : ∀ r : Record d, observed n (observed n r) = observed n r := by
    intro r
    apply Prod.ext <;> funext k
    · by_cases hk : k < n <;> simp [observed, hk]
    · simp [observed, min_assoc]
  have hm := (measurable_center π hD n).comp
    (Measurable.of_comap_le (le_refl (information π start n)))
  simpa only [Function.comp_def, center, observed_endpoint, ho] using hm

end Demon
end Capacity
