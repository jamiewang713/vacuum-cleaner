import Capacity.ConfigurationInformation
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! Measurable quantification over points of a locally finite configuration.

Bounded restrictions of counting measure are finite kernels. This allows a measurable
relation involving a configuration, auxiliary parameters and one of its points to be
quantified over that point. No point enumeration, selection hypothesis or Poisson input
is needed. The result supplies measurability of nearest-point predicates later on.
-/

noncomputable section

open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal NNReal

namespace Capacity

def configurationWindowMeasure {d : ℕ} (E : PoissonWindow d) (q : Configuration d) :
    Measure (Space d) := Measure.count.restrict (q.1 ∩ E.1)

theorem configurationWindowMeasure_apply {d : ℕ} (E : PoissonWindow d)
    (q : Configuration d) {B : Set (Space d)} (hB : MeasurableSet B) :
    configurationWindowMeasure E q B =
      (configurationCount (windowIntersection B hB E) q : ℝ≥0∞) := by
  rw [configurationWindowMeasure, Measure.restrict_apply hB]
  have heq : B ∩ (q.1 ∩ E.1) = q.1 ∩ (E.1 ∩ B) := by
    ext x
    simp only [mem_inter_iff]
    tauto
  rw [heq]
  have hfin := configuration_window_finite q (windowIntersection B hB E)
  change (q.1 ∩ (E.1 ∩ B)).Finite at hfin
  rw [Measure.count_apply_finite _ hfin]
  exact congrArg (Nat.cast : ℕ → ℝ≥0∞) (Set.ncard_eq_toFinset_card _ hfin).symm

instance configurationWindowMeasure_isFinite {d : ℕ} (E : PoissonWindow d)
    (q : Configuration d) : IsFiniteMeasure (configurationWindowMeasure E q) := by
  constructor
  rw [configurationWindowMeasure_apply E q MeasurableSet.univ]
  exact ENNReal.natCast_lt_top _

theorem measurable_configurationWindowMeasure {d : ℕ} (E : PoissonWindow d) :
    Measurable (configurationWindowMeasure E) := by
  apply Measure.measurable_of_measurable_coe
  intro B hB
  simp_rw [configurationWindowMeasure_apply E _ hB]
  exact (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp
    (measurable_configurationCount (windowIntersection B hB E))

def configurationWindowKernel {d : ℕ} (E : PoissonWindow d) :
    Kernel (Configuration d) (Space d) :=
  ⟨configurationWindowMeasure E, measurable_configurationWindowMeasure E⟩

theorem configurationWindowMeasure_pos_iff {d : ℕ} (E : PoissonWindow d)
    (q : Configuration d) {B : Set (Space d)} (hB : MeasurableSet B) :
    0 < configurationWindowMeasure E q B ↔ ∃ x ∈ q.1, x ∈ E.1 ∧ x ∈ B := by
  rw [configurationWindowMeasure_apply E q hB, Nat.cast_pos]
  change 0 < (q.1 ∩ (windowIntersection B hB E).1).ncard ↔ _
  rw [Set.ncard_pos (configuration_window_finite q (windowIntersection B hB E))]
  rfl

/-- Existential quantification over the configuration in a fixed bounded window. -/
theorem measurableSet_exists_configuration_in_window {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {config : Ω → Configuration d} (hconfig : Measurable config)
    (E : PoissonWindow d) {P : Ω → Space d → Prop}
    (hP : MeasurableSet {p : Ω × Space d | P p.1 p.2}) :
    MeasurableSet {ω | ∃ x ∈ (config ω).1, x ∈ E.1 ∧ P ω x} := by
  let κ : Kernel Ω (Space d) :=
    ⟨fun ω => configurationWindowMeasure E (config ω),
      (measurable_configurationWindowMeasure E).comp hconfig⟩
  have hfinite : ∀ ω, IsFiniteMeasure (κ ω) := fun ω =>
    configurationWindowMeasure_isFinite E (config ω)
  have hm := Kernel.measurable_kernel_prodMk_left_of_finite (κ := κ) hP hfinite
  have heq : {ω | ∃ x ∈ (config ω).1, x ∈ E.1 ∧ P ω x} =
      {ω | 0 < κ ω (Prod.mk ω ⁻¹' {p : Ω × Space d | P p.1 p.2})} := by
    ext ω
    exact (configurationWindowMeasure_pos_iff E (config ω)
      (hP.preimage measurable_prodMk_left)).symm
  rw [heq]
  exact measurableSet_lt measurable_const hm

/-- Unbounded quantification is the countable union over bounded balls. -/
theorem measurableSet_exists_configuration {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {config : Ω → Configuration d} (hconfig : Measurable config)
    {P : Ω → Space d → Prop} (hP : MeasurableSet {p : Ω × Space d | P p.1 p.2}) :
    MeasurableSet {ω | ∃ x ∈ (config ω).1, P ω x} := by
  let E : ℕ → PoissonWindow d := fun n =>
    ⟨ball 0 (n : ℝ), isOpen_ball.measurableSet, isBounded_ball⟩
  have heq : {ω | ∃ x ∈ (config ω).1, P ω x} =
      ⋃ n : ℕ, {ω | ∃ x ∈ (config ω).1, x ∈ (E n).1 ∧ P ω x} := by
    ext ω
    constructor
    · rintro ⟨x, hx, hPx⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (dist x (0 : Space d))
      exact mem_iUnion.mpr ⟨n, x, hx, hn, hPx⟩
    · intro hω
      obtain ⟨n, x, hx, _, hPx⟩ := mem_iUnion.mp hω
      exact ⟨x, hx, hPx⟩
  rw [heq]
  exact MeasurableSet.iUnion (fun n => measurableSet_exists_configuration_in_window hconfig (E n) hP)

theorem measurableSet_forall_configuration {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {config : Ω → Configuration d} (hconfig : Measurable config)
    {P : Ω → Space d → Prop} (hP : MeasurableSet {p : Ω × Space d | P p.1 p.2}) :
    MeasurableSet {ω | ∀ x ∈ (config ω).1, P ω x} := by
  have h := (measurableSet_exists_configuration hconfig
    (P := fun ω x => ¬ P ω x) hP.compl).compl
  simpa only [compl_ofPred, not_exists, not_and, not_not] using h

/-- In particular, membership of a moving point in a moving configuration is measurable. -/
theorem measurableSet_mem_configuration {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {config : Ω → Configuration d} (hconfig : Measurable config)
    {x : Ω → Space d} (hx : Measurable x) :
    MeasurableSet {ω | x ω ∈ (config ω).1} := by
  have h := measurableSet_exists_configuration hconfig (P := fun ω y => x ω = y)
    (measurableSet_eq_fun (hx.comp measurable_fst) measurable_snd)
  simpa [eq_comm] using h

end Capacity
