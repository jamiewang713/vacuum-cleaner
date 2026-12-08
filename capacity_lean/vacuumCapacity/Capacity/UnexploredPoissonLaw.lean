import Capacity.PoissonRegionIndependence
import Capacity.AdaptivePoissonJump

/-! The full configuration in a fixed bounded open window retains its fresh law
on every revealed-prefix event on which that window has not been explored.
The guard's exterior reconstruction is proved from greedy locality. This is a
conditional point-process identity, not a new conditional freshness premise. -/

noncomputable section

open MeasureTheory Set Metric ProbabilityTheory Filter
open scoped ENNReal Classical

namespace Capacity

theorem UnitPoissonCountLaw.inside_inter_of_erase_iff {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (F : PoissonWindow d) (C B : Set (Configuration d))
    (hC : MeasurableSet C) (hB : MeasurableSet B)
    (herase : ∀ q : Configuration d, q.1.Infinite →
      (q ∈ B ↔ restrictConfiguration F.1ᶜ q ∈ B)) :
    μ ({ω | restrictConfiguration F.1 (config ω) ∈ C} ∩ {ω | config ω ∈ B}) =
      μ {ω | restrictConfiguration F.1 (config ω) ∈ C} * μ {ω | config ω ∈ B} := by
  have heq : {ω | config ω ∈ B} =ᵐ[μ]
      {ω | restrictConfiguration F.1ᶜ (config ω) ∈ B} := by
    filter_upwards [hProcess.ae_infinite hd] with ω hinfinite
    exact propext (herase (config ω) hinfinite)
  have hinter : (fun ω => restrictConfiguration F.1 (config ω) ∈ C ∧ config ω ∈ B) =ᵐ[μ]
      (fun ω => restrictConfiguration F.1 (config ω) ∈ C ∧
        restrictConfiguration F.1ᶜ (config ω) ∈ B) := by
    filter_upwards [heq] with ω hω
    exact congrArg (fun P : Prop => restrictConfiguration F.1 (config ω) ∈ C ∧ P) hω
  exact (measure_congr hinter).trans
    ((hProcess.inside_inter_exterior_configuration F.2.1 C B hC hB).trans
      (congrArg (fun m : ℝ≥0∞ => μ {ω | restrictConfiguration F.1 (config ω) ∈ C} * m)
        (measure_congr heq).symm))

def untouchedPrefixEvent {d : ℕ} (F : Set (Space d)) (start : Space d)
    (n : ℕ) (P : Set (Path d)) : Set (Configuration d) :=
  {q | Disjoint F (sweptHistory q.1 start n) ∧ greedyPrefix start n q ∈ P}

theorem untouchedPrefixEvent_measurable {d : ℕ} {F : Set (Space d)}
    (hF : MeasurableSet F) (start : Space d) (n : ℕ) {P : Set (Path d)} (hP : MeasurableSet P) :
    MeasurableSet (untouchedPrefixEvent F start n P) :=
  (measurableSet_disjoint_sweptHistory measurable_id measurable_const hF n).inter
    (hP.preimage (measurable_greedyPrefix start n))

theorem untouchedPrefixEvent_congr_prefix {d : ℕ} (F : Set (Space d))
    (start : Space d) (n : ℕ) (P : Set (Path d)) {q q' : Configuration d}
    (hprefix : ∀ k ≤ n, walkState q.1 start k = walkState q'.1 start k) :
    q ∈ untouchedPrefixEvent F start n P ↔ q' ∈ untouchedPrefixEvent F start n P := by
  simp only [untouchedPrefixEvent, mem_ofPred_eq,
    sweptHistory_eq_of_walkState_prefix_eq start n hprefix,
    greedyPrefix_eq_of_state_prefix_eq start n hprefix]

theorem untouchedPrefixEvent_erase_iff {d : ℕ} (F : PoissonWindow d) (hF : IsOpen F.1)
    (start : Space d) (n : ℕ) (P : Set (Path d)) (q : Configuration d) (hinfinite : q.1.Infinite) :
    q ∈ untouchedPrefixEvent F.1 start n P ↔
      restrictConfiguration F.1ᶜ q ∈ untouchedPrefixEvent F.1 start n P := by
  let q' := restrictConfiguration F.1ᶜ q
  have hi' : q'.1.Infinite := infinite_sdiff_of_locallyFinite q.2 hinfinite F.2.2
  have hagree : q.1 \ F.1 = q'.1 \ F.1 := by ext z; simp [q', restrictConfiguration]
  constructor
  · intro hq
    exact (untouchedPrefixEvent_congr_prefix F.1 start n P
      (walkState_prefix_eq_of_open_disjoint_history q.2 hinfinite hF start n hagree hq.1)).mp hq
  · intro hq'
    exact (untouchedPrefixEvent_congr_prefix F.1 start n P
      (walkState_prefix_eq_of_open_disjoint_history q'.2 hi' hF start n hagree.symm hq'.1)).mp hq'

theorem UnitPoissonCountLaw.inside_inter_untouched_prefix {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (F : PoissonWindow d) (hF : IsOpen F.1) (start : Space d) (n : ℕ)
    (C : Set (Configuration d)) (hC : MeasurableSet C)
    {P : Set (Path d)} (hP : MeasurableSet P) :
    μ ({ω | restrictConfiguration F.1 (config ω) ∈ C} ∩
      {ω | Disjoint F.1 (sweptHistory (config ω).1 start n) ∧ greedyPrefix start n (config ω) ∈ P}) =
      μ {ω | restrictConfiguration F.1 (config ω) ∈ C} *
        μ {ω | Disjoint F.1 (sweptHistory (config ω).1 start n) ∧ greedyPrefix start n (config ω) ∈ P} :=
  hProcess.inside_inter_of_erase_iff hd F C (untouchedPrefixEvent F.1 start n P) hC
    (untouchedPrefixEvent_measurable F.2.1 start n hP)
    (untouchedPrefixEvent_erase_iff F hF start n P)

/-- Event form of the fresh configuration law in an untouched open window. The
identity tests every measurable configuration event, not merely its count or void. -/
theorem UnitPoissonCountLaw.inside_inter_untouched_event {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (F : PoissonWindow d) (hF : IsOpen F.1) (start : Space d) (n : ℕ)
    (C : Set (Configuration d)) (hC : MeasurableSet C)
    {B : Set Ω} (hB : MeasurableSet[greedyPrefixInformation config start n] B) :
    μ ({ω | restrictConfiguration F.1 (config ω) ∈ C} ∩
      ({ω | Disjoint F.1 (sweptHistory (config ω).1 start n)} ∩ B)) =
      μ {ω | restrictConfiguration F.1 (config ω) ∈ C} *
        μ ({ω | Disjoint F.1 (sweptHistory (config ω).1 start n)} ∩ B) := by
  obtain ⟨P, hP, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB
  exact hProcess.inside_inter_untouched_prefix hd F hF start n C hC hP

theorem UnitPoissonCountLaw.count_inter_untouched_event {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (F : PoissonWindow d) (hF : IsOpen F.1) (start : Space d) (n : ℕ)
    (E : PoissonWindow d) (hEF : E.1 ⊆ F.1) (C : Set ℕ) (hC : MeasurableSet C)
    {B : Set Ω} (hB : MeasurableSet[greedyPrefixInformation config start n] B) :
    μ ({ω | configurationCount E (config ω) ∈ C} ∩
      ({ω | Disjoint F.1 (sweptHistory (config ω).1 start n)} ∩ B)) =
      poissonMeasure (poissonWindowRate E) C *
        μ ({ω | Disjoint F.1 (sweptHistory (config ω).1 start n)} ∩ B) := by
  have hrestrict (q : Configuration d) : configurationCount E (restrictConfiguration F.1 q) =
      configurationCount E q := by
    rw [configurationCount_restrict F.1 F.2.1]
    congr 1
    exact Subtype.ext (inter_eq_left.mpr hEF)
  have h := hProcess.inside_inter_untouched_event hd F hF start n
    ((configurationCount E) ⁻¹' C) (hC.preimage (measurable_configurationCount E)) hB
  simp only [mem_preimage, hrestrict] at h
  exact h.trans (congrArg (fun m : ℝ≥0∞ => m *
    μ ({ω | Disjoint F.1 (sweptHistory (config ω).1 start n)} ∩ B))
      ((hProcess.count_law E).measure_eq hC))

/-- The same full-configuration identity at a prefix-selected time, possibly
infinite. Only finite values enter the untouched event. A stopping-time-past event
has exactly the finite-fibre measurability used below. -/
theorem UnitPoissonCountLaw.inside_inter_untouched_selected_time {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (F : PoissonWindow d) (hF : IsOpen F.1) (start : Space d)
    (τ : Ω → ℕ∞) (C : Set (Configuration d)) (hC : MeasurableSet C)
    (B : Set Ω) (hB : ∀ n : ℕ, MeasurableSet[greedyPrefixInformation config start n]
      (B ∩ {ω | τ ω = (n : ℕ∞)})) :
    μ ({ω | restrictConfiguration F.1 (config ω) ∈ C} ∩
      (B ∩ {ω | ∃ n : ℕ, τ ω = (n : ℕ∞) ∧ Disjoint F.1 (sweptHistory (config ω).1 start n)})) =
      μ {ω | restrictConfiguration F.1 (config ω) ∈ C} *
        μ (B ∩ {ω | ∃ n : ℕ, τ ω = (n : ℕ∞) ∧ Disjoint F.1 (sweptHistory (config ω).1 start n)}) := by
  let A : Set Ω := {ω | restrictConfiguration F.1 (config ω) ∈ C}
  let D : ℕ → Set Ω := fun n => {ω | Disjoint F.1 (sweptHistory (config ω).1 start n)} ∩
    (B ∩ {ω | τ ω = (n : ℕ∞)})
  have hA : NullMeasurableSet A μ := hProcess.configuration_event_nullMeasurable
    (hC.preimage (measurable_restrictConfiguration F.1 F.2.1))
  have hD (n : ℕ) : NullMeasurableSet (D n) μ :=
    (hProcess.configuration_event_nullMeasurable
      (measurableSet_disjoint_sweptHistory measurable_id measurable_const F.2.1 n)).inter
      (hProcess.prefix_event_nullMeasurable start n (hB n))
  have hdj : Pairwise (fun n m : ℕ => Disjoint (D n) (D m)) := by
    intro n m hnm
    apply Set.disjoint_left.mpr
    intro ω hn hm
    apply hnm
    exact_mod_cast hn.2.2.symm.trans hm.2.2
  have heq : B ∩ {ω | ∃ n : ℕ, τ ω = (n : ℕ∞) ∧
      Disjoint F.1 (sweptHistory (config ω).1 start n)} = ⋃ n : ℕ, D n := by
    ext ω
    simp only [D, mem_inter_iff, mem_ofPred_eq, mem_iUnion]
    tauto
  have hstep (n : ℕ) : μ (A ∩ D n) = μ A * μ (D n) :=
    hProcess.inside_inter_untouched_event hd F hF start n C hC (hB n)
  change μ (A ∩ _) = μ A * _
  rw [heq, inter_iUnion, measure_iUnion₀
    (fun n m hnm => ((hdj hnm).mono inter_subset_right inter_subset_right).aedisjoint (μ := μ))
    (fun n => hA.inter (hD n))]
  simp_rw [hstep]
  rw [ENNReal.tsum_mul_left, measure_iUnion₀
    (fun n m hnm => (hdj hnm).aedisjoint (μ := μ)) hD]

end Capacity
