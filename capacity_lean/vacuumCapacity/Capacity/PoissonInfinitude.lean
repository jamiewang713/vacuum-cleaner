import Capacity.PoissonModel
import Capacity.CellGeometry
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Infinitude of the Poisson configuration, derived from its bounded-window laws.
No independence or additional almost-sure model assumption is needed for this part. -/

noncomputable section

open MeasureTheory Set Metric ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace Capacity

theorem space_volume_univ {d : ℕ} (hd : 0 < d) :
    volume (univ : Set (Space d)) = ∞ := by
  apply ENNReal.eq_top_of_forall_nnreal_le
  intro a
  have hp : (a : ℝ) + 1 ≤ ((a : ℝ) + 1) ^ d := by
    simpa using pow_le_pow_right₀ (by linarith [a.coe_nonneg] : (1 : ℝ) ≤ (a : ℝ) + 1) hd
  have ha : (a : ℝ) ≤ ((a : ℝ) + 1) ^ d := by linarith
  calc
    (a : ℝ≥0∞) = ENNReal.ofReal (a : ℝ) := by simp
    _ ≤ ENNReal.ofReal (((a : ℝ) + 1) ^ d) := ENNReal.ofReal_le_ofReal ha
    _ = volume (closedCube (0 : Space d) ((a : ℝ) + 1)) :=
      (closedCube_volume 0 (by positivity)).symm
    _ ≤ _ := measure_mono (subset_univ _)

theorem exists_window_of_infinite_volume {d : ℕ} {A : Set (Space d)}
    (hA : MeasurableSet A) (hvol : volume A = ∞) (v : ℝ) :
    ∃ E : PoissonWindow d, E.1 ⊆ A ∧ v ≤ (volume E.1).toReal := by
  let E : ℕ → PoissonWindow d := fun n =>
    ⟨A ∩ ball 0 n, hA.inter isOpen_ball.measurableSet,
      isBounded_ball.subset inter_subset_right⟩
  have hmono : Monotone (fun n => (E n).1) := by
    intro i j hij
    exact inter_subset_inter_right _ (ball_subset_ball (by exact_mod_cast hij))
  have hunion : (⋃ n, (E n).1) = A := by
    simp only [E, ← inter_iUnion, iUnion_ball_nat, inter_univ]
  have hsup : (⨆ n, volume (E n).1) = ∞ := by
    rw [← hmono.measure_iUnion, hunion, hvol]
  have hlt : ENNReal.ofReal v < ⨆ n, volume (E n).1 := by
    rw [hsup]
    exact ENNReal.ofReal_lt_top
  obtain ⟨n, hn⟩ := lt_iSup_iff.mp hlt
  exact ⟨E n, inter_subset_left,
    (ENNReal.ofReal_le_iff_le_toReal (poissonWindow_volume_ne_top (E n))).mp hn.le⟩

/-- A deterministic measurable set of infinite volume is almost surely not empty of points. -/
theorem UnitPoissonCountLaw.infinite_volume_void_null {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) {A : Set (Space d)}
    (hA : MeasurableSet A) (hvol : volume A = ∞) :
    μ {ω | Disjoint (config ω).1 A} = 0 := by
  have hbound : ∀ v : ℝ, μ {ω | Disjoint (config ω).1 A} ≤
      ENNReal.ofReal (Real.exp (-v)) := by
    intro v
    obtain ⟨E, hEA, hv⟩ := exists_window_of_infinite_volume hA hvol v
    calc
      _ ≤ μ {ω | Disjoint (config ω).1 E.1} :=
        measure_mono (fun _ hω => hω.mono_right hEA)
      _ = _ := hProcess.void_probability E
      _ ≤ _ := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg hv))
  have hlim : Tendsto (fun v : ℝ => ENNReal.ofReal (Real.exp (-v))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
  exact le_antisymm (ge_of_tendsto hlim (Eventually.of_forall hbound)) bot_le

theorem UnitPoissonCountLaw.contained_in_ball_null {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d) (r : ℝ) :
    μ {ω | (config ω).1 ⊆ closedBall 0 r} = 0 := by
  have hvol : volume ((closedBall (0 : Space d) r)ᶜ) = ∞ := by
    rw [compl_eq_univ_sdiff]
    exact measure_sdiff_eq_top (space_volume_univ hd) measure_closedBall_lt_top.ne
  have h := hProcess.infinite_volume_void_null isClosed_closedBall.measurableSet.compl hvol
  apply measure_mono_null (t := {ω | Disjoint (config ω).1 (closedBall 0 r)ᶜ}) _ h
  intro ω hω
  exact Set.disjoint_left.mpr (fun _ hx hy => hy (hω hx))

theorem UnitPoissonCountLaw.bounded_configuration_null {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d) :
    μ {ω | Bornology.IsBounded (config ω).1} = 0 := by
  have hsub : {ω | Bornology.IsBounded (config ω).1} ⊆
      ⋃ n : ℕ, {ω | (config ω).1 ⊆ closedBall 0 n} := by
    intro ω hω
    change Bornology.IsBounded (config ω).1 at hω
    obtain ⟨r, hr⟩ := hω.subset_closedBall (0 : Space d)
    exact mem_iUnion.mpr ⟨⌈r⌉₊, hr.trans (closedBall_subset_closedBall (Nat.le_ceil r))⟩
  apply measure_mono_null hsub
  exact measure_iUnion_null (fun n => hProcess.contained_in_ball_null hd n)

theorem UnitPoissonCountLaw.ae_infinite {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d) :
    ∀ᵐ ω ∂μ, (config ω).1.Infinite := by
  rw [ae_iff]
  apply measure_mono_null (t := {ω | Bornology.IsBounded (config ω).1})
  · intro ω hω
    exact (Set.not_infinite.mp hω).isBounded
  · exact hProcess.bounded_configuration_null hd

/-- Thus every greedy step exists and reaches an unvisited Poisson point almost surely. -/
theorem UnitPoissonCountLaw.greedy_steps_ae {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d) (start : Ω → Space d) :
    ∀ᵐ ω ∂μ, ∀ n, greedyPath (config ω).1 (start ω) (n + 1) ∈ (config ω).1 ∧
      greedyPath (config ω).1 (start ω) (n + 1) ∉ (walkState (config ω).1 (start ω) n).2 := by
  filter_upwards [hProcess.ae_infinite hd] with ω hω
  intro n
  have h := greedyPath_step_spec (config ω).2 hω (start ω) n
  exact ⟨h.1, h.2.1⟩

end Capacity
