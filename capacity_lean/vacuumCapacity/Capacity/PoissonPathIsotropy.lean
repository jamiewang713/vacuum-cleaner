import Capacity.PoissonFirstJumpIsotropy
import Capacity.PoissonTranslation
import Capacity.PathHistory

/-! Orthogonal covariance of the entire Poisson cleaner path and its swept
history. Lexicographic ties are handled by the original-model no-ties
theorem; rotation invariance is not an extra hypothesis. -/

noncomputable section
open MeasureTheory Set Metric
open scoped Classical ENNReal

namespace Capacity

theorem mem_isometry_remaining_iff {d : ℕ} (T : Space d ≃ₗᵢ[ℝ] Space d)
    (y : Space d) (S : Set (Space d)) (visited : Finset (Space d)) :
    T y ∈ (T '' S) \ (visited.image T : Set (Space d)) ↔
      y ∈ S \ (visited : Set (Space d)) := by
  simp [T.injective.eq_iff]

theorem nearestUnvisited_linearIsometry {d : ℕ} {S : Set (Space d)}
    (hS : LocallyFiniteConfiguration S) (hi : S.Infinite) (u : Space d)
    (ht : Set.InjOn (dist u) S) (T : Space d ≃ₗᵢ[ℝ] Space d)
    (visited : Finset (Space d)) :
    nearestUnvisited (T '' S) (T u) (visited.image T) = T (nearestUnvisited S u visited) := by
  let x := nearestUnvisited S u visited
  let y := nearestUnvisited (T '' S) (T u) (visited.image T)
  have hx := nearestUnvisited_spec hS hi u visited
  have hy := nearestUnvisited_spec (hS.linearIsometry T) (hi.image T.injective.injOn)
    (T u) (visited.image T)
  obtain ⟨w, hw, hwT⟩ := hy.1.1
  have hwrem : w ∈ S \ (visited : Set (Space d)) :=
    (mem_isometry_remaining_iff T w S visited).mp (by rw [hwT]; exact hy.1)
  have hTx := (mem_isometry_remaining_iff T x S visited).mpr hx.1
  have hdist : dist u w = dist u x := by
    apply le_antisymm
    · have hm := hy.2 (T x) hTx
      rw [← hwT, T.dist_map, T.dist_map] at hm
      exact hm
    · exact hx.2 w hwrem
  have hwx : w = x := ht hw hx.1.1 hdist
  exact hwT.symm.trans (congrArg T hwx)

theorem walkState_linearIsometry {d : ℕ} {S : Set (Space d)}
    (hS : LocallyFiniteConfiguration S) (hi : S.Infinite) (start : Space d)
    (ht : ∀ x ∈ insert start S, Set.InjOn (dist x) S)
    (T : Space d ≃ₗᵢ[ℝ] Space d) (n : ℕ) :
    walkState (T '' S) (T start) n =
      (T (walkState S start n).1, (walkState S start n).2.image T) := by
  induction n with
  | zero => simp [walkState]
  | succ n ih =>
      have hcenter : (walkState S start n).1 ∈ insert start S := by
        cases n with
        | zero => exact mem_insert _ _
        | succ j => exact mem_insert_of_mem _ (greedyPath_step_spec hS hi start j).1
      have hn := nearestUnvisited_linearIsometry hS hi (walkState S start n).1
        (ht _ hcenter) T (walkState S start n).2
      simp only [walkState] at ih hn ⊢
      rw [ih]
      simp only [hn, Finset.image_insert]

theorem greedyPath_linearIsometry {d : ℕ} {S : Set (Space d)}
    (hS : LocallyFiniteConfiguration S) (hi : S.Infinite) (start : Space d)
    (ht : ∀ x ∈ insert start S, Set.InjOn (dist x) S)
    (T : Space d ≃ₗᵢ[ℝ] Space d) :
    greedyPath (T '' S) (T start) = fun n => T (greedyPath S start n) := by
  funext n
  exact congrArg Prod.fst (walkState_linearIsometry hS hi start ht T n)

theorem measurable_isometryConfiguration {d : ℕ} (T : Space d ≃ₗᵢ[ℝ] Space d) :
    Measurable (isometryConfiguration T) := by
  apply (measurable_configuration_iff _).mpr
  intro E
  simp_rw [configurationCount_isometry]
  exact measurable_configurationCount _

theorem UnitPoissonCountLaw.greedyPath_linearIsometry_ae {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (T : Space d ≃ₗᵢ[ℝ] Space d) (start : Space d) :
    (fun ω => greedyPath (isometryConfiguration T (config ω)).1 (T start)) =ᵐ[μ]
      (fun ω n => T (greedyPath (config ω).1 start n)) := by
  filter_upwards [hProcess.ae_infinite hd, hProcess.radial_injective_ae hd start] with ω hi ht
  exact greedyPath_linearIsometry (config ω).2 hi start ht T

theorem UnitPoissonCountLaw.poissonGreedyLaw_isometry {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (T : Space d ≃ₗᵢ[ℝ] Space d) (start : Space d) :
    (poissonGreedyLaw μ config start).map (fun w n => T (w n)) =
      poissonGreedyLaw μ config (T start) := by
  have hm : Measurable (fun w : Path d => fun n => T (w n)) := by fun_prop
  have heq := hProcess.greedyPath_linearIsometry_ae hd T start
  apply Measure.ext
  intro B hB
  rw [Measure.map_apply hm hB]
  simp only [poissonGreedyLaw]
  rw [Measure.map_apply_of_aemeasurable (hProcess.greedyPath_aemeasurable start) (hB.preimage hm),
    Measure.map_apply_of_aemeasurable (hProcess.greedyPath_aemeasurable (T start)) hB]
  calc
    _ = μ {ω | greedyPath (isometryConfiguration T (config ω)).1 (T start) ∈ B} :=
      measure_congr (heq.fun_comp (fun w => w ∈ B)).symm
    _ = _ := (hProcess.linearIsometry T).configuration_event_probability_eq hProcess
      (hB.preimage (measurable_greedyPath measurable_id measurable_const))

theorem UnitPoissonCountLaw.transitionLaw_isometry {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (T : Space d ≃ₗᵢ[ℝ] Space d) (start : Space d) (n : ℕ) :
    (transitionLaw (poissonGreedyLaw μ config) n start).map T =
      transitionLaw (poissonGreedyLaw μ config) n (T start) := by
  have h := congrArg (fun m : Measure (Path d) => m.map (fun w => w n))
    (hProcess.poissonGreedyLaw_isometry hd T start)
  rw [Measure.map_map (measurable_pi_apply n) (by fun_prop)] at h
  rw [transitionLaw, Measure.map_map T.continuous.measurable (measurable_pi_apply n)]
  exact h

theorem pathHistory_linearIsometry {d : ℕ} (T : Space d ≃ₗᵢ[ℝ] Space d)
    (w : Path d) (n : ℕ) :
    pathHistory (fun i => T (w i)) n = T '' pathHistory w n := by
  have hb (c : Space d) (r : ℝ) : ball (T c) r = T '' ball c r := by
    ext x
    constructor
    · intro hx
      refine ⟨T.symm x, ?_, T.apply_symm_apply x⟩
      simpa only [mem_ball, ← T.dist_map (T.symm x) c, T.apply_symm_apply] using hx
    · rintro ⟨y, hy, rfl⟩
      simpa only [mem_ball, T.dist_map] using hy
  induction n with
  | zero => simp [pathHistory]
  | succ n ih => simp only [pathHistory, ih, T.dist_map, image_union, image_singleton, hb]

end Capacity
