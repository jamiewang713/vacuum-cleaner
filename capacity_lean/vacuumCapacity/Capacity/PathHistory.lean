import Capacity.ExplorationGeometry
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.MeasureTheory.Measure.Prod

/-! The explored set as a function of a finite path prefix. Its distance function
is continuous in the prefix and the queried point, including zero-length steps.
The open step balls and visited points agree exactly with `sweptHistory`. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal Topology

namespace Capacity

def pathHistory {d : ℕ} (v : Path d) : ℕ → Set (Space d)
  | 0 => {v 0}
  | n + 1 => pathHistory v n ∪
      ({v (n + 1)} ∪ ({v n} ∪ ball (v n) (dist (v n) (v (n + 1)))))

theorem pathHistory_current_mem {d : ℕ} (v : Path d) (n : ℕ) :
    v n ∈ pathHistory v n := by
  cases n with
  | zero => exact mem_singleton _
  | succ n => exact Or.inr (Or.inl (mem_singleton _))

theorem pathHistory_greedyPath {d : ℕ} (S : Set (Space d)) (start : Space d) (n : ℕ) :
    pathHistory (greedyPath S start) n = sweptHistory S start n := by
  induction n with
  | zero => simp [pathHistory, sweptHistory, walkState]
  | succ n ih =>
      have hc := pathHistory_current_mem (greedyPath S start) n
      rw [ih] at hc
      rw [pathHistory, ih, sweptHistory_succ]
      ext z
      simp only [mem_union, mem_singleton_iff, mem_insert_iff, stepBall]
      constructor
      · rintro (h | h | h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · subst z; exact Or.inr (Or.inl hc)
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr h))

theorem pathHistory_congr {d : ℕ} {v w : Path d} {n : ℕ}
    (h : ∀ k ≤ n, v k = w k) : pathHistory v n = pathHistory w n := by
  induction n with
  | zero => simp only [pathHistory, h 0 le_rfl]
  | succ n ih =>
      rw [pathHistory, pathHistory, ih (fun k hk => h k (by omega)),
        h n (by omega), h (n + 1) le_rfl]

theorem pathHistory_frozen {d : ℕ} (v : Path d) (n : ℕ) :
    pathHistory (fun k => v (min k n)) n = pathHistory v n :=
  pathHistory_congr (fun _ hk => congrArg v (min_eq_left hk))

theorem infEDist_center_ball {d : ℕ} (x c : Space d) {r : ℝ} (hr : 0 ≤ r) :
    infEDist x ({c} ∪ ball c r) = ENNReal.ofReal (dist x c - r) := by
  by_cases hp : 0 < r
  · rw [infEDist_union, infEDist_singleton, ← thickening_singleton,
      infEDist_thickening hp, infEDist_singleton, inf_eq_right.mpr tsub_le_self,
      edist_dist, ← ENNReal.ofReal_sub _ hr]
  · have hz : r = 0 := le_antisymm (le_of_not_gt hp) hr
    simp [hz, infEDist_singleton, edist_dist]

def pathHistoryDistance {d : ℕ} (v : Path d) : ℕ → Space d → ℝ
  | 0, z => dist z (v 0)
  | n + 1, z => min (pathHistoryDistance v n z)
      (min (dist z (v (n + 1))) (max 0 (dist z (v n) - dist (v n) (v (n + 1)))))

theorem infEDist_pathHistory {d : ℕ} (v : Path d) (n : ℕ) (z : Space d) :
    infEDist z (pathHistory v n) = ENNReal.ofReal (pathHistoryDistance v n z) := by
  induction n with
  | zero => simp [pathHistory, pathHistoryDistance, infEDist_singleton, edist_dist]
  | succ n ih =>
      simp only [pathHistory, infEDist_union, ih, infEDist_singleton,
        infEDist_center_ball _ _ dist_nonneg, pathHistoryDistance, ENNReal.ofReal_min,
        ENNReal.ofReal_max, ENNReal.ofReal_zero, zero_le, max_eq_right, edist_dist]

theorem continuous_pathHistoryDistance {d : ℕ} (n : ℕ) :
    Continuous (fun p : Path d × Space d => pathHistoryDistance p.1 n p.2) := by
  induction n with
  | zero => exact continuous_snd.dist ((continuous_apply 0).comp continuous_fst)
  | succ n ih =>
      exact ih.min ((continuous_snd.dist ((continuous_apply (n + 1)).comp continuous_fst)).min
        (continuous_const.max ((continuous_snd.dist ((continuous_apply n).comp continuous_fst)).sub
          (((continuous_apply n).comp continuous_fst).dist
            ((continuous_apply (n + 1)).comp continuous_fst)))))

theorem continuous_infEDist_pathHistory {d : ℕ} (n : ℕ) :
    Continuous (fun p : Path d × Space d => infEDist p.2 (pathHistory p.1 n)) := by
  simp_rw [infEDist_pathHistory]
  exact ENNReal.continuous_ofReal.comp (continuous_pathHistoryDistance n)

theorem continuous_infEDist_pathHistory_obstacle {d : ℕ} (p : Parameters d) (n : ℕ) :
    Continuous (fun z : Path d × Space d => infEDist z.2 (p.obstacle (pathHistory z.1 n))) := by
  simp only [Parameters.obstacle, infEDist_cthickening]
  exact (ENNReal.continuous_sub_right _).comp (continuous_infEDist_pathHistory n)

theorem measurableSet_mem_pathHistory {d : ℕ} (n : ℕ) :
    MeasurableSet {p : Path d × Space d | p.2 ∈ pathHistory p.1 n} := by
  induction n with
  | zero => exact measurableSet_eq_fun measurable_snd ((measurable_pi_apply 0).comp measurable_fst)
  | succ n ih =>
      exact ih.union ((measurableSet_eq_fun measurable_snd
        ((measurable_pi_apply (n + 1)).comp measurable_fst)).union
        ((measurableSet_eq_fun measurable_snd ((measurable_pi_apply n).comp measurable_fst)).union
          (measurableSet_lt
            (measurable_snd.dist ((measurable_pi_apply n).comp measurable_fst))
            (((measurable_pi_apply n).comp measurable_fst).dist
              ((measurable_pi_apply (n + 1)).comp measurable_fst)))))

theorem measurable_local_pathHistory_volume {d : ℕ} (n : ℕ)
    {E : Set (Space d)} (hE : MeasurableSet E) :
    Measurable (fun v : Path d => volume (pathHistory v n ∩ E)) :=
  measurable_measure_prodMk_left
    ((measurableSet_mem_pathHistory n).inter (hE.preimage measurable_snd))

end Capacity
