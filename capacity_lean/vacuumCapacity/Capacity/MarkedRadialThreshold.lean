import Capacity.RadialRevealGeometry
import Capacity.ConditionalMarkedExponential
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sequences

/-! Radial continuity and the exact local-volume increment. These deterministic
facts allow a cell to be charged before the local-volume threshold is crossed. -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal Topology Classical
namespace Capacity

theorem marked_closedBall_volume_eq_ball {d : ℕ} (hd : 0 < d)
    (w : Space d) (r : ℝ) (M : Set (Space d)) :
    volume (closedBall w r ∩ M) = volume (ball w r ∩ M) := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  apply measure_congr
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_sphere volume w r)] with z hz
  have hn : dist z w ≠ r := hz
  change (z ∈ closedBall w r ∩ M) = (z ∈ ball w r ∩ M)
  simp only [mem_inter_iff, mem_closedBall, mem_ball]
  exact propext (and_congr_left (fun _ => le_iff_lt_or_eq.trans (or_iff_left hn)))

theorem continuous_marked_ball_volume {d : ℕ} (hd : 0 < d)
    (w : Space d) {M : Set (Space d)} (hM : MeasurableSet M) :
    Continuous (fun r : ℝ => volume (ball w r ∩ M)) := by
  apply continuous_iff_seqContinuous.mpr
  intro r radii hr
  simpa only [marked_closedBall_volume_eq_ball hd, Function.comp_def] using
    tendsto_marked_closedBall_volume hd w hM hr

theorem continuous_marked_ball_volume_toReal {d : ℕ} (hd : 0 < d)
    (w : Space d) {M : Set (Space d)} (hM : MeasurableSet M) :
    Continuous (fun r : ℝ => (volume (ball w r ∩ M)).toReal) := by
  apply continuous_iff_continuousAt.mpr
  intro r
  exact (ENNReal.tendsto_toReal
    ((isBounded_ball.subset inter_subset_left).measure_lt_top.ne)).comp
      (continuous_marked_ball_volume hd w hM).continuousAt

theorem local_pathHistory_volume_increment {d : ℕ} (hd : 0 < d)
    (v : Path d) (n : ℕ) {E : Set (Space d)} (hE : MeasurableSet E) :
    volume (E ∩ pathHistory v (n + 1)) = volume (E ∩ pathHistory v n) +
      volume (ball (v n) (dist (v n) (v (n + 1))) ∩ (E \ closure (pathHistory v n))) := by
  rw [← preEndpointHistory_volume_inter hd v (n + 1) E]
  have he : volume (E ∩ preEndpointHistory v (n + 1)) =
      volume ((E ∩ closure (pathHistory v n)) ∪
        (ball (v n) (dist (v n) (v (n + 1))) ∩ (E \ closure (pathHistory v n)))) := by
    apply measure_congr
    filter_upwards [closure_pathHistory_ae_eq hd v n] with z hz
    change (z ∈ E ∩ (pathHistory v n ∪ ball (v n) (dist (v n) (v (n + 1))))) =
      (z ∈ (E ∩ closure (pathHistory v n)) ∪
        (ball (v n) (dist (v n) (v (n + 1))) ∩ (E \ closure (pathHistory v n))))
    simp only [mem_inter_iff, mem_union, Set.mem_sdiff]
    rw [show (z ∈ closure (pathHistory v n)) = (z ∈ pathHistory v n) from hz]
    apply propext
    tauto
  rw [he, measure_union, closure_pathHistory_volume_inter hd]
  · exact Set.disjoint_left.mpr (fun z hz hy => hy.2.2 hz.2)
  · exact measurableSet_ball.inter (hE.diff isClosed_closure.measurableSet)

theorem local_pathHistory_volume_increment_toReal {d : ℕ} (hd : 0 < d)
    (v : Path d) (n : ℕ) {E : Set (Space d)} (hE : MeasurableSet E) :
    (volume (E ∩ pathHistory v (n + 1))).toReal =
      (volume (E ∩ pathHistory v n)).toReal +
      (volume (ball (v n) (dist (v n) (v (n + 1))) ∩ (E \ closure (pathHistory v n)))).toReal := by
  rw [local_pathHistory_volume_increment hd v n hE,
    ENNReal.toReal_add ((pathHistory_bounded v n).subset inter_subset_right).measure_lt_top.ne
      (isBounded_ball.subset inter_subset_left).measure_lt_top.ne]

theorem partial_reveal_volume_toReal {d : ℕ} (hd : 0 < d)
    (v : Path d) (n : ℕ) (r : ℝ) {E : Set (Space d)} (hE : MeasurableSet E) :
    (volume (E ∩ (closure (pathHistory v n) ∪ ball (v n) r))).toReal =
      (volume (E ∩ pathHistory v n)).toReal +
        (volume (ball (v n) r ∩ (E \ closure (pathHistory v n)))).toReal := by
  have he : E ∩ (closure (pathHistory v n) ∪ ball (v n) r) =
      (E ∩ closure (pathHistory v n)) ∪ (ball (v n) r ∩ (E \ closure (pathHistory v n))) := by
    ext z
    simp only [mem_inter_iff, mem_union, Set.mem_sdiff]
    tauto
  rw [he, measure_union (Set.disjoint_left.mpr (fun z hz hy => hy.2.2 hz.2))
    (measurableSet_ball.inter (hE.diff isClosed_closure.measurableSet)),
    closure_pathHistory_volume_inter hd,
    ENNReal.toReal_add ((pathHistory_bounded v n).subset inter_subset_right).measure_lt_top.ne
      (isBounded_ball.subset inter_subset_left).measure_lt_top.ne]

theorem pathHistory_appendFrozen_succ {d : ℕ} (v : Path d) (n : ℕ) (z : Space d) :
    pathHistory (appendFrozen n (freezePath n v) z) (n + 1) =
      insert z (pathHistory v n ∪ ball (v n) (dist (v n) z)) := by
  have hp : pathHistory (appendFrozen n (freezePath n v) z) n = pathHistory v n :=
    pathHistory_congr (fun j hj => by simp only [appendFrozen, if_pos hj, freezePath, min_eq_left hj])
  rw [pathHistory_succ_eq_insert]
  simp only [preEndpointHistory, hp, appendFrozen, freezePath, le_refl, if_true, min_self,
    show ¬ n + 1 ≤ n by omega, if_false]

/-- A partial radial reveal attains every intermediate local swept volume. -/
theorem exists_partial_reveal_volume {d : ℕ} (hd : 0 < d)
    (v : Path d) (n : ℕ) {E : Set (Space d)} (hE : MeasurableSet E)
    {t : ℝ} (hlo : (volume (E ∩ pathHistory v n)).toReal ≤ t)
    (hhi : t ≤ (volume (E ∩ pathHistory v (n + 1))).toReal) :
    ∃ r ∈ Icc (0 : ℝ) (dist (v n) (v (n + 1))),
      (volume (E ∩ pathHistory v n)).toReal +
        (volume (ball (v n) r ∩ (E \ closure (pathHistory v n)))).toReal = t := by
  let f := fun r : ℝ => (volume (E ∩ pathHistory v n)).toReal +
    (volume (ball (v n) r ∩ (E \ closure (pathHistory v n)))).toReal
  have hf : Continuous f := continuous_const.add
    (continuous_marked_ball_volume_toReal hd (v n) (hE.diff isClosed_closure.measurableSet))
  have hzero : f 0 = (volume (E ∩ pathHistory v n)).toReal := by simp [f]
  have hend : f (dist (v n) (v (n + 1))) = (volume (E ∩ pathHistory v (n + 1))).toReal :=
    (local_pathHistory_volume_increment_toReal hd v n hE).symm
  have ht : t ∈ Icc (f 0) (f (dist (v n) (v (n + 1)))) := by rw [hzero, hend]; exact ⟨hlo, hhi⟩
  exact intermediate_value_Icc dist_nonneg hf.continuousOn ht

end Capacity
