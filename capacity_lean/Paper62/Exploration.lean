import Capacity.ExplorationGeometry
import Capacity.SparseSetAvoidance928

/-! Pathwise estimates in (1.3). The library's swept set also records the
finite list of visited points, whose volume vanishes in positive dimension. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace Capacity.Paper62

/-- The sum of newly swept volumes through query count `n`, in physical units. -/
def freshVolumeSum {d : ℕ} (S : Set (Space d)) (start : Space d) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, volume.real (stepBall S start i \ sweptHistory S start i)

theorem freshVolumeSum_eq {d : ℕ} (hd : 0 < d) (S : Set (Space d)) (start : Space d)
    (n : ℕ) : freshVolumeSum S start n = volume.real (sweptHistory S start n) := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  induction n with
  | zero => simp [freshVolumeSum, sweptHistory, walkState, Measure.real]
  | succ n ih =>
    rw [freshVolumeSum, Finset.sum_range_succ, ← freshVolumeSum, ih]
    simp only [Measure.real, sweptHistory_volume_succ hd,
      ENNReal.toReal_add (sweptHistory_bounded S start n).measure_lt_top.ne
        ((isBounded_ball.subset (sdiff_subset : stepBall S start n \ _ ⊆ _)).measure_lt_top).ne]

/-- Each search ball is contained in the full history at the observation time. -/
theorem jump_le_freshVolumeSum {d : ℕ} (hd : 0 < d) (S : Set (Space d))
    (start : Space d) {i n : ℕ} (hi : i < n) :
    dist (greedyPath S start i) (greedyPath S start (i + 1)) ≤
      unitVolumeRadius d * freshVolumeSum S start n ^ ((d : ℝ)⁻¹) := by
  rw [freshVolumeSum_eq hd]
  let u := greedyPath S start i
  let r := dist u (greedyPath S start (i + 1))
  have hr : 0 ≤ r := dist_nonneg
  let a := unitVolumeRadius d
  have ha : 0 < a := unitVolumeRadius_pos d
  have hsub : ball u r ⊆ sweptHistory S start n :=
    fun _ hz => Or.inr (mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hi, hz⟩)
  rcases hr.eq_or_lt with hzero | hrpos
  · change r ≤ _
    rw [← hzero]
    positivity
  have hscale := Measure.addHaar_ball_mul_of_pos volume u (div_pos hrpos ha) a
  rw [div_mul_cancel₀ r ha.ne', finrank_euclideanSpace, Fintype.card_fin,
    volume_ball_unitVolumeRadius hd, mul_one] at hscale
  have hvol := ENNReal.toReal_mono ((sweptHistory_bounded S start n).measure_lt_top).ne
    (measure_mono (μ := volume) hsub)
  rw [hscale, ENNReal.toReal_ofReal (pow_nonneg (div_nonneg hr ha.le) _)] at hvol
  have hroot := Real.rpow_le_rpow (pow_nonneg (div_nonneg hr ha.le) d) hvol
    (inv_nonneg.mpr (Nat.cast_nonneg d))
  rw [Real.pow_rpow_inv_natCast (div_nonneg hr ha.le) hd.ne'] at hroot
  exact (div_le_iff₀ ha).mp hroot |>.trans_eq (mul_comm _ _)

/-- The prefix displacement bound used in the small-slab part of Section 8. -/
theorem displacement_le_freshVolumeSum {d : ℕ} (hd : 0 < d) (S : Set (Space d))
    (start : Space d) {i n : ℕ} (hi : i ≤ n) :
    dist start (greedyPath S start i) ≤
      i * (unitVolumeRadius d * freshVolumeSum S start n ^ ((d : ℝ)⁻¹)) := by
  simpa using dist_le_range_sum_of_dist_le (f := greedyPath S start) i
    (fun hk => jump_le_freshVolumeSum hd S start (hk.trans_le hi))

end Capacity.Paper62
