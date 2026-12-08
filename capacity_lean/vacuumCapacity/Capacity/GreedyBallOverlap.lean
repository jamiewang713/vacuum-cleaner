import Capacity.ExplorationGeometry

/-! Exponentially small overlap with old step balls, derived from greedy
minimality. The radius cap is a condition on a finite path event, not a
model assumption. The comparison horizon is not unrestricted. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace Capacity

/-- A current ball meets an old ball in a ball with radius at most sqrt(3)/2
times the cutoff, when the old radius is at most the cutoff and its center
is at least its own radius away. The current ball is open. -/
theorem exterior_ball_inter_subset {d : ℕ} (u c : Space d) {ρ R : ℝ}
    (hρ : 0 < ρ) (hR : 0 ≤ R) (hcap : R ≤ ρ) (hout : R ≤ dist u c) :
    ball u ρ ∩ closedBall c R ⊆
      ball ((1 / 2 : ℝ) • (u + c)) ((Real.sqrt 3 / 2) * ρ) := by
  intro x hx
  have hxu : dist x u < ρ := hx.1
  have hxc : dist x c ≤ R := hx.2
  have hpar := parallelogram_law_with_norm ℝ (x - u) (x - c)
  have hsum : x - u + (x - c) =
      (2 : ℝ) • (x - (1 / 2 : ℝ) • (u + c)) := by module
  have hsub : x - u - (x - c) = c - u := by abel
  rw [hsum, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hpar
  have hxusq : dist x u ^ 2 < ρ ^ 2 := by
    nlinarith [dist_nonneg (x := x) (y := u)]
  have hxcsq : dist x c ^ 2 ≤ R ^ 2 :=
    pow_le_pow_left₀ dist_nonneg hxc 2
  have hRsq : R ^ 2 ≤ dist u c ^ 2 := pow_le_pow_left₀ hR hout 2
  have hRc : R ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hR hcap 2
  simp only [dist_eq_norm] at hxusq hxcsq hRsq
  rw [norm_sub_rev c u] at hpar
  have hmid : 4 * ‖x - (1 / 2 : ℝ) • (u + c)‖ ^ 2 < 3 * ρ ^ 2 := by
    by_cases hD : dist u c ≤ ρ
    · have hDs := pow_le_pow_left₀ dist_nonneg hD 2
      simp only [dist_eq_norm] at hDs
      nlinarith
    · have hDs := pow_le_pow_left₀ hρ.le (le_of_not_ge hD) 2
      simp only [dist_eq_norm] at hDs
      nlinarith
  have hsqrt := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hrad : 0 < Real.sqrt 3 / 2 * ρ := by positivity
  change ‖x - (1 / 2 : ℝ) • (u + c)‖ < Real.sqrt 3 / 2 * ρ
  nlinarith [sq_nonneg (‖x - (1 / 2 : ℝ) • (u + c)‖ - Real.sqrt 3 / 2 * ρ)]

theorem exterior_ball_overlap_volume {d : ℕ} (u c : Space d) {ρ R : ℝ}
    (hρ : 0 < ρ) (hR : 0 ≤ R) (hcap : R ≤ ρ) (hout : R ≤ dist u c) :
    volume (ball u ρ ∩ closedBall c R) ≤
      ENNReal.ofReal (Real.sqrt 3 / 2) ^ d * volume (ball (0 : Space d) ρ) := by
  have h := measure_mono (μ := volume) (exterior_ball_inter_subset u c hρ hR hcap hout)
  rw [Measure.addHaar_ball_mul_of_pos volume _ (by positivity : 0 < Real.sqrt 3 / 2),
    finrank_euclideanSpace] at h
  simpa only [Fintype.card_fin,
    ENNReal.ofReal_pow (by positivity : 0 ≤ Real.sqrt 3 / 2)] using h

/-- Every future selected point lies outside each old open step ball. -/
theorem greedy_old_radius_le_distance {d : ℕ} {S : Set (Space d)}
    (hlocal : LocallyFiniteConfiguration S) (hinfinite : S.Infinite)
    (start : Space d) {i n : ℕ} (hin : i < n) :
    dist (greedyPath S start i) (greedyPath S start (i + 1)) ≤
      dist (greedyPath S start n) (greedyPath S start i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hn := greedyPath_step_spec hlocal hinfinite start m
  have hfresh : greedyPath S start (m + 1) ∉ (walkState S start i).2 :=
    fun h => hn.2.1 (visited_mono S start (by omega) h)
  simpa only [dist_comm] using
    (greedyPath_step_spec hlocal hinfinite start i).2.2
      (greedyPath S start (m + 1)) ⟨hn.1, hfresh⟩

/-- The entire closed old history satisfies the same estimate with a factor
equal to the number of old steps. No separation of directions is assumed. -/
theorem greedy_closed_history_overlap {d : ℕ} (hd : 0 < d) {S : Set (Space d)}
    (hlocal : LocallyFiniteConfiguration S) (hinfinite : S.Infinite)
    (start : Space d) (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (hcap : ∀ i < n,
      dist (greedyPath S start i) (greedyPath S start (i + 1)) ≤ ρ) :
    volume (ball (greedyPath S start n) ρ ∩ closure (sweptHistory S start n)) ≤
      n * (ENNReal.ofReal (Real.sqrt 3 / 2) ^ d * volume (ball (0 : Space d) ρ)) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let W := greedyPath S start
  let C (i : ℕ) := closedBall (W i) (dist (W i) (W (i + 1)))
  have hclosed : closure (sweptHistory S start n) ⊆
      ((walkState S start n).2 : Set (Space d)) ∪ ⋃ i ∈ Finset.range n, C i := by
    apply closure_minimal ?_ ((walkState S start n).2.finite_toSet.isClosed.union
      (isClosed_biUnion_finset fun _ _ => isClosed_closedBall))
    rintro x (hv | hb)
    · exact Or.inl hv
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hb
      exact Or.inr (mem_iUnion₂.mpr ⟨i, hi, ball_subset_closedBall hxi⟩)
  have hsub : ball (W n) ρ ∩ closure (sweptHistory S start n) ⊆
      ((walkState S start n).2 : Set (Space d)) ∪
        ⋃ i ∈ Finset.range n, ball (W n) ρ ∩ C i := by
    rintro x ⟨hxb, hxh⟩
    rcases hclosed hxh with hv | hb
    · exact Or.inl hv
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hb
      exact Or.inr (mem_iUnion₂.mpr ⟨i, hi, hxb, hxi⟩)
  calc
    _ ≤ volume ((walkState S start n).2 : Set (Space d)) +
        volume (⋃ i ∈ Finset.range n, ball (W n) ρ ∩ C i) :=
      (measure_mono hsub).trans (measure_union_le _ _)
    _ = volume (⋃ i ∈ Finset.range n, ball (W n) ρ ∩ C i) := by
      rw [(walkState S start n).2.finite_toSet.measure_zero, zero_add]
    _ ≤ ∑ i ∈ Finset.range n, volume (ball (W n) ρ ∩ C i) :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ Finset.range n,
        ENNReal.ofReal (Real.sqrt 3 / 2) ^ d * volume (ball (0 : Space d) ρ) := by
      apply Finset.sum_le_sum
      intro i hi
      exact exterior_ball_overlap_volume (W n) (W i) hρ dist_nonneg
        (hcap i (Finset.mem_range.mp hi))
        (greedy_old_radius_le_distance hlocal hinfinite start (Finset.mem_range.mp hi))
    _ = _ := by simp

end Capacity
