import Capacity.DemonGeometricMeasurability
import Capacity.GreedyBallOverlap

/-! Local volume bounds count nearby search centers, including centers
outside the demon's domain. Endpoints lie outside every earlier search ball.
The radius cap is a displayed geometric condition, not a model assumption. -/

noncomputable section
open MeasureTheory Set Metric
open scoped Classical ENNReal

namespace Capacity.Demon

theorem closed_history_inter_le_sum {d : ℕ} (hd : 0 < d) (r : Record d)
    (A : Set (Space d)) (n : ℕ) :
    volume (A ∩ closure (history r n)) ≤
      ∑ i ∈ Finset.range n, volume (A ∩ closedBall (r.1 i) (dist (r.1 i) (r.2 (i + 1)))) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  induction n with
  | zero =>
      simp only [history, isClosed_singleton.closure_eq, Finset.range_zero, Finset.sum_empty]
      exact (measure_mono inter_subset_right).trans (by simp)
  | succ n ih =>
      have hcl : closure (history r (n + 1)) ⊆ closure (history r n) ∪
          ({r.2 (n + 1)} ∪ closedBall (r.1 n) (dist (r.1 n) (r.2 (n + 1)))) := by
        apply closure_minimal ?_ (isClosed_closure.union (isClosed_singleton.union isClosed_closedBall))
        rintro x (hx | hx | hx | hx)
        · exact Or.inl (subset_closure hx)
        · exact Or.inr (Or.inl hx)
        · have hxc : x = r.1 n := hx
          subst x
          exact Or.inr (Or.inr (mem_closedBall_self dist_nonneg))
        · exact Or.inr (Or.inr (ball_subset_closedBall hx))
      have hsub : A ∩ closure (history r (n + 1)) ⊆ (A ∩ closure (history r n)) ∪
          ({r.2 (n + 1)} ∪ (A ∩ closedBall (r.1 n) (dist (r.1 n) (r.2 (n + 1))))) := by
        rintro x ⟨ha, hx⟩
        rcases hcl hx with hx | hx | hx
        · exact Or.inl ⟨ha, hx⟩
        · exact Or.inr (Or.inl hx)
        · exact Or.inr (Or.inr ⟨ha, hx⟩)
      calc
        _ ≤ volume (A ∩ closure (history r n)) +
            (volume {r.2 (n + 1)} + volume (A ∩ closedBall (r.1 n) (dist (r.1 n) (r.2 (n + 1))))) :=
          (measure_mono hsub).trans ((measure_union_le _ _).trans
            (add_le_add le_rfl (measure_union_le _ _)))
        _ ≤ _ := by simpa only [measure_singleton, zero_add, Finset.sum_range_succ] using
          add_le_add ih (le_refl (volume (A ∩ closedBall (r.1 n) (dist (r.1 n) (r.2 (n + 1))))))

def nearSearchCenters {d : ℕ} (r : Record d) (n : ℕ) (u : Space d) (L : ℝ) : Finset ℕ :=
  (Finset.range n).filter (fun i => dist u (r.1 i) < L)

theorem history_diagonal {d : ℕ} (w : Path d) (n : ℕ) : history (w, w) n = pathHistory w n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [history, pathHistory, ih]

theorem nearSearchCenters_card_le {d : ℕ} (r : Record d) (n : ℕ) (u : Space d) (L : ℝ) :
    (nearSearchCenters r n u L).card ≤ n :=
  (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range n)

theorem ball_inter_closedBall_eq_empty_of_far {d : ℕ} (u c : Space d) {L ρ R : ℝ}
    (hR : R ≤ ρ) (hfar : L + ρ ≤ dist u c) : ball u L ∩ closedBall c R = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro z ⟨hz, hzc⟩
  have hzu : dist u z < L := by simpa only [mem_ball, dist_comm] using hz
  have hzc' : dist z c ≤ R := hzc
  have htri := dist_triangle u z c
  linarith

theorem closed_history_local_sum {d : ℕ} (hd : 0 < d) (r : Record d)
    (n : ℕ) (u : Space d) (L ρ : ℝ)
    (hcap : ∀ i < n, dist (r.1 i) (r.2 (i + 1)) ≤ ρ) :
    volume (ball u L ∩ closure (history r n)) ≤
      ∑ i ∈ nearSearchCenters r n u (L + ρ),
        volume (ball u L ∩ closedBall (r.1 i) (dist (r.1 i) (r.2 (i + 1)))) := by
  apply (closed_history_inter_le_sum hd r (ball u L) n).trans_eq
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i hi hni
  have hfar : L + ρ ≤ dist u (r.1 i) := by
    apply le_of_not_gt
    intro h
    exact hni (Finset.mem_filter.mpr ⟨hi, h⟩)
  rw [ball_inter_closedBall_eq_empty_of_far u (r.1 i)
    (hcap i (Finset.mem_range.mp hi)) hfar, measure_empty]

theorem closed_history_local_volume_le {d : ℕ} (hd : 0 < d) (r : Record d)
    (n : ℕ) (u : Space d) (L ρ : ℝ)
    (hcap : ∀ i < n, dist (r.1 i) (r.2 (i + 1)) ≤ ρ) :
    volume (ball u L ∩ closure (history r n)) ≤
      (nearSearchCenters r n u (L + ρ)).card * volume (ball (0 : Space d) ρ) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  apply (closed_history_local_sum hd r n u L ρ hcap).trans
  calc
    _ ≤ ∑ _i ∈ nearSearchCenters r n u (L + ρ), volume (ball (0 : Space d) ρ) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      calc
        _ ≤ volume (closedBall (r.1 i) ρ) :=
          measure_mono (inter_subset_right.trans (closedBall_subset_closedBall (hcap i hi')))
        _ = _ := by rw [Measure.addHaar_closedBall_eq_addHaar_ball, Measure.addHaar_ball_center]
    _ = _ := by simp

theorem closed_history_local_overlap_le {d : ℕ} (hd : 0 < d) (r : Record d)
    (n : ℕ) (u : Space d) {ρ : ℝ} (hρ : 0 < ρ)
    (hcap : ∀ i < n, dist (r.1 i) (r.2 (i + 1)) ≤ ρ)
    (hout : ∀ i < n, dist (r.1 i) (r.2 (i + 1)) ≤ dist u (r.1 i)) :
    volume (ball u ρ ∩ closure (history r n)) ≤
      (nearSearchCenters r n u (2 * ρ)).card *
        (ENNReal.ofReal (Real.sqrt 3 / 2) ^ d * volume (ball (0 : Space d) ρ)) := by
  have h := closed_history_local_sum hd r n u ρ ρ hcap
  rw [← two_mul] at h
  apply h.trans
  calc
    _ ≤ ∑ _i ∈ nearSearchCenters r n u (2 * ρ),
        ENNReal.ofReal (Real.sqrt 3 / 2) ^ d * volume (ball (0 : Space d) ρ) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      exact exterior_ball_overlap_volume u (r.1 i) hρ dist_nonneg (hcap i hi') (hout i hi')
    _ = _ := by simp

variable {d : ℕ} {D : Set (Space d)} {E : Type*} [MeasurableSpace E]

theorem record_endpoint_le (S : Set (Space d)) (π : Policy d D E) (e : E)
    (start : Space d) {j n : ℕ} (hjn : j ≤ n) :
    (record S π e start n).2 j = path S π e start j := by
  have h := congrArg (fun r : Record d => r.2 j) (observed_record_le S π e start hjn)
  simpa only [observed, min_eq_left hjn, min_self, path] using h

theorem record_center_lt (S : Set (Space d)) (π : Policy d D E) (e : E)
    (start : Space d) {i n : ℕ} (hin : i < n) :
    (record S π e start n).1 i = center π i e (record S π e start i) := by
  have h := congrArg (fun r : Record d => r.1 i)
    (observed_record_le S π e start (show i + 1 ≤ n by omega))
  simpa only [observed, if_pos (show i < i + 1 by omega), record_succ_center] using h

theorem record_old_radius_le_distance {S : Set (Space d)}
    (hl : LocallyFiniteConfiguration S) (hi : S.Infinite) (π : Policy d D E)
    (e : E) (start : Space d) {i n : ℕ} (hin : i < n) :
    dist ((record S π e start n).1 i) ((record S π e start n).2 (i + 1)) ≤
      dist ((record S π e start n).2 n) ((record S π e start n).1 i) := by
  rw [record_center_lt S π e start hin, record_endpoint_le S π e start (by omega),
    record_endpoint_le S π e start le_rfl]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hf := path_succ_fresh hl hi π e start m
  have hn : path S π e start (m + 1) ∉ swept S π e start i :=
    fun h => hf.2 (swept_mono S π e start (by omega) h)
  have h := (next_spec hl hi π i e (record S π e start i)).2
    (path S π e start (m + 1)) ⟨hf.1, hn⟩
  simpa only [← path_succ, dist_comm] using h

theorem swept_local_overlap_le {S : Set (Space d)} (hd : 0 < d)
    (hl : LocallyFiniteConfiguration S) (hi : S.Infinite) (π : Policy d D E)
    (e : E) (start : Space d) (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (hcap : ∀ i < n, dist ((record S π e start n).1 i) ((record S π e start n).2 (i + 1)) ≤ ρ) :
    volume (ball (path S π e start n) ρ ∩ closure (swept S π e start n)) ≤
      (nearSearchCenters (record S π e start n) n (path S π e start n) (2 * ρ)).card *
        (ENNReal.ofReal (Real.sqrt 3 / 2) ^ d * volume (ball (0 : Space d) ρ)) :=
  closed_history_local_overlap_le hd _ n _ hρ hcap (fun _ hin =>
    record_old_radius_le_distance hl hi π e start hin)

end Capacity.Demon
