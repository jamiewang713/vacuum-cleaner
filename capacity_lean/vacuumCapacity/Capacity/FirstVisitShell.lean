import Capacity.PathHistory
import Capacity.CellGeometry

/-! The shell needed by Lemma 5 at a first visit to a ball.
Every earlier exploration-ball center is outside the ball. A deep penetration
would contain a smaller ball whose volume exceeds the active-cell budget.
The first-visit restriction is essential to this geometric argument. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace Capacity

theorem outside_ball_penetration_contains_ball {d : ℕ} (y c : Space d)
    {r L R : ℝ} (hr : 0 < r) (hrL : 2 * r ≤ L) (hc : L ≤ dist c y)
    (hpen : (closedBall c R ∩ ball y (L - 2 * r)).Nonempty) :
    ∃ b : Space d, ball b r ⊆ ball y L ∩ ball c R := by
  obtain ⟨x, hxc, hxy⟩ := hpen
  have hD : 0 < dist c y := by linarith
  have hreach : dist c y < R + L - 2 * r := by
    have ht := dist_triangle c x y
    have hxR : dist x c ≤ R := hxc
    have hxL : dist x y < L - 2 * r := hxy
    rw [dist_comm c x] at ht
    linarith
  let t := (L - r) / dist c y
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hD.le
  have ht1 : t ≤ 1 := (div_le_one hD).mpr (by linarith)
  have hmul : t * dist c y = L - r := div_mul_cancel₀ _ hD.ne'
  let b := y + t • (c - y)
  have hby : dist b y = L - r := by
    simpa only [b, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg ht0] using hmul
  have hbc : dist b c = dist c y - L + r := by
    have he : b - c = (t - 1) • (c - y) := by dsimp [b]; module
    rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr ht1)]
    change -(t - 1) * dist c y = _
    nlinarith only [hmul]
  refine ⟨b, ?_⟩
  intro z hz
  have hzb : dist z b < r := hz
  constructor
  · change dist z y < L
    have ht := dist_triangle z b y
    rw [hby] at ht
    linarith
  · change dist z c < R
    have ht := dist_triangle z b c
    rw [hbc] at ht
    linarith

theorem outside_ball_small_intersection_shell {d : ℕ} (y c : Space d)
    {r L R : ℝ} (hr : 0 < r) (hrL : 2 * r ≤ L) (hc : L ≤ dist c y)
    (hrvol : (1 / 4 : ℝ≥0∞) < volume (ball (0 : Space d) r))
    (hvol : volume (ball y L ∩ ball c R) ≤ 1 / 4) :
    closedBall c R ⊆ (ball y (L - 2 * r))ᶜ := by
  intro x hx hdeep
  obtain ⟨b, hb⟩ := outside_ball_penetration_contains_ball y c hr hrL hc ⟨x, hx, hdeep⟩
  have hm := (measure_mono (μ := volume) hb).trans hvol
  rw [Measure.addHaar_ball_center volume b] at hm
  exact (not_lt_of_ge hm) hrvol

/-- No Poisson or escape-weight assumption is needed. All earlier centers
are outside B(y,L), and the actual swept-volume bound forces the whole
closed history into the outer 2r shell (or outside B(y,L)). -/
theorem first_visit_closed_history_shell {d : ℕ} (v : Path d) (y : Space d)
    {n : ℕ} (hn : 1 ≤ n) {r L : ℝ} (hr : 0 < r) (hrL : 2 * r ≤ L)
    (hrvol : (1 / 4 : ℝ≥0∞) < volume (ball (0 : Space d) r))
    (hfirst : ∀ j < n, v j ∉ ball y L)
    (hvol : volume (ball y L ∩ pathHistory v n) ≤ 1 / 4) :
    closure (pathHistory v n) ⊆ (ball y (L - 2 * r))ᶜ := by
  have hmono : Monotone (pathHistory v) :=
    monotone_nat_of_le_succ (fun _ ↦ subset_union_left)
  have hballs (j : ℕ) (hj : j < n) :
      closedBall (v j) (dist (v j) (v (j + 1))) ⊆ (ball y (L - 2 * r))ᶜ := by
    have hsub : ball (v j) (dist (v j) (v (j + 1))) ⊆ pathHistory v n :=
      (show ball (v j) (dist (v j) (v (j + 1))) ⊆ pathHistory v (j + 1) from
        fun _ hx ↦ Or.inr (Or.inr (Or.inr hx))).trans (hmono (by omega))
    exact outside_ball_small_intersection_shell y (v j) hr hrL
      (le_of_not_gt (hfirst j hj)) hrvol
      ((measure_mono (μ := volume) (inter_subset_inter_right _ hsub)).trans hvol)
  have hbase : v 0 ∉ ball y (L - 2 * r) :=
    fun h ↦ hfirst 0 (by omega) (ball_subset_ball (by linarith) h)
  have hsub (j : ℕ) (hj : j ≤ n) : pathHistory v j ⊆ (ball y (L - 2 * r))ᶜ := by
    induction j with
    | zero => simpa only [pathHistory, singleton_subset_iff, mem_compl_iff] using hbase
    | succ j ih =>
      have hb := hballs j (by omega)
      refine union_subset (ih (by omega)) (union_subset ?_ (union_subset ?_ ?_))
      · apply singleton_subset_iff.mpr
        apply hb
        simp only [mem_closedBall, dist_comm (v (j + 1)), le_refl]
      · exact singleton_subset_iff.mpr (hb (mem_closedBall_self dist_nonneg))
      · exact ball_subset_closedBall.trans hb
  exact closure_minimal (hsub n le_rfl) isOpen_ball.isClosed_compl

/-- K=2 is uniform in dimension: a radius sqrt(d) ball contains a unit cube. -/
theorem first_visit_shell_radius_volume {d : ℕ} (hd : 0 < d) :
    (1 / 4 : ℝ≥0∞) < volume (ball (0 : Space d) (Real.sqrt d)) := by
  have hsub : closedCube (0 : Space d) 1 ⊆ ball 0 (Real.sqrt d) :=
    fun _ hx ↦ dist_lt_sqrt_dim_of_coordinates hd hx
  have hm := measure_mono (μ := volume) hsub
  rw [closedCube_volume _ (by norm_num : (0 : ℝ) ≤ 1)] at hm
  norm_num at hm
  exact (by norm_num : (1 / 4 : ℝ≥0∞) < 1).trans_le hm

end Capacity
