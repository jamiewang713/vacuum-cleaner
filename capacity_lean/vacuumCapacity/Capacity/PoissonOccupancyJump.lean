import Capacity.PoissonWindowTilt
import Capacity.FinitePoissonExit

/-! Jump bounds from deterministic-window occupancy. Before the N-th search
at most N points (including the initial position) have been excluded. A ball
containing more than N dust points therefore prevents a long next jump.
No relaxation, H1, H2, or fresh-volume premise is used. -/

noncomputable section
open MeasureTheory Set Metric ProbabilityTheory
open scoped Classical ENNReal

namespace Capacity

theorem UnitPoissonCountLaw.window_count_lower_tail
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (E : PoissonWindow d) (N : ℕ) :
    μ {ω | configurationCount E (config ω) ≤ N} ≤
      ENNReal.ofReal ((2 : ℝ) ^ N * Real.exp (-(volume E.1).toReal / 2)) := by
  let := hProcess.isProbabilityMeasure
  let c := Real.exp ((volume E.1).toReal / 2) * (1 / 2 : ℝ) ^ N
  have hc : 0 < c := by dsimp [c]; positivity
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (fun ω => windowTilt_nonneg E (config ω)))
    (hProcess.integrable_windowTilt E) c
  rw [hProcess.integral_windowTilt E] at hmark
  have hsub : {ω | configurationCount E (config ω) ≤ N} ⊆
      {ω | c ≤ windowTilt E (config ω)} := by
    intro ω hω
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hω)
      (Real.exp_pos _).le
  apply (ENNReal.toReal_le_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal (by positivity)]
  calc
    _ ≤ μ.real {ω | c ≤ windowTilt E (config ω)} := measureReal_mono hsub
    _ ≤ 1 / c := (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using hmark)
    _ = _ := by simp [c, one_div, mul_inv_rev, inv_pow, Real.exp_neg, neg_div]

theorem visited_card_le {d : ℕ} (S : Set (Space d)) (start : Space d) (n : ℕ) :
    (walkState S start n).2.card ≤ n + 1 := by
  rw [visited_eq_path_image]
  exact Finset.card_image_le.trans_eq (Finset.card_range _)

/-- Any deterministic window inside a long search ball contains only points
already collected by this time. The swept history is not discarded. -/
theorem configurationCount_le_of_long_search {d : ℕ} (q : Configuration d)
    (hi : q.1.Infinite) (start : Space d) (n : ℕ) (E : PoissonWindow d)
    {J : ℝ} (hE : E.1 ⊆ ball (greedyPath q.1 start n) J)
    (hjump : J ≤ dist (greedyPath q.1 start n) (greedyPath q.1 start (n + 1))) :
    configurationCount E q ≤ n + 1 := by
  have hs : q.1 ∩ E.1 ⊆ ((walkState q.1 start n).2 : Set (Space d)) := by
    intro z hz
    exact no_unvisited_point_in_step_ball q.2 hi start n hz.1
      ((ball_subset_ball hjump) (hE hz.2))
  exact (Set.ncard_le_ncard hs (Finset.finite_toSet _)).trans
    (by simpa only [Set.ncard_coe_finset] using visited_card_le q.1 start n)

theorem greedy_steps_lt_of_cover_occupancy
    {d : ℕ} (q : Configuration d) (hi : q.1.Infinite) (start : Space d)
    (N : ℕ) {J : ℝ} (hJ : 0 < J) {ι : Type*} (I : Finset ι) (E : ι → PoissonWindow d)
    (hcover : ∀ z ∈ closedBall start ((N : ℝ) * J), ∃ i ∈ I, (E i).1 ⊆ ball z J)
    (hcount : ∀ i ∈ I, N < configurationCount (E i) q) :
    ∀ n < N, dist (greedyPath q.1 start n) (greedyPath q.1 start (n + 1)) < J := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      have hprev : ∀ j < n, dist (greedyPath q.1 start j)
          (greedyPath q.1 start (j + 1)) ≤ J := fun j hj => (ih j hj (hj.trans hn)).le
      have hdist : dist (greedyPath q.1 start n) start ≤ (N : ℝ) * J := by
        have h := dist_le_steps_mul (greedyPath q.1 start) hprev (Nat.zero_le n) le_rfl
        simp only [Nat.sub_zero, greedyPath_zero] at h
        exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn.le) hJ.le)
      obtain ⟨i, hiI, hiE⟩ := hcover _ hdist
      by_contra hlong
      have hc := configurationCount_le_of_long_search q hi start n (E i) hiE (le_of_not_gt hlong)
      exact (not_lt_of_ge (hc.trans (by omega))) (hcount i hiI)

/-- A finite deterministic spatial covering controls all jumps through N.
The covering windows need not be disjoint. -/
theorem UnitPoissonCountLaw.finite_jump_le_cover_occupancy
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (start : Space d) (N : ℕ) {J : ℝ} (hJ : 0 < J)
    {ι : Type*} (I : Finset ι) (E : ι → PoissonWindow d)
    (hcover : ∀ z ∈ closedBall start ((N : ℝ) * J), ∃ i ∈ I, (E i).1 ⊆ ball z J) :
    poissonGreedyLaw μ config start (finiteJumpEvent N J) ≤
      ∑ i ∈ I, ENNReal.ofReal ((2 : ℝ) ^ N * Real.exp (-(volume (E i).1).toReal / 2)) := by
  have hsub : {ω | greedyPath (config ω).1 start ∈ finiteJumpEvent N J} ≤ᵐ[μ]
      ⋃ i ∈ I, {ω | configurationCount (E i) (config ω) ≤ N} := by
    filter_upwards [hProcess.ae_infinite hd] with ω hi
    intro hw
    by_contra hbad
    have hcount : ∀ i ∈ I, N < configurationCount (E i) (config ω) := by
      intro i hiI
      by_contra h
      exact hbad (mem_iUnion₂.mpr ⟨i, hiI, le_of_not_gt h⟩)
    obtain ⟨n, hn, hjump⟩ := hw
    exact (not_lt_of_ge hjump)
      (greedy_steps_lt_of_cover_occupancy (config ω) hi start N hJ I E hcover hcount n hn)
  have hlaw : μ {ω | greedyPath (config ω).1 start ∈ finiteJumpEvent N J} =
      poissonGreedyLaw μ config start (finiteJumpEvent N J) :=
    (hProcess.greedyPath_hasLaw start).measure_eq (measurableSet_finiteJumpEvent N J)
  rw [← hlaw]
  exact (measure_mono_ae hsub).trans ((measure_biUnion_finset_le _ _).trans
    (Finset.sum_le_sum (fun i _ => hProcess.window_count_lower_tail (E i) N)))

end Capacity
