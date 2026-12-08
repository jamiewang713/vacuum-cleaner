import Paper62.LandingDensity
import Capacity.GreedyBallOverlap
import Capacity.SparseSetAvoidance928

/-! Multiplicity-counted sparsity and the one-query overlap estimate in §4.1.
All volumes in the conclusion are in physical coordinates. -/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

namespace Capacity.Paper62

/-- The occupancy clause of Proposition 2.1 through `N`, in units of length `a`.
Counting time indices retains repeated visits to a point. -/
def sparsePositions {d : ℕ} (a H : ℝ) (W : Path d) (N : ℕ) : Prop :=
  ∀ (x : Space d) (u : ℝ), 1 ≤ u →
    (((Finset.range (N+1)).filter (fun i => dist (W i) x < u*a)).card : ℝ) ≤ H*u^4

/-- Sparsity through a finite time is closed in path space. The open search
balls permit simultaneous perturbation of the finitely many witness visits
at a violating center and radius. -/
theorem isClosed_sparsePositions {d : ℕ} (a H : ℝ) (n : ℕ) :
    IsClosed {W : Path d | sparsePositions a H W n} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro W hW
  change ¬(∀ x u, 1 ≤ u → _) at hW
  push Not at hW
  obtain ⟨x,u,hu,hcount⟩ := hW
  let I := (Finset.range (n+1)).filter (fun i => dist (W i) x < u*a)
  have hopen (i : ℕ) : IsOpen {v : Path d | dist (v i) x < u*a} :=
    isOpen_lt ((continuous_apply i).dist continuous_const) continuous_const
  have hnb : ∀ᶠ v : Path d in 𝓝 W, ∀ i ∈ I, dist (v i) x < u*a := by
    refine (Filter.eventually_all_finset I).mpr (fun i hi => ?_)
    exact (hopen i).mem_nhds (Finset.mem_filter.mp hi).2
  filter_upwards [hnb] with v hv
  intro h
  have hsub : I ⊆ (Finset.range (n+1)).filter (fun i => dist (v i) x < u*a) :=
    fun i hi => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,hv i hi⟩
  have hle : (I.card : ℝ) ≤ _ := Nat.cast_le.mpr (Finset.card_le_card hsub)
  exact hcount.not_ge (hle.trans (h x u hu))

theorem openSearchHistory_eq_union {d : ℕ} (W : Path d) (n : ℕ) :
    openSearchHistory W n = ⋃ i ∈ Finset.range n, ball (W i) (dist (W i) (W (i+1))) := by
  induction n with
  | zero => simp [openSearchHistory]
  | succ n ih => simp [openSearchHistory, ih, Finset.range_add_one, union_comm]

/-- From any point outside a sparse history, the volume of old territory
in range of a capped query decays exponentially per participating center. -/
theorem sparse_ball_overlap_le {d : ℕ} (hd : 0 < d) (W : Path d) {N t : ℕ}
    (ht : t ≤ N) {H : ℝ} (hs : sparsePositions (unitVolumeRadius d) H W N)
    (hc : ∀ i < t, dist (W i) (W (i+1)) ≤ 1.05 * unitVolumeRadius d)
    (x : Space d) (hout : x ∉ openSearchHistory W t) :
    volume (ball x (1.05 * unitVolumeRadius d) ∩ openSearchHistory W t) ≤
      ENNReal.ofReal (H * (2.1 : ℝ)^4 * (1.05 * Real.sqrt 3 / 2)^d) := by
  let a := unitVolumeRadius d
  let r := 1.05*a
  have hr : 0 < r := mul_pos (by norm_num) (unitVolumeRadius_pos d)
  let I := (Finset.range t).filter (fun i => dist (W i) x < 2.1*a)
  let L (i : ℕ) := ball x r ∩ closedBall (W i) (dist (W i) (W (i+1)))
  have hcard : (I.card : ℝ) ≤ H*2.1^4 := by
    apply le_trans _ (hs x 2.1 (by norm_num))
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _
      (Finset.range_mono (show t ≤ N+1 by omega)))
  have hsub : ball x r ∩ openSearchHistory W t ⊆ ⋃ i ∈ I, L i := by
    rintro y ⟨hy, hyold⟩
    rw [openSearchHistory_eq_union] at hyold
    obtain ⟨i, hit, hyi⟩ := mem_iUnion₂.mp hyold
    have hi' : i < t := Finset.mem_range.mp hit
    have hb : dist y x < r := hy
    have hb' : dist y (W i) < r := (mem_ball.mp hyi).trans_le (hc i hi')
    have hnear : dist (W i) x < 2.1*a := by
      have htri := dist_triangle (W i) y x
      rw [dist_comm (W i) y] at htri
      dsimp [r] at hb hb'
      linarith
    exact mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨hit, hnear⟩, hb, ball_subset_closedBall hyi⟩
  have hball : volume (ball (0 : Space d) r) = ENNReal.ofReal (1.05^d) := by
    rw [show r = 1.05 * unitVolumeRadius d from rfl, Measure.addHaar_ball_mul_of_pos volume _
      (by norm_num : (0 : ℝ) < 1.05), finrank_euclideanSpace_fin, volume_ball_unitVolumeRadius hd,
      mul_one]
  have hlens (i : ℕ) (hiI : i ∈ I) :
      volume (L i) ≤ ENNReal.ofReal ((1.05 * Real.sqrt 3 / 2)^d) := by
    have hit : i < t := Finset.mem_range.mp (Finset.mem_filter.mp hiI).1
    have hsep : dist (W i) (W (i+1)) ≤ dist x (W i) := by
      apply le_of_not_gt
      intro hmem
      apply hout
      rw [openSearchHistory_eq_union]
      exact mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hit, hmem⟩
    have h := exterior_ball_overlap_volume x (W i) hr dist_nonneg (hc i hit) hsep
    rw [hball, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← mul_pow] at h
    convert h using 1
    congr 2
    ring
  have hsum := (measure_mono (μ := volume) hsub).trans
    ((measure_biUnion_finset_le I L).trans (Finset.sum_le_sum hlens))
  have hmeasure : volume (ball x r ∩ openSearchHistory W t) ≤
      ENNReal.ofReal (I.card * (1.05 * Real.sqrt 3 / 2)^d) := by
    simpa [ENNReal.ofReal_mul, nsmul_eq_mul] using hsum
  exact hmeasure.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard (by positivity)))

/-- Explicit one-query overshoot at any cut along a greedy run. -/
theorem sparse_query_overlap_le {d : ℕ} (hd : 0 < d) {S : Set (Space d)}
    (hl : LocallyFiniteConfiguration S) (hi : S.Infinite) (start : Space d) {N n t : ℕ}
    (ht : t ≤ n) (hn : n < N) {H : ℝ}
    (hs : sparsePositions (unitVolumeRadius d) H (greedyPath S start) N)
    (hc : ∀ i < N, dist (greedyPath S start i) (greedyPath S start (i+1)) ≤
      1.05 * unitVolumeRadius d) :
    volume.real (stepBall S start n ∩ openSearchHistory (greedyPath S start) t) ≤
      H * (2.1 : ℝ)^4 * (1.05 * Real.sqrt 3 / 2)^d := by
  let W := greedyPath S start
  have hout : W n ∉ openSearchHistory W t := by
    rw [openSearchHistory_eq_union]
    intro h
    obtain ⟨i, hi', hy⟩ := mem_iUnion₂.mp h
    exact (mem_ball.mp hy).not_ge
      (greedy_old_radius_le_distance hl hi start ((Finset.mem_range.mp hi').trans_le ht))
  have h := sparse_ball_overlap_le hd W (ht.trans hn.le) hs
    (fun i hi' => hc i (by omega)) (W n) hout
  have hsub : stepBall S start n ∩ openSearchHistory W t ⊆
      ball (W n) (1.05 * unitVolumeRadius d) ∩ openSearchHistory W t :=
    inter_subset_inter_left _ (ball_subset_ball (hc n hn))
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hsub).trans h)
  have hH : 0 ≤ H := by
    have h' := hs start 1 le_rfl
    simpa using (Nat.cast_nonneg _).trans h'
  rwa [ENNReal.toReal_ofReal (by positivity)] at hreal

/-- The old volume swept in a single query is less than one, uniformly over
all finite horizons, when the jumps and occupation satisfy Proposition 2.1. -/
theorem sparse_query_overlap_lt_one :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ᶠ d : ℕ in atTop, ∀ h₁ : ℝ, h₁ ≤ h₀ →
      ∀ {S : Set (Space d)}, LocallyFiniteConfiguration S → S.Infinite →
      ∀ (start : Space d) {N n t : ℕ}, t ≤ n → n < N →
      sparsePositions (unitVolumeRadius d) (Real.exp (h₁*d)) (greedyPath S start) N →
      (∀ i < N, dist (greedyPath S start i) (greedyPath S start (i+1)) ≤
        1.05 * unitVolumeRadius d) →
      volume.real (stepBall S start n ∩ openSearchHistory (greedyPath S start) t) < 1 := by
  refine ⟨Real.log 1.01, Real.log_pos (by norm_num), ?_⟩
  have hdecay : Tendsto (fun d : ℕ => (2.1 : ℝ)^4 * 0.93^d) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 0.93)
      (by norm_num : (0.93 : ℝ) < 1)).const_mul ((2.1 : ℝ)^4)
  filter_upwards [eventually_ge_atTop 1, hdecay.eventually_lt_const (by norm_num : (0 : ℝ) < 1)]
    with d hd hsmall
  intro h₁ hh S hl hi start N n t ht hn hs hc
  apply (sparse_query_overlap_le hd hl hi start ht hn hs hc).trans_lt
  have hexp : Real.exp h₁ ≤ 1.01 := by
    simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 1.01)] using Real.exp_le_exp.mpr hh
  have hbase : Real.exp h₁ * (1.05 * Real.sqrt 3 / 2) ≤ 0.93 := by
    have hroot : Real.sqrt 3 ≤ 1.74 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), sq_nonneg (Real.sqrt 3 - 1.74)]
    calc
      _ ≤ (1.01 : ℝ) * (1.05 * 1.74 / 2) := by gcongr
      _ ≤ _ := by norm_num
  rw [mul_comm h₁, Real.exp_nat_mul]
  calc
    _ = (2.1 : ℝ)^4 * (Real.exp h₁ * (1.05 * Real.sqrt 3 / 2))^d := by ring
    _ ≤ 2.1^4 * 0.93^d := by gcongr
    _ < 1 := hsmall

end Capacity.Paper62
