import Capacity.PoissonOccupancyJump
import Capacity.BrownianRouteGeometry
import Mathlib.Data.Fintype.BigOperators

/-! An explicit covering for the unconditional occupancy jump estimate.
Its size is polynomial in the time horizon for each fixed dimension. -/

noncomputable section
open MeasureTheory Set Metric
open scoped Classical ENNReal

namespace Capacity

def occupancyGridIndices (d N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun _ => Finset.Icc (-((2 * d * N + 1 : ℕ) : ℤ)) ((2 * d * N + 1 : ℕ) : ℤ))

theorem occupancyGridIndices_card (d N : ℕ) :
    (occupancyGridIndices d N).card = (4 * d * N + 3) ^ d := by
  have hc : (Finset.Icc (-((2 * d * N + 1 : ℕ) : ℤ)) ((2 * d * N + 1 : ℕ) : ℤ)).card =
      4 * d * N + 3 := by
    rw [Int.card_Icc]
    have he : (((2 * d * N + 1 : ℕ) : ℤ) + 1 - -((2 * d * N + 1 : ℕ) : ℤ)) =
        ((4 * d * N + 3 : ℕ) : ℤ) := by push_cast; ring
    rw [he, Int.toNat_natCast]
  simp only [occupancyGridIndices, Fintype.card_piFinset, hc, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

def occupancyGridCenter {d : ℕ} (start : Space d) (J : ℝ) (k : Fin d → ℤ) : Space d :=
  start + WithLp.toLp 2 (fun i => J / (2 * (d : ℝ)) * (k i : ℝ))

def occupancyGridWindow {d : ℕ} (start : Space d) (J : ℝ) (k : Fin d → ℤ) : PoissonWindow d :=
  ⟨ball (occupancyGridCenter start J k) (J / 2), isOpen_ball.measurableSet, isBounded_ball⟩

theorem occupancyGrid_center_covers {d : ℕ} (hd : 0 < d) (start : Space d) (N : ℕ)
    {J : ℝ} (hJ : 0 < J) :
    ∀ z ∈ closedBall start ((N : ℝ) * J), ∃ k ∈ occupancyGridIndices d N,
      dist z (occupancyGridCenter start J k) ≤ J / 2 := by
  intro z hz
  let δ := J / (2 * (d : ℝ))
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδscale : (2 * (d : ℝ)) * δ = J := by dsimp [δ]; field_simp
  let k : Fin d → ℤ := fun i => ⌊(z i - start i) / δ⌋
  have hcoord (i : Fin d) : |z i - start i| ≤ (N : ℝ) * J := by
    have h := PiLp.norm_apply_le (z - start) i
    have hnorm : ‖z - start‖ ≤ (N : ℝ) * J := by simpa only [mem_closedBall, dist_eq_norm] using hz
    have hv : |z i - start i| ≤ ‖z - start‖ := by
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using h
    exact hv.trans hnorm
  have hscaled (i : Fin d) : |(z i - start i) / δ| ≤ 2 * (d : ℝ) * N := by
    rw [abs_div, abs_of_pos hδ]
    apply (div_le_iff₀ hδ).mpr
    have he : 2 * (d : ℝ) * N * δ = (N : ℝ) * J := by nlinarith [hδscale]
    rw [he]
    exact hcoord i
  have hk : k ∈ occupancyGridIndices d N := by
    apply Fintype.mem_piFinset.mpr
    intro i
    apply Finset.mem_Icc.mpr
    have hlo := (abs_le.mp (hscaled i)).1
    have hhi := (abs_le.mp (hscaled i)).2
    have hf := Int.floor_le ((z i - start i) / δ)
    have hg := Int.lt_floor_add_one ((z i - start i) / δ)
    constructor
    · have h : -(((2 * d * N + 1 : ℕ) : ℝ)) ≤ (k i : ℝ) := by
        dsimp [k]
        push_cast
        linarith
      exact_mod_cast h
    · have h : (k i : ℝ) ≤ (((2 * d * N + 1 : ℕ) : ℝ)) := by
        dsimp [k]
        push_cast
        linarith
      exact_mod_cast h
  have hc : dist z (occupancyGridCenter start J k) ≤ J / 2 := by
    have hbox : ∀ i, |(z - occupancyGridCenter start J k) i| ≤ δ := by
      intro i
      have hf := (le_div_iff₀ hδ).mp (Int.floor_le ((z i - start i) / δ))
      have hg := (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one ((z i - start i) / δ))
      change |z i - (start i + δ * (k i : ℝ))| ≤ δ
      dsimp [k]
      apply abs_le.mpr
      constructor <;> nlinarith
    have hs : Real.sqrt (d : ℝ) ≤ d := by
      nlinarith [Real.sq_sqrt hd0.le, Real.sqrt_nonneg (d : ℝ)]
    rw [dist_eq_norm]
    exact (euclidean_box_norm_le _ hδ.le hbox).trans (by nlinarith [mul_le_mul_of_nonneg_left hs hδ.le])
  exact ⟨k, hk, hc⟩

theorem occupancyGrid_covers {d : ℕ} (hd : 0 < d) (start : Space d) (N : ℕ)
    {J : ℝ} (hJ : 0 < J) :
    ∀ z ∈ closedBall start ((N : ℝ) * J), ∃ k ∈ occupancyGridIndices d N,
      (occupancyGridWindow start J k).1 ⊆ ball z J := by
  intro z hz
  obtain ⟨k, hk, hc⟩ := occupancyGrid_center_covers hd start N hJ z hz
  refine ⟨k, hk, ?_⟩
  intro y hy
  have hy' : dist y (occupancyGridCenter start J k) < J / 2 := hy
  have ht := dist_triangle y (occupancyGridCenter start J k) z
  rw [dist_comm (occupancyGridCenter start J k) z] at ht
  change dist y z < J
  linarith

def occupancyJumpError (d N : ℕ) (J : ℝ) : ℝ≥0∞ :=
  ((4 * d * N + 3 : ℕ) : ℝ≥0∞) ^ d *
    ENNReal.ofReal ((2 : ℝ) ^ N * Real.exp (-(volume (ball (0 : Space d) (J / 2))).toReal / 2))

/-- Uniform in the full finite time horizon. The bound follows only from
Poisson occupancy, with no hypothesis on past swept volume or good times. -/
theorem UnitPoissonCountLaw.finite_jump_probability_le_occupancy
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (start : Space d) (N : ℕ) {J : ℝ} (hJ : 0 < J) :
    poissonGreedyLaw μ config start (finiteJumpEvent N J) ≤ occupancyJumpError d N J := by
  have h := hProcess.finite_jump_le_cover_occupancy hd start N hJ
    (occupancyGridIndices d N) (occupancyGridWindow start J) (occupancyGrid_covers hd start N hJ)
  simpa only [occupancyGridWindow, Measure.addHaar_ball_center volume, Finset.sum_const,
    nsmul_eq_mul, occupancyGridIndices_card, Nat.cast_pow, occupancyJumpError] using h

/-- An unconditional polynomial spatial-range bound, suitable for finite
coverings when transferring local demon estimates to the ordinary cleaner. -/
theorem UnitPoissonCountLaw.finite_ball_exit_le_occupancy
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (start : Space d) (N : ℕ) {J : ℝ} (hJ : 0 < J) :
    poissonGreedyLaw μ config start (finiteVisit (ball start ((N : ℝ) * J))ᶜ N) ≤
      occupancyJumpError d N J := by
  have hsub : finiteVisit (ball start ((N : ℝ) * J))ᶜ N ≤ᵐ[poissonGreedyLaw μ config start]
      finiteJumpEvent N J := by
    filter_upwards [hProcess.greedyLaw_starts_ae start] with v hv
    rintro ⟨i, hi, hout⟩
    by_contra hbad
    have hcap : ∀ j < N, dist (v j) (v (j + 1)) < J :=
      fun j hj => lt_of_not_ge (fun h => hbad ⟨j, hj, h⟩)
    apply hout
    rw [mem_ball, ← hv]
    exact path_dist_lt_of_strict_step_cap v hJ (by omega)
      (by have := Finset.mem_range.mp hi; omega) hcap
  exact (measure_mono_ae hsub).trans (hProcess.finite_jump_probability_le_occupancy hd start N hJ)

end Capacity
