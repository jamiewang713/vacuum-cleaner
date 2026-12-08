import Capacity.AnnularSeed

/-! The deterministic geometry of the corrected duration floor((r/d)^2).
These results do not assume any density or small-scale H2 statement. -/

noncomputable section
open MeasureTheory Set Metric
open scoped RealInnerProductSpace

namespace Capacity

def shortExcursionDuration (d : ℕ) (r : ℝ) : ℕ := ⌊(r / d) ^ 2⌋₊

def shortBallExcursion {d : ℕ} (x : Space d) (r : ℝ) (n : ℕ) : Set (Path d) :=
  {v | (∀ k ≤ n, v k ∈ ball x r) ∧ v n ∈ ball x ((1 - 1 / (d : ℝ)) * r)}

theorem measurableSet_shortBallExcursion {d : ℕ} (x : Space d) (r : ℝ) (n : ℕ) :
    MeasurableSet (shortBallExcursion x r n) := by
  unfold shortBallExcursion
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (MeasurableSet.iInter fun k : ℕ => MeasurableSet.iInter fun _ : k ≤ n =>
    isOpen_ball.measurableSet.preimage (measurable_pi_apply k)).inter
    (isOpen_ball.measurableSet.preimage (measurable_pi_apply n))

theorem shortBallExcursion_freeze {d : ℕ} (x : Space d) (r : ℝ) (n : ℕ)
    (v : Path d) : freezePath n v ∈ shortBallExcursion x r n ↔
      v ∈ shortBallExcursion x r n := by
  simp only [shortBallExcursion, Set.mem_ofPred_eq, freezePath, min_self]
  constructor <;> rintro ⟨h, he⟩ <;> refine ⟨?_, he⟩ <;> intro k hk
  · simpa [min_eq_left hk] using h k hk
  · simpa [min_eq_left hk] using h k hk

theorem shortExcursionDuration_le (d : ℕ) (r : ℝ) :
    (shortExcursionDuration d r : ℝ) ≤ (r / d) ^ 2 :=
  Nat.floor_le (sq_nonneg _)

theorem shortExcursionDuration_ge_half {d : ℕ} {r : ℝ}
    (h : 2 ≤ (r / d) ^ 2) :
    (r / d) ^ 2 / 2 ≤ (shortExcursionDuration d r : ℝ) := by
  have hf := Nat.lt_floor_add_one ((r / d) ^ 2)
  change (r / d) ^ 2 < (shortExcursionDuration d r : ℝ) + 1 at hf
  linarith

/-- Boundary-layer geometry, with a = r/d and n <= a^2. The score is
multiplied by a to avoid division in subsequent applications. -/
theorem shortBallExcursion_of_inward_scores {d n : ℕ} {r a C K : ℝ}
    (hd : 2 ≤ d) (ha : 0 < a) (hr : r = (d : ℝ) * a)
    (hC : 0 ≤ C) (hK : C + 2 < K) (htime : (n : ℝ) ≤ a ^ 2)
    {z e : Space d} (halign : z = ‖z‖ • e)
    (hzlo : r / 2 ≤ ‖z‖) (hzhi : ‖z‖ < r) {v : Path d}
    (hnorm : ∀ k ≤ n, ‖v k - z‖ ^ 2 ≤ C * (d : ℝ) * k)
    (hscore : ∀ k ≤ n, a * ⟪e, v k - z⟫ ≤ -C * k)
    (hend : ⟪e, v n - z⟫ ≤ -K * a) :
    v ∈ shortBallExcursion 0 r n := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hr0 : 0 < r := by rw [hr]; positivity
  have hexpand (k : ℕ) : ‖v k‖ ^ 2 = ‖z‖ ^ 2 +
      2 * ‖z‖ * ⟪e, v k - z⟫ + ‖v k - z‖ ^ 2 := by
    have he := norm_add_sq_real z (v k - z)
    have heq : z + (v k - z) = v k := by abel
    rw [heq] at he
    have hi : ⟪z, v k - z⟫ = ‖z‖ * ⟪e, v k - z⟫ := by
      nth_rw 1 [halign]
      rw [real_inner_smul_left]
    simpa [hi, mul_assoc] using he
  have hinside (k : ℕ) (hk : k ≤ n) : ‖v k‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    have hn := hnorm k hk
    have hs := hscore k hk
    have hs0 : ⟪e, v k - z⟫ ≤ 0 := by
      have hCk : 0 ≤ C * (k : ℝ) := by positivity
      nlinarith
    have hcross := mul_le_mul_of_nonpos_right (show r ≤ 2 * ‖z‖ by linarith) hs0
    have hscaled := mul_le_mul_of_nonneg_left hs hd0.le
    rw [hr] at hcross
    nlinarith [hexpand k]
  have hfinal : ‖v n‖ ^ 2 ≤ r ^ 2 - (K - C) * (d : ℝ) * a ^ 2 := by
    have hzn : ‖z‖ ^ 2 ≤ r ^ 2 := (sq_le_sq₀ (norm_nonneg _) hr0.le).mpr hzhi.le
    have hn := (hnorm n le_rfl).trans
      (mul_le_mul_of_nonneg_left htime (by positivity : 0 ≤ C * (d : ℝ)))
    have hs := mul_le_mul_of_nonneg_left hend (by positivity : 0 ≤ 2 * ‖z‖)
    have hK0 : 0 < K := by linarith
    have hKa : 0 ≤ K * a := (mul_pos hK0 ha).le
    have hq := mul_le_mul_of_nonneg_right (show r ≤ 2 * ‖z‖ by linarith) hKa
    rw [hr] at hq
    nlinarith [hexpand n]
  have hinner : (1 - 1 / (d : ℝ)) * r = ((d : ℝ) - 1) * a := by
    rw [hr]
    field_simp
  have hdm : 0 ≤ (d : ℝ) - 1 := by linarith
  have hinner0 : 0 ≤ ((d : ℝ) - 1) * a := mul_nonneg hdm ha.le
  refine ⟨?_, ?_⟩
  · intro k hk
    change dist (v k) 0 < r
    rw [dist_zero_right]
    exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hinside k hk)).trans_lt hzhi
  · change dist (v n) 0 < (1 - 1 / (d : ℝ)) * r
    rw [dist_zero_right, hinner]
    apply (sq_lt_sq₀ (norm_nonneg _) hinner0).mp
    rw [hr] at hfinal
    have hKC : 0 < K - C - 2 := by linarith
    have hstrict : 0 < (K - C - 2) * (d : ℝ) * a ^ 2 := by positivity
    nlinarith [sq_pos_of_pos ha]

/-- A quadratic envelope alone suffices for starts in the central half ball. -/
theorem shortBallExcursion_of_central_envelope {d n : ℕ} {r a C : ℝ}
    (hd : 4 ≤ d) (ha : 0 < a) (hr : r = (d : ℝ) * a)
    (hC : 0 ≤ C) (hdC : 16 * C ≤ d) (htime : (n : ℝ) ≤ a ^ 2)
    {z : Space d} (hz : ‖z‖ < r / 2) {v : Path d}
    (hnorm : ∀ k ≤ n, ‖v k - z‖ ^ 2 ≤ C * (d : ℝ) * k) :
    v ∈ shortBallExcursion 0 r n := by
  have hdR : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hr0 : 0 < r := by rw [hr]; positivity
  have hb (k : ℕ) (hk : k ≤ n) : ‖v k‖ < 3 * r / 4 := by
    have hkR : (k : ℝ) ≤ n := by exact_mod_cast hk
    have hm := (hnorm k hk).trans (mul_le_mul_of_nonneg_left (hkR.trans htime)
      (by positivity : 0 ≤ C * (d : ℝ)))
    have hc := mul_le_mul_of_nonneg_right hdC (by positivity : 0 ≤ (d : ℝ) * a ^ 2)
    have hs : ‖v k - z‖ ≤ r / 4 := by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [hr]
      nlinarith
    have ht := norm_add_le (v k - z) z
    rw [sub_add_cancel] at ht
    linarith
  have hinner : 3 * r / 4 ≤ (1 - 1 / (d : ℝ)) * r := by
    have hi : 1 / (d : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hdR
    nlinarith
  refine ⟨fun k hk => ?_, ?_⟩
  · change dist (v k) 0 < r
    rw [dist_zero_right]
    have := hb k hk
    linarith
  · change dist (v n) 0 < (1 - 1 / (d : ℝ)) * r
    rw [dist_zero_right]
    exact (hb n le_rfl).trans_le hinner

end Capacity
