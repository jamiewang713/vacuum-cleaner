import Capacity.DemonLocalHistoryVolume
import Capacity.NormalizedBallRadii
import Capacity.UniformBallVolume

/-! Thickened volume of a finite full demon history. At a normalized search
radius, polynomially many bounded-radius searches satisfy the growth part of
the restart geometry above the cutoff sqrt(d^12), with coefficient one. -/

noncomputable section
open MeasureTheory Set Metric
open scoped Classical ENNReal

namespace Capacity.Demon

theorem thickened_history_volume_le {d : ℕ} (hd : 0 < d) (r : Record d) (n : ℕ)
    {ρ b : ℝ} (hρ : 0 ≤ ρ) (hb : 0 ≤ b)
    (hcap : ∀ i < n, dist (r.1 i) (r.2 (i + 1)) ≤ ρ) :
    volume (cthickening b (history r n)) ≤
      (2 * (n : ℝ≥0∞) + 1) * volume (ball (0 : Space d) (b + ρ)) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hball (c : Space d) {R : ℝ} (hR : R ≤ b + ρ) :
      volume (closedBall c R) ≤ volume (ball (0 : Space d) (b + ρ)) := by
    apply (measure_mono (closedBall_subset_closedBall hR)).trans_eq
    rw [Measure.addHaar_closedBall_eq_addHaar_ball, Measure.addHaar_ball_center]
  induction n with
  | zero =>
      simpa only [history, cthickening_singleton _ hb, Nat.cast_zero, mul_zero,
        zero_add, one_mul] using hball (r.2 0) (show b ≤ b + ρ by linarith)
  | succ n ih =>
      have hsub : history r (n + 1) ⊆ history r n ∪
          ({r.2 (n + 1)} ∪ closedBall (r.1 n) (dist (r.1 n) (r.2 (n + 1)))) := by
        rintro x (hx | hx | hx | hx)
        · exact Or.inl hx
        · exact Or.inr (Or.inl hx)
        · have hxc : x = r.1 n := hx
          subst x
          exact Or.inr (Or.inr (mem_closedBall_self dist_nonneg))
        · exact Or.inr (Or.inr (ball_subset_closedBall hx))
      have hprev := ih (fun i hi => hcap i (by omega))
      have hvol := measure_mono (μ := volume) (cthickening_subset_of_subset b hsub)
      rw [cthickening_union, cthickening_union, cthickening_singleton _ hb,
        cthickening_closedBall hb dist_nonneg] at hvol
      calc
        _ ≤ volume (cthickening b (history r n)) +
            (volume (closedBall (r.2 (n + 1)) b) +
              volume (closedBall (r.1 n) (b + dist (r.1 n) (r.2 (n + 1))))) :=
          hvol.trans ((measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _)))
        _ ≤ (2 * (n : ℝ≥0∞) + 1) * volume (ball (0 : Space d) (b + ρ)) +
            (volume (ball (0 : Space d) (b + ρ)) + volume (ball (0 : Space d) (b + ρ))) :=
          add_le_add hprev (add_le_add (hball _ (by linarith))
            (hball _ (add_le_add le_rfl (hcap n (by omega)))))
        _ = _ := by push_cast; ring

theorem normalized_thickening_radius_le {d : ℕ} (hd : 2 ≤ d) {ρ : ℝ} (hρ : 0 < ρ)
    (hv : volume (ball (0 : Space d) ρ) = d) : Real.sqrt d + ρ ≤ (d : ℝ) ^ 2 := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : Real.sqrt (d : ℝ) ≤ d := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg d), Real.sqrt_nonneg (d : ℝ)]
  have hr := comparison_ball_radius_upper (by omega) hρ hv
  nlinarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg d)]

theorem polynomial_restart_scale {d : ℕ} (hd : 4 ≤ d) :
    3 * Real.sqrt d ≤ ((d ^ 12 : ℕ) : ℝ) ^
      (1 / 2 - 4 * (1 / (100 * (d : ℝ)))) := by
  have hdR : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by linarith
  have hs : Real.sqrt (d : ℝ) ≤ d := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg d), Real.sqrt_nonneg (d : ℝ)]
  have hfrac : 1 / (100 * (d : ℝ)) ≤ 1 / 16 := by
    apply (div_le_iff₀ (by positivity : 0 < 100 * (d : ℝ))).mpr
    linarith
  have hexp : (1 / 4 : ℝ) ≤ 1 / 2 - 4 * (1 / (100 * (d : ℝ))) := by linarith
  have hroot : ((d ^ 12 : ℕ) : ℝ) ^ (1 / 4 : ℝ) = (d : ℝ) ^ 3 := by
    push_cast
    rw [← Real.rpow_natCast (d : ℝ) 12, ← Real.rpow_mul (Nat.cast_nonneg d)]
    norm_num
  calc
    _ ≤ 3 * (d : ℝ) := by linarith
    _ ≤ (d : ℝ) ^ 3 := by
      have hsq : (3 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg d)]
    _ = ((d ^ 12 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := hroot.symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (one_le_pow₀ hd1 : (1 : ℝ) ≤ (d : ℝ) ^ 12)) hexp

theorem polynomial_history_thickened_volume_le {d n p : ℕ}
    (hd : 384 ≤ d) (hp : p + 1 ≤ d) (hn : n ≤ d ^ p)
    (r : Record d) {ρ : ℝ} (hρ : 0 < ρ) (hv : volume (ball (0 : Space d) ρ) = d)
    (hcap : ∀ i < n, dist (r.1 i) (r.2 (i + 1)) ≤ ρ) :
    volume (cthickening (Real.sqrt d) (history r n)) ≤ ENNReal.ofReal ((d : ℝ) ^ (3 * d)) := by
  have hdR : (384 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by linarith
  have hnR : (n : ℝ) ≤ (d : ℝ) ^ p := by exact_mod_cast hn
  have hp1 : (1 : ℝ) ≤ (d : ℝ) ^ p := one_le_pow₀ hd1
  have hc : 128 * (2 * (n : ℝ) + 1) ≤ (d : ℝ) ^ d := by
    calc
      _ ≤ 384 * (d : ℝ) ^ p := by nlinarith
      _ ≤ (d : ℝ) ^ (p + 1) := by rw [pow_succ]; nlinarith
      _ ≤ _ := pow_le_pow_right₀ hd1 hp
  have hball : volume (ball (0 : Space d) (Real.sqrt d + ρ)) ≤
      ENNReal.ofReal (128 * (d : ℝ) ^ (2 * d)) := by
    apply (volume_ball_le_uniform (by omega) _ (by positivity : 0 ≤ Real.sqrt d + ρ)).trans
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ 128 * ((d : ℝ) ^ 2) ^ d := by
        gcongr
        exact normalized_thickening_radius_le (by omega) hρ hv
      _ = _ := by rw [← pow_mul]
  calc
    _ ≤ (2 * (n : ℝ≥0∞) + 1) * volume (ball (0 : Space d) (Real.sqrt d + ρ)) :=
      thickened_history_volume_le (by omega) r n hρ.le (Real.sqrt_nonneg _) hcap
    _ ≤ (2 * (n : ℝ≥0∞) + 1) * ENNReal.ofReal (128 * (d : ℝ) ^ (2 * d)) :=
      mul_le_mul' le_rfl hball
    _ = ENNReal.ofReal ((128 * (2 * (n : ℝ) + 1)) * (d : ℝ) ^ (2 * d)) := by
      simp (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_add,
        ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, ENNReal.ofReal_one]
      ring
    _ ≤ ENNReal.ofReal ((d : ℝ) ^ d * (d : ℝ) ^ (2 * d)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc (by positivity))
    _ = _ := by rw [← pow_add, show d + 2 * d = 3 * d by omega]

theorem polynomial_history_growth {d n p : ℕ}
    (hd : 384 ≤ d) (hp : p + 1 ≤ d) (hn : n ≤ d ^ p)
    (r : Record d) {ρ : ℝ} (hρ : 0 < ρ) (hv : volume (ball (0 : Space d) ρ) = d)
    (hcap : ∀ i < n, dist (r.1 i) (r.2 (i + 1)) ≤ ρ)
    (u : Space d) (s : ℝ) (hs : Real.sqrt ((d ^ 12 : ℕ) : ℝ) ≤ s) :
    volume (cthickening (Real.sqrt d) (history r n) ∩ ball u s) ≤
      ENNReal.ofReal (s ^ ((d : ℝ) / 2)) := by
  have hroot : Real.sqrt ((d ^ 12 : ℕ) : ℝ) = (d : ℝ) ^ 6 := by
    push_cast
    rw [show (d : ℝ) ^ 12 = ((d : ℝ) ^ 6) ^ 2 by ring,
      Real.sqrt_sq (by positivity : 0 ≤ (d : ℝ) ^ 6)]
  have hpow : ((d : ℝ) ^ 6) ^ ((d : ℝ) / 2) = (d : ℝ) ^ (3 * d) := by
    rw [← Real.rpow_natCast (d : ℝ) 6, ← Real.rpow_mul (Nat.cast_nonneg d), ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  rw [hroot] at hs
  exact (measure_mono inter_subset_left).trans
    ((polynomial_history_thickened_volume_le hd hp hn r hρ hv hcap).trans
      (ENNReal.ofReal_le_ofReal (hpow.symm.le.trans
        (Real.rpow_le_rpow (by positivity) hs (by positivity)))))

end Capacity.Demon
