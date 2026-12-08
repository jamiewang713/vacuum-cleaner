import Capacity.UniformBallVolume
import Capacity.ThickenedSweepFirstHit

/-! The initial one-point history is non-heavy for the retained thickening
sqrt(d) and cutoff 100 sqrt(d). This follows from Euclidean volume bounds,
without a stochastic initial-condition assumption or an H2 premise. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal Classical
namespace Capacity

private theorem scaled_unitBallCoefficient_step {d : ℕ} (hd : 0 < d) :
    Real.sqrt ((d + 2 : ℕ) : ℝ) ^ (d + 2) * unitBallCoefficient (d + 2) ≤
      24 * (Real.sqrt (d : ℝ) ^ d * unitBallCoefficient d) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : Real.sqrt ((d : ℝ) + 2) ≤ Real.sqrt d + Real.sqrt d / d := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have he : (Real.sqrt d + Real.sqrt d / d) ^ 2 =
        (Real.sqrt d) ^ 2 * (1 + 1 / (d : ℝ)) ^ 2 := by ring
    rw [he, Real.sq_sqrt hdR.le]
    have ha : (d : ℝ) * (1 + 1 / (d : ℝ)) ^ 2 = (d : ℝ) + 2 + 1 / d := by
      field_simp
      ring
    rw [ha]
    linarith [one_div_nonneg.mpr hdR.le]
  have hp : Real.sqrt ((d : ℝ) + 2) ^ d ≤ 3 * Real.sqrt (d : ℝ) ^ d :=
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hs d).trans
      (inflated_radius_pow_le hd (Real.sqrt_nonneg _))
  have he : Real.sqrt ((d + 2 : ℕ) : ℝ) ^ (d + 2) * unitBallCoefficient (d + 2) =
      2 * Real.pi * (Real.sqrt ((d : ℝ) + 2) ^ d * unitBallCoefficient d) := by
    rw [unitBallCoefficient_add_two, Nat.cast_add, Nat.cast_ofNat, pow_add,
      Real.sq_sqrt (by positivity : 0 ≤ (d : ℝ) + 2)]
    have hh : (d : ℝ) / 2 + 1 ≠ 0 := by positivity
    field_simp
  rw [he]
  have hm := mul_le_mul_of_nonneg_right hp (unitBallCoefficient_nonneg d)
  have hq := mul_le_mul_of_nonneg_left hm (show 0 ≤ 2 * Real.pi by positivity)
  have hnon : 0 ≤ Real.sqrt (d : ℝ) ^ d * unitBallCoefficient d :=
    mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (unitBallCoefficient_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le hnon]

theorem scaled_unitBallCoefficient_le_five_pow (d : ℕ) :
    Real.sqrt (d : ℝ) ^ d * unitBallCoefficient d ≤ (5 : ℝ) ^ d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hsmall : d ≤ 2
    · interval_cases d
      · norm_num [unitBallCoefficient, Real.Gamma_one]
      · have h := unitBallCoefficient_le_cube (by norm_num : 0 < (1 : ℕ))
        norm_num at h ⊢
        linarith
      · have h := unitBallCoefficient_le_cube (by norm_num : 0 < (2 : ℕ))
        norm_num [Real.sq_sqrt] at h ⊢
        linarith
    · have hk : 0 < d - 2 := by omega
      have he : d = (d - 2) + 2 := by omega
      have hs := scaled_unitBallCoefficient_step hk
      have hi := ih (d - 2) (by omega)
      rw [he]
      calc
        _ ≤ 24 * (Real.sqrt ((d - 2 : ℕ) : ℝ) ^ (d - 2) * unitBallCoefficient (d - 2)) := hs
        _ ≤ 24 * (5 : ℝ) ^ (d - 2) := mul_le_mul_of_nonneg_left hi (by norm_num)
        _ ≤ (5 : ℝ) ^ ((d - 2) + 2) := by
          rw [pow_add]
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 5) (d - 2)]

theorem volume_ball_sqrt_dim_le_five_pow {d : ℕ} (hd : 0 < d) (w : Space d) :
    volume (ball w (Real.sqrt d)) ≤ ENNReal.ofReal ((5 : ℝ) ^ d) := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [EuclideanSpace.volume_ball, Fintype.card_fin]
  change ENNReal.ofReal (Real.sqrt d) ^ d * ENNReal.ofReal (unitBallCoefficient d) ≤ _
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_mul (pow_nonneg (Real.sqrt_nonneg _) _)]
  exact ENNReal.ofReal_le_ofReal (scaled_unitBallCoefficient_le_five_pow d)

/-- The entire thickening of the initial point has less volume than the
smallest tested heavy threshold, uniformly over the position of that point. -/
theorem initial_thickening_volume_lt_heavyThreshold {d : ℕ} (hd : 0 < d)
    (w : Space d) {ρ : ℝ} (hρ : inductionMinRadius d ≤ ρ) :
    volume (closedBall w (Real.sqrt d)) < inductionHeavyThreshold d ρ := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let U := (volume (ball (0 : Space d) (Real.sqrt d))).toReal
  have hsqrt : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  have hU : 0 < U := ENNReal.toReal_pos
    (measure_ball_pos volume (0 : Space d) hsqrt).ne' measure_ball_lt_top.ne
  have hU5 : U ≤ (5 : ℝ) ^ d := by
    exact (ENNReal.toReal_le_toReal measure_ball_lt_top.ne ENNReal.ofReal_ne_top).mpr
      (volume_ball_sqrt_dim_le_five_pow hd (0 : Space d)) |>.trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hscale : (volume (ball (0 : Space d) (inductionMinRadius d))).toReal =
      (100 : ℝ) ^ d * U := by
    rw [inductionMinRadius, Measure.addHaar_ball_mul_of_pos volume (0 : Space d)
      (by norm_num : (0 : ℝ) < 100)]
    simp only [finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 100 ^ d)]
    rfl
  have htest : (volume (ball (0 : Space d) (inductionMinRadius d))).toReal ≤
      (volume (ball (0 : Space d) ρ)).toReal :=
    (ENNReal.toReal_le_toReal measure_ball_lt_top.ne measure_ball_lt_top.ne).mpr
      (measure_mono (ball_subset_ball hρ))
  have hp : (5 : ℝ) ^ d < (100 : ℝ) ^ d :=
    pow_lt_pow_left₀ (by norm_num) (by norm_num) (Nat.ne_of_gt hd)
  have hquad : U ^ 2 < (volume (ball (0 : Space d) ρ)).toReal := by
    rw [hscale] at htest
    nlinarith [mul_lt_mul_of_pos_right (hU5.trans_lt hp) hU]
  have hroot : U < Real.sqrt ((volume (ball (0 : Space d) ρ)).toReal) := by
    nlinarith [Real.sq_sqrt (ENNReal.toReal_nonneg (a := volume (ball (0 : Space d) ρ))),
      Real.sqrt_nonneg ((volume (ball (0 : Space d) ρ)).toReal)]
  rw [Measure.addHaar_closedBall_eq_addHaar_ball, Measure.addHaar_ball_center volume w,
    ← ENNReal.ofReal_toReal (measure_ball_lt_top.ne : volume (ball (0 : Space d) (Real.sqrt d)) ≠ ∞)]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr hroot

theorem initial_pathHistory_nonheavy {d : ℕ} (hd : 0 < d) (v : Path d)
    (x : Space d) {ρ : ℝ} (hρ : inductionMinRadius d ≤ ρ) :
    ¬ HeavyIn (inductionHeavyThreshold d) (pathHistory v 0) x ρ := by
  apply not_le.mpr
  change volume (cthickening (Real.sqrt d) (pathHistory v 0) ∩ ball x ρ) < _
  rw [pathHistory, cthickening_singleton _ (Real.sqrt_nonneg _)]
  exact (measure_mono inter_subset_left).trans_lt (initial_thickening_volume_lt_heavyThreshold hd (v 0) hρ)

/-- If any finite completed prefix becomes heavy, there is a first crossing
during one of its sweeps, starting from the original one-point history.
Initial non-heaviness is proved above and is not a theorem hypothesis. -/
theorem exists_global_heavy_boundary_from_initial {d : ℕ} (hd : 0 < d) (v : Path d)
    (hcross : ∃ N : ℕ, ∃ (x : Space d) (ρ : ℝ), inductionMinRadius d ≤ ρ ∧
      HeavyIn (inductionHeavyThreshold d) (pathHistory v N) x ρ) :
    ∃ (n : ℕ) (s : ℝ), s ∈ Ioc (0 : ℝ) (dist (v n) (v (n + 1))) ∧
      (∀ k ≤ n, ∀ (x : Space d) (ρ : ℝ), inductionMinRadius d ≤ ρ →
        ¬ HeavyIn (inductionHeavyThreshold d) (pathHistory v k) x ρ) ∧
      IsLeast {t : ℝ | 0 ≤ t ∧ ∃ (x : Space d) (ρ : ℝ), inductionMinRadius d ≤ ρ ∧
        HeavyIn (inductionHeavyThreshold d) (partialSweepHistory v n t) x ρ} s ∧
      ∀ (x : Space d) (ρ : ℝ), inductionMinRadius d ≤ ρ →
        volume (cthickening (Real.sqrt d) (partialSweepHistory v n s) ∩ ball x ρ) ≤
          inductionHeavyThreshold d ρ := by
  let N := Nat.find hcross
  have hN : ∃ (x : Space d) (ρ : ℝ), inductionMinRadius d ≤ ρ ∧
      HeavyIn (inductionHeavyThreshold d) (pathHistory v N) x ρ := Nat.find_spec hcross
  have hNpos : 0 < N := by
    by_contra h
    have hzero : N = 0 := by omega
    obtain ⟨x, ρ, hρ, hh⟩ := hN
    rw [hzero] at hh
    exact initial_pathHistory_nonheavy hd v x hρ hh
  let n := N - 1
  have hsucc : n + 1 = N := by dsimp [n]; omega
  have hbefore : ∀ k ≤ n, ∀ (x : Space d) (ρ : ℝ), inductionMinRadius d ≤ ρ →
      ¬ HeavyIn (inductionHeavyThreshold d) (pathHistory v k) x ρ := by
    intro k hk x ρ hρ hh
    have hlt : k < Nat.find hcross := by change k < N; omega
    exact Nat.find_min hcross hlt ⟨x, ρ, hρ, hh⟩
  have hρmin : 0 < inductionMinRadius d := by
    unfold inductionMinRadius
    exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (by exact_mod_cast hd))
  have hend : ∃ (x : Space d) (ρ : ℝ), inductionMinRadius d ≤ ρ ∧
      inductionHeavyThreshold d ρ ≤
        volume (cthickening (Real.sqrt d) (pathHistory v (n + 1)) ∩ ball x ρ) := by
    simpa only [hsucc, HeavyIn] using hN
  obtain ⟨s, hs, hfirst, hbound⟩ := exists_first_global_thickened_sweep_hit hd v n
    (Real.sqrt_nonneg _) hρmin
    (fun x ρ hρ => lt_of_not_ge (hbefore n le_rfl x ρ hρ)) hend
  exact ⟨n, s, hs, hbefore, hfirst, hbound⟩

end Capacity
