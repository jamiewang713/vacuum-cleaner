import Capacity.ShortTimeAvoidance928

/-! Spherical sections of a search ball, in the normalized coordinates of §2.
The bounds are fractions of total surface measure. -/

noncomputable section
open MeasureTheory Metric Set
open scoped ENNReal Pointwise RealInnerProductSpace

namespace Capacity.Paper62

/-- At any radius between 0.9 and 1.05, a ball missing the origin in its
interior occupies an exponentially small fraction of the directions. -/
theorem near_spherical_cap {d : ℕ} (hd : 0 < d) (c : Space d) {u R : ℝ}
    (hu : 0.9 ≤ u) (hu' : u ≤ 1.05) (hR : R ≤ 1.05) (hout : R ≤ ‖c‖) :
    volume.toSphere {θ : sphere (0 : Space d) 1 | u • θ.1 ∈ closedBall c R} ≤
      ENNReal.ofReal ((0.98 : ℝ) ^ d) * volume.toSphere (univ : Set (sphere (0 : Space d) 1)) := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let A := {θ : sphere (0 : Space d) 1 | u • θ.1 ∈ closedBall c R}
  have hm : MeasurableSet A := measurableSet_closedBall.preimage (by fun_prop)
  have hcone : Ioo (0 : ℝ) 1 • (Subtype.val '' A) ⊆ ball ((1/10 : ℝ) • c) 0.98 := by
    rintro _ ⟨s, hs, _, ⟨θ, hθ, rfl⟩, rfl⟩
    have hnorm : ‖θ.1‖ = 1 := by simp
    have hhit : dist (u • θ.1) c ≤ R := hθ
    have hu0 : 0 < u := by linarith
    have hc : ‖c‖ ≤ 2.1 := by
      have h := dist_triangle c (u • θ.1) 0
      rw [dist_comm c (u • θ.1), dist_zero_right, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos hu0, hnorm, mul_one] at h
      linarith
    have hcos : u ≤ 2 * ⟪θ.1, c⟫ := by
      have hsq := pow_le_pow_left₀ dist_nonneg (hhit.trans hout) 2
      rw [dist_eq_norm, norm_sub_sq_real, norm_smul, real_inner_smul_left, Real.norm_eq_abs,
        abs_of_pos hu0, hnorm, mul_one] at hsq
      by_contra! hbad
      nlinarith only [hsq, mul_pos hu0 (sub_pos.mpr hbad)]
    have hzero : (0 : Space d) ∈ ball ((1/10 : ℝ) • c) 0.98 := by
      rw [mem_ball, dist_zero_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      linarith
    have htip : θ.1 ∈ ball ((1/10 : ℝ) • c) 0.98 := by
      have he := norm_sub_sq_real θ.1 ((1/10 : ℝ) • c)
      rw [real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
        hnorm] at he
      have hc2 := pow_le_pow_left₀ (norm_nonneg c) hc 2
      change ‖θ.1 - (1/10 : ℝ) • c‖ < 0.98
      nlinarith [sq_nonneg (‖θ.1 - (1/10 : ℝ) • c‖ - 0.98)]
    simpa only [smul_zero, zero_add] using
      (convex_ball ((1/10 : ℝ) • c) 0.98) hzero htip (sub_nonneg.mpr hs.2.le) hs.1.le
        (sub_add_cancel 1 s)
  change volume.toSphere A ≤ _
  rw [Measure.toSphere_apply' _ hm, Measure.toSphere_apply_univ]
  apply (mul_le_mul_right (measure_mono hcone) _).trans
  rw [Measure.addHaar_ball volume _ (by norm_num : (0 : ℝ) ≤ 0.98), finrank_euclideanSpace_fin]
  exact le_of_eq (by ring)

/-- A ball of radius `D` subtends surface fraction at most `(2D/ρ)^(d-1)`.
The estimate applies in particular throughout the manuscript's range `ρ ≥ 2D`. -/
theorem far_spherical_cap {d : ℕ} (hd : 2 ≤ d) (c : Space d) {ρ D : ℝ}
    (hρ : 0 < ρ) (hD : 0 < D) :
    volume.toSphere {θ : sphere (0 : Space d) 1 | ρ • θ.1 ∈ closedBall c D} ≤
      ENNReal.ofReal ((2*D/ρ) ^ (d-1)) * volume.toSphere (univ : Set (sphere (0 : Space d) 1)) := by
  have hd₀ : 0 < d := by omega
  let : Nonempty (Fin d) := ⟨⟨0, hd₀⟩⟩
  have hdim : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hvol := sphere_section_shell_le928 (d := d) hd₀ (measurableSet_closedBall (x := c))
    (r := ρ) (η := D) (A := closedBall c D) hρ hD
  have hrad : D * ρ ^ (d-1) ≤ ((ρ+D)^d - ρ^d) / d := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith [shell_power_difference928 hd₀ hρ hD.le]
  have hscale : (2*D)^d ≤ ((2*D/ρ)^(d-1) * d) * (D*ρ^(d-1)) := by
    have heq : ((2*D/ρ)^(d-1) * d) * (D*ρ^(d-1)) = (2*D)^(d-1)*((d : ℝ)*D) := by
      rw [div_pow]
      field_simp
    rw [heq]
    calc
      (2*D)^d = (2*D)^(d-1)*(2*D) := by rw [← pow_succ, Nat.sub_add_cancel hd₀]
      _ ≤ _ := by gcongr
  apply (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.mpr
    (show 0 < D * ρ ^ (d-1) by positivity)).ne' ENNReal.ofReal_ne_top).mp
  refine ((mul_le_mul_right (ENNReal.ofReal_le_ofReal hrad) _).trans hvol).trans ?_
  apply (measure_mono inter_subset_left).trans
  rw [cthickening_closedBall hD.le hD.le, ← two_mul,
    Measure.addHaar_closedBall volume c (by positivity : 0 ≤ 2*D), Measure.toSphere_apply_univ,
    finrank_euclideanSpace_fin]
  calc
    _ ≤ ENNReal.ofReal (((2*D/ρ)^(d-1) * d) * (D*ρ^(d-1))) * volume (ball (0 : Space d) 1) :=
      mul_le_mul_left (ENNReal.ofReal_le_ofReal hscale) _
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
      ring

end Capacity.Paper62
