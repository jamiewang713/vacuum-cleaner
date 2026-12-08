import Capacity.DemonDensityJump
import Capacity.PoissonOccupancyScale

/-! A jump radius linear in the good-time gap. All geometric scale premises
are discharged eventually at fixed d, M, and restart cutoff N. -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Classical ENNReal Topology

namespace Capacity

theorem erasedOccupancyError_four_le_envelope (d L : ℕ) :
    erasedOccupancyError d L (4 * L) ≤ ENNReal.ofReal (occupancyJumpEnvelope d L) := by
  have hp : (2 : ℝ) ^ L ≤ Real.exp (L : ℝ) := by
    calc
      _ ≤ Real.exp 1 ^ L := pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.add_one_le_exp (1 : ℝ)]) L
      _ = _ := by rw [← Real.exp_nat_mul]; simp
  have he : (2 : ℝ) ^ L * Real.exp (-(4 * (L : ℝ)) / 2) ≤ Real.exp (-(L : ℝ)) := by
    calc
      _ ≤ Real.exp (L : ℝ) * Real.exp (-(4 * (L : ℝ)) / 2) :=
        mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  unfold erasedOccupancyError occupancyJumpEnvelope
  rw [← ENNReal.ofReal_natCast (4 * d * L + 3), ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left he (by positivity))

theorem exists_linear_window_jump_base {d : ℕ} (hd : 0 < d)
    {ρ : ℝ} (hρ : 0 < ρ) (hvol : volume (ball (0 : Space d) ρ) = d) (M : ℝ) :
    ∃ B : ℝ, 0 < B ∧ 2 * M * B ^ ((d : ℝ) / 2) ≤
      (volume (ball (0 : Space d) (B / 2))).toReal := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have ht := tendsto_rpow_atTop (show 0 < (d : ℝ) / 2 by positivity)
  obtain ⟨b, hb, hlarge⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (ht.eventually (eventually_ge_atTop (2 * M * (2 * ρ) ^ ((d : ℝ) / 2) / d)))).exists
  have hb0 : 0 < b := by linarith
  refine ⟨2 * ρ * b, by positivity, ?_⟩
  have hball : (volume (ball (0 : Space d) ((2 * ρ * b) / 2))).toReal = b ^ d * d := by
    rw [show 2 * ρ * b / 2 = b * ρ by ring,
      Measure.addHaar_ball_mul_of_pos volume 0 hb0 ρ, finrank_euclideanSpace, Fintype.card_fin,
      hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_natCast]
  have hpow : (b ^ ((d : ℝ) / 2)) ^ 2 = b ^ d := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
    rw [show (d : ℝ) / 2 * (2 : ℕ) = d by norm_num, Real.rpow_natCast]
  have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀ hd0).mp hlarge)
    (Real.rpow_nonneg hb0.le ((d : ℝ) / 2))
  rw [hball, Real.mul_rpow (by positivity : 0 ≤ 2 * ρ) hb0.le]
  nlinarith [hpow]

theorem linear_window_jump_volume {d L : ℕ} {B M : ℝ} (hB : 0 < B) (hM : 0 ≤ M)
    (hbase : 2 * M * B ^ ((d : ℝ) / 2) ≤ (volume (ball (0 : Space d) (B / 2))).toReal)
    (hlarge : 8 * (L : ℝ) ≤ (volume (ball (0 : Space d) (B / 2))).toReal * ((L : ℝ) + 2) ^ d) :
    ENNReal.ofReal (4 * (L : ℝ)) +
      ENNReal.ofReal (M * (((L : ℝ) + 2) * (B * ((L : ℝ) + 2))) ^ ((d : ℝ) / 2)) ≤
        volume (ball (0 : Space d) (B * ((L : ℝ) + 2) / 2)) := by
  have hL : 0 < (L : ℝ) + 2 := by positivity
  have hball : volume (ball (0 : Space d) (B * ((L : ℝ) + 2) / 2)) =
      ENNReal.ofReal ((volume (ball (0 : Space d) (B / 2))).toReal * ((L : ℝ) + 2) ^ d) := by
    rw [show B * ((L : ℝ) + 2) / 2 = ((L : ℝ) + 2) * (B / 2) by ring,
      Measure.addHaar_ball_mul_of_pos volume 0 hL (B / 2), finrank_euclideanSpace, Fintype.card_fin,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    exact mul_comm _ _
  have hpower : (((L : ℝ) + 2) * (B * ((L : ℝ) + 2))) ^ ((d : ℝ) / 2) =
      B ^ ((d : ℝ) / 2) * ((L : ℝ) + 2) ^ d := by
    rw [show ((L : ℝ) + 2) * (B * ((L : ℝ) + 2)) = B * ((L : ℝ) + 2) ^ 2 by ring,
      Real.mul_rpow hB.le (sq_nonneg _), ← Real.rpow_natCast ((L : ℝ) + 2) 2,
      ← Real.rpow_mul hL.le, show (2 : ℕ) * ((d : ℝ) / 2) = d by norm_num; ring,
      Real.rpow_natCast]
  rw [hball, hpower, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h := mul_le_mul_of_nonneg_right hbase (pow_nonneg hL.le d)
  nlinarith

theorem linear_window_jump_volume_eventually {d : ℕ} (hd : 2 ≤ d)
    {B M : ℝ} (hB : 0 < B) (hM : 0 ≤ M)
    (hbase : 2 * M * B ^ ((d : ℝ) / 2) ≤ (volume (ball (0 : Space d) (B / 2))).toReal) :
    ∀ᶠ L : ℕ in atTop,
      ENNReal.ofReal (4 * (L : ℝ)) +
        ENNReal.ofReal (M * (((L : ℝ) + 2) * (B * ((L : ℝ) + 2))) ^ ((d : ℝ) / 2)) ≤
          volume (ball (0 : Space d) (B * ((L : ℝ) + 2) / 2)) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let v := (volume (ball (0 : Space d) (B / 2))).toReal
  have hv : 0 < v := ENNReal.toReal_pos
    (measure_ball_pos volume 0 (by positivity : 0 < B / 2)).ne' measure_ball_lt_top.ne
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (8 / v))] with L hL
  apply linear_window_jump_volume hB hM hbase
  have hlower : 8 ≤ (L : ℝ) * v := (div_le_iff₀ hv).mp hL
  have hpow : ((L : ℝ) + 2) ^ 2 ≤ ((L : ℝ) + 2) ^ d :=
    pow_le_pow_right₀ (by have := (show (0 : ℝ) ≤ L by positivity); linarith) hd
  have h := mul_le_mul_of_nonneg_right hlower (Nat.cast_nonneg L)
  have hp := mul_le_mul_of_nonneg_left hpow hv.le
  dsimp [v] at *
  nlinarith [ENNReal.toReal_nonneg (a := volume (ball (0 : Space d) (B / 2)))]

/-- Once radial good times have gap at most L, the necessary jump radius is
only B(L+2), with B independent of the full time horizon and of L. -/
theorem UnitPoissonCountLaw.exists_linear_density_jump_bound
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 2 ≤ d)
    {ρ M : ℝ} (hρ : 0 < ρ) (hM : 0 ≤ M)
    (hvol : volume (ball (0 : Space d) ρ) = d) (N : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ L : ℕ in atTop, ∀ (start : Space d) (m : ℕ) (v V : ℝ≥0∞),
      poissonGreedyLaw μ config start (finiteJumpEvent m (B * ((L : ℝ) + 2))) ≤
        poissonGreedyLaw μ config start
          {w | (w, w) ∈ Demon.radialGeometryDensityFailure 0 N L m ρ M v V} +
        ((m + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(L : ℝ) / 2)) := by
  obtain ⟨B, hB, hbase⟩ := exists_linear_window_jump_base (by omega) hρ hvol M
  refine ⟨B, hB, ?_⟩
  filter_upwards [linear_window_jump_volume_eventually hd hB hM hbase,
    occupancyJumpEnvelope_eventually_exponential d,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (((N : ℝ) ^ (1 / 4 : ℝ) / 2) / B)), eventually_ge_atTop 1]
    with L hvolume herror hcut hL start m v V
  have hscale : (N : ℝ) ^ (1 / 4 : ℝ) / 2 ≤ ((L : ℝ) + 2) * (B * ((L : ℝ) + 2)) := by
    have h := (div_le_iff₀ hB).mp hcut
    have hL0 : (0 : ℝ) ≤ L := by positivity
    nlinarith [mul_nonneg hB.le (sq_nonneg ((L : ℝ) + 2)),
      mul_nonneg hB.le (sq_nonneg (L : ℝ))]
  apply (hProcess.finite_jump_le_radial_density (v := v) (V := V) hc (by omega) start N L m
    (by omega) (by positivity : 0 < B * ((L : ℝ) + 2)) hscale hvolume).trans
  exact add_le_add le_rfl (mul_le_mul' le_rfl
    ((erasedOccupancyError_four_le_envelope d L).trans (ENNReal.ofReal_le_ofReal herror)))

end Capacity
