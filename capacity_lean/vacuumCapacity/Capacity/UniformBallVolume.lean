import Capacity.CellGeometry
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! A coarse dimension-independent bound for Euclidean unit-ball volume.
The recurrence in dimension supplies a uniform constant; a cube bound alone
would introduce an exponential loss in dimension. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal Classical
namespace Capacity

def unitBallCoefficient (d : ℕ) : ℝ :=
  Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)

theorem unitBallCoefficient_nonneg (d : ℕ) : 0 ≤ unitBallCoefficient d := by
  unfold unitBallCoefficient
  positivity

theorem unitBallCoefficient_add_two (d : ℕ) :
    unitBallCoefficient (d + 2) =
      Real.pi / ((d : ℝ) / 2 + 1) * unitBallCoefficient d := by
  have hg : Real.Gamma ((d : ℝ) / 2 + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hs : (d : ℝ) / 2 + 1 ≠ 0 := by positivity
  unfold unitBallCoefficient
  rw [Nat.cast_add, Nat.cast_ofNat,
    show ((d : ℝ) + 2) / 2 + 1 = ((d : ℝ) / 2 + 1) + 1 by ring,
    Real.Gamma_add_one hs, pow_add, Real.sq_sqrt Real.pi_nonneg]
  field_simp

theorem unitBallCoefficient_le_cube {d : ℕ} (hd : 0 < d) :
    unitBallCoefficient d ≤ 2 ^ d := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hsub : ball (0 : Space d) 1 ⊆ closedCube (0 : Space d) 2 := by
    intro z hz i
    have hn : ‖z‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hz
    have hi := PiLp.norm_apply_le z i
    simp only [Real.norm_eq_abs] at hi
    change |z i - 0| ≤ 2 / 2
    simpa using (hi.trans hn.le)
  have hv := measure_mono (μ := volume) hsub
  rw [EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul,
    closedCube_volume _ (by norm_num)] at hv
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hv

theorem unitBallCoefficient_le_128 (d : ℕ) : unitBallCoefficient d ≤ 128 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hd : d ≤ 7
    · by_cases hz : d = 0
      · subst d; norm_num [unitBallCoefficient, Real.Gamma_one]
      · calc
          _ ≤ 2 ^ d := unitBallCoefficient_le_cube (Nat.pos_of_ne_zero hz)
          _ ≤ (2 : ℝ) ^ 7 := pow_le_pow_right₀ (by norm_num) hd
          _ = 128 := by norm_num
    · have hge : 8 ≤ d := by omega
      have he : d = (d - 2) + 2 := by omega
      rw [he, unitBallCoefficient_add_two]
      have hfac : Real.pi / ((d - 2 : ℕ) / 2 + 1 : ℝ) ≤ 1 := by
        apply (div_le_one (by positivity)).mpr
        have hn : (6 : ℝ) ≤ (d - 2 : ℕ) := by exact_mod_cast (show 6 ≤ d - 2 by omega)
        linarith [Real.pi_lt_four]
      exact (mul_le_of_le_one_left (unitBallCoefficient_nonneg _) hfac).trans (ih (d - 2) (by omega))

theorem volume_ball_le_uniform {d : ℕ} (hd : 0 < d) (w : Space d) {r : ℝ} (hr : 0 ≤ r) :
    volume (ball w r) ≤ ENNReal.ofReal (128 * r ^ d) := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [EuclideanSpace.volume_ball, Fintype.card_fin]
  change ENNReal.ofReal r ^ d * ENNReal.ofReal (unitBallCoefficient d) ≤ _
  rw [← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr d)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [mul_le_mul_of_nonneg_left (unitBallCoefficient_le_128 d) (pow_nonneg hr d)]

theorem inflated_radius_pow_le {d : ℕ} (hd : 0 < d) {L : ℝ} (hL : 0 ≤ L) :
    (L + L / d) ^ d ≤ 3 * L ^ d := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have he : L + L / d = L * (1 + 1 / (d : ℝ)) := by ring
  rw [he, mul_pow]
  have hp : (1 + 1 / (d : ℝ)) ^ d ≤ Real.exp (1 / (d : ℝ)) ^ d :=
    pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (d : ℝ))]) d
  rw [← Real.exp_nat_mul, show (d : ℝ) * (1 / (d : ℝ)) = 1 by field_simp] at hp
  have h3 := hp.trans Real.exp_one_lt_three.le
  nlinarith [mul_le_mul_of_nonneg_left h3 (pow_nonneg hL d)]

end Capacity
