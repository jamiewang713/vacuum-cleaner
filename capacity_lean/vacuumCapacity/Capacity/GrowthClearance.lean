import Capacity.SpatialDiffusiveGrowth
import Capacity.UniformBallVolume
import Capacity.KernelSeries

/-! Summable late clearance for an unbounded obstacle with explicit thickened-volume growth.
All radius-growth and scale conditions are theorem hypotheses, not new stochastic model inputs.
Their applicability to the stopped history is still a separate proof obligation.
-/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
namespace Capacity

def growthClearanceExponent (d : ℕ) : ℝ :=
  (d : ℝ) / 4 - 1 / (100 * (d : ℝ)) - 1 / 25

def growthClearanceCoefficient (d : ℕ) (b : ℝ) : ℝ :=
  128 * (b + 3 * Real.sqrt d) ^ d * spatialGrowthCoefficient d

theorem growthClearanceExponent_gt_one {d : ℕ} (hd : 8 ≤ d) :
    1 < growthClearanceExponent d := by
  have hd8 : (8 : ℝ) ≤ d := by exact_mod_cast hd
  have hsmall : 1 / (100 * (d : ℝ)) ≤ 1 / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 100 * (d : ℝ))).mpr
    linarith
  unfold growthClearanceExponent
  linarith

theorem growth_clearance_power_decay {d t : ℕ} (hd : 0 < d) (ht : 1 ≤ t) :
    (((t : ℝ) ^ (4 * (1 / (100 * (d : ℝ))))) ^ d) * spatialGrowthDecay d t =
      (t : ℝ) ^ (-growthClearanceExponent d) := by
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
  unfold spatialGrowthDecay
  rw [← Real.rpow_add ht0]
  congr 1
  unfold growthClearanceExponent
  field_simp
  ring

theorem H1.transition_growth_clearance_le {d : ℕ} (hd : 4 ≤ d)
    {law : Parameters.FreshLaw d} {T C : ℝ} (hH1 : H1 law T C)
    {t : ℕ} (ht : 1 ≤ t) (htT : (t : ℝ) < T) (u : Space d)
    [IsProbabilityMeasure (law u)] (B : Set (Space d)) {b M : ℝ}
    (hb : 0 ≤ b) (hM : 0 ≤ M)
    (hscale : b + 3 * Real.sqrt d ≤ (t : ℝ) ^ (1 / 2 - 4 * (1 / (100 * (d : ℝ)))))
    (hmass : ∀ ρ : ℝ, Real.sqrt (t : ℝ) ≤ ρ →
      volume (cthickening (Real.sqrt d) B ∩ ball u ρ) ≤
        ENNReal.ofReal (M * ρ ^ ((d : ℝ) / 2))) :
    transitionLaw law t u (cthickening (b * (t : ℝ) ^ (4 * (1 / (100 * (d : ℝ))))) B) ≤
      (ENNReal.ofReal C * ENNReal.ofReal M * ENNReal.ofReal (growthClearanceCoefficient d b)) *
        ENNReal.ofReal ((t : ℝ) ^ (-growthClearanceExponent d)) := by
  let v := (t : ℝ) ^ (4 * (1 / (100 * (d : ℝ))))
  let S := b * v + 3 * Real.sqrt d
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have hv : 1 ≤ v := Real.one_le_rpow (by exact_mod_cast ht) (by positivity)
  have hv0 : 0 ≤ v := by linarith
  have hS : S ≤ (b + 3 * Real.sqrt d) * v := by
    dsimp [S]
    nlinarith [Real.sqrt_nonneg (d : ℝ)]
  have hdiff : S ≤ Real.sqrt (t : ℝ) := by
    apply hS.trans
    calc
      _ ≤ (t : ℝ) ^ (1 / 2 - 4 * (1 / (100 * (d : ℝ)))) * v :=
        mul_le_mul_of_nonneg_right hscale hv0
      _ = Real.sqrt (t : ℝ) := by
        dsimp [v]
        rw [← Real.rpow_add ht0]
        rw [show (1 / 2 - 4 * (1 / (100 * (d : ℝ)))) +
          4 * (1 / (100 * (d : ℝ))) = (1 / 2 : ℝ) by ring, ← Real.sqrt_eq_rpow]
  have hvolume : volume (ball (0 : Space d) S) ≤
      ENNReal.ofReal (128 * (b + 3 * Real.sqrt d) ^ d) * ENNReal.ofReal (v ^ d) := by
    calc
      _ ≤ ENNReal.ofReal (128 * S ^ d) := volume_ball_le_uniform (by omega) _ (by dsimp [S]; positivity)
      _ ≤ ENNReal.ofReal (128 * ((b + 3 * Real.sqrt d) * v) ^ d) := by
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by dsimp [S]; positivity) hS d) (by norm_num)
      _ = _ := by rw [mul_pow, ← mul_assoc, ENNReal.ofReal_mul (by positivity : 0 ≤ 128 * (b + 3 * Real.sqrt d) ^ d)]
  have hprob := hH1.transition_cthickening_le_diffusive_growth hd ht htT u B
    (show 0 ≤ b * v by positivity) hM hdiff hmass
  have hpow : ENNReal.ofReal (v ^ d) * ENNReal.ofReal (spatialGrowthDecay d t) =
      ENNReal.ofReal ((t : ℝ) ^ (-growthClearanceExponent d)) := by
    rw [← ENNReal.ofReal_mul (pow_nonneg hv0 d)]
    exact congrArg ENNReal.ofReal (growth_clearance_power_decay (by omega) ht)
  have hcoeff : ENNReal.ofReal (128 * (b + 3 * Real.sqrt d) ^ d) *
      ENNReal.ofReal (spatialGrowthCoefficient d) = ENNReal.ofReal (growthClearanceCoefficient d b) := by
    unfold growthClearanceCoefficient
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 128 * (b + 3 * Real.sqrt d) ^ d)]
  apply hprob.trans
  calc
    _ ≤ (ENNReal.ofReal C *
        (ENNReal.ofReal (128 * (b + 3 * Real.sqrt d) ^ d) * ENNReal.ofReal (v ^ d)) * ENNReal.ofReal M) *
          (ENNReal.ofReal (spatialGrowthCoefficient d) * ENNReal.ofReal (spatialGrowthDecay d t)) := by
      gcongr
    _ = (ENNReal.ofReal C * ENNReal.ofReal M *
        (ENNReal.ofReal (128 * (b + 3 * Real.sqrt d) ^ d) * ENNReal.ofReal (spatialGrowthCoefficient d))) *
          (ENNReal.ofReal (v ^ d) * ENNReal.ofReal (spatialGrowthDecay d t)) := by ring
    _ = _ := by rw [hpow, hcoeff]

/-- The tail bound is uniform in the finite horizon. Volume growth is required for all
radii above sqrt(N), with no implicit truncation at R/d. -/
theorem H1.late_growth_clearance_failure_le {d : ℕ} (hd : 8 ≤ d)
    {law : Parameters.FreshLaw d} {T C : ℝ} (hH1 : H1 law T C)
    (u : Space d) [IsProbabilityMeasure (law u)] (B : Set (Space d))
    {b M : ℝ} (hb : 0 ≤ b) (hM : 0 ≤ M) {N H : ℕ}
    (hN : 0 < N) (hT : ((N + H : ℕ) : ℝ) < T)
    (hscale : b + 3 * Real.sqrt d ≤ (N : ℝ) ^ (1 / 2 - 4 * (1 / (100 * (d : ℝ)))))
    (hmass : ∀ ρ : ℝ, Real.sqrt (N : ℝ) ≤ ρ →
      volume (cthickening (Real.sqrt d) B ∩ ball u ρ) ≤
        ENNReal.ofReal (M * ρ ^ ((d : ℝ) / 2))) :
    law u {w | ∃ i ∈ Finset.range H,
      w (i + N + 1) ∈ cthickening
        (b * ((i + N + 1 : ℕ) : ℝ) ^ (4 * (1 / (100 * (d : ℝ))))) B} ≤
      (ENNReal.ofReal C * ENNReal.ofReal M * ENNReal.ofReal (growthClearanceCoefficient d b)) *
        ENNReal.ofReal ((N : ℝ) ^ (1 - growthClearanceExponent d) / (growthClearanceExponent d - 1)) := by
  classical
  let K := ENNReal.ofReal C * ENNReal.ofReal M * ENNReal.ofReal (growthClearanceCoefficient d b)
  let E (i : ℕ) := cthickening
    (b * ((i + N + 1 : ℕ) : ℝ) ^ (4 * (1 / (100 * (d : ℝ))))) B
  have heq : {w : Path d | ∃ i ∈ Finset.range H, w (i + N + 1) ∈ E i} =
      ⋃ i ∈ Finset.range H, (fun w : Path d => w (i + N + 1)) ⁻¹' E i := by ext w; simp
  have hd8 : (8 : ℝ) ≤ d := by exact_mod_cast hd
  have hexp : 0 ≤ (1 / 2 : ℝ) - 4 * (1 / (100 * (d : ℝ))) := by
    have hsmall : 4 / (100 * (d : ℝ)) ≤ 1 / 2 := by
      apply (div_le_iff₀ (by positivity : 0 < 100 * (d : ℝ))).mpr
      linarith
    linarith [show 4 * (1 / (100 * (d : ℝ))) = 4 / (100 * (d : ℝ)) by ring]
  change law u {w : Path d | ∃ i ∈ Finset.range H, w (i + N + 1) ∈ E i} ≤ _
  rw [heq]
  calc
    _ ≤ ∑ i ∈ Finset.range H, law u ((fun w : Path d => w (i + N + 1)) ⁻¹' E i) :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ i ∈ Finset.range H, K * ENNReal.ofReal
        (((i + N + 1 : ℕ) : ℝ) ^ (-growthClearanceExponent d)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hiH := Finset.mem_range.mp hi
      have hNt : (N : ℝ) ≤ (i + N + 1 : ℕ) := by exact_mod_cast (show N ≤ i + N + 1 by omega)
      have htT : ((i + N + 1 : ℕ) : ℝ) < T :=
        (show ((i + N + 1 : ℕ) : ℝ) ≤ (N + H : ℕ) by exact_mod_cast (show i + N + 1 ≤ N + H by omega)).trans_lt hT
      rw [← transitionLaw_apply _ _ _ isClosed_cthickening.measurableSet]
      exact hH1.transition_growth_clearance_le (by omega) (by omega) htT u B hb hM
        (hscale.trans (Real.rpow_le_rpow (by positivity) hNt hexp))
        (fun ρ hρ => hmass ρ ((Real.sqrt_le_sqrt hNt).trans hρ))
    _ = K * ENNReal.ofReal (∑ i ∈ Finset.range H,
        ((i + N + 1 : ℕ) : ℝ) ^ (-growthClearanceExponent d)) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity), Finset.mul_sum]
    _ ≤ _ := mul_le_mul_right (ENNReal.ofReal_le_ofReal
      (rpow_tail_sum_le (growthClearanceExponent_gt_one hd) hN H)) K

end Capacity
