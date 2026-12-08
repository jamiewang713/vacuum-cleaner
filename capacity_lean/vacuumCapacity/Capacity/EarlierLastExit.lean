import Capacity.BufferedAvoidanceUniform
import Capacity.LocalExitScales

/-! H1 puts the last exit before floor(r^(3/2)), with a dimension-uniform
error. The obstacle is still thickened, and its volume is bounded using
the original thickened non-heaviness condition. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal Classical
namespace Capacity.Parameters

theorem earlier_buffered_mass_times_tail {d N : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hNr : p.r ^ (3 / 2 : ℝ) / 4 ≤ (N : ℝ)) :
    (3 * p.L) ^ d * (thickeningKernelConstant d * (8 * p.r) ^ ((d : ℝ) / 2) *
      ((N : ℝ) ^ (1 - avoidanceExponent d) / (avoidanceExponent d - 1))) ≤
      bufferedAvoidanceConstant d * p.r ^ earlierAvoidanceExponent d := by
  have hr : 0 < p.r := zero_lt_one.trans_le (p.admissible_scale_bounds hp).1
  have hL : 0 ≤ p.L := zero_le_one.trans (p.admissible_scale_bounds hp).2.1
  have hα := avoidanceExponent_gt_one hp.1
  have hD : 0 ≤ thickeningKernelConstant d := by unfold thickeningKernelConstant; positivity
  have hpow := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < p.r ^ (3 / 2 : ℝ) / 4)
    hNr (by linarith : 1 - avoidanceExponent d ≤ 0)
  calc
    _ ≤ (3 * p.L) ^ d * (thickeningKernelConstant d * (8 * p.r) ^ ((d : ℝ) / 2) *
        ((p.r ^ (3 / 2 : ℝ) / 4) ^ (1 - avoidanceExponent d) / (avoidanceExponent d - 1))) := by
      gcongr
    _ = _ := by
      rw [mul_pow, p.L_pow_dimension (by have := hp.1; omega) hr.le,
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) hr.le]
      rw [show p.r ^ (3 / 2 : ℝ) / 4 = (1 / 4 : ℝ) * p.r ^ (3 / 2 : ℝ) by ring,
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 4) (by positivity),
        ← Real.rpow_mul hr.le]
      unfold bufferedAvoidanceConstant avoidanceScaleConstant earlierAvoidanceExponent
      rw [Real.rpow_add hr, Real.rpow_add hr]
      ring

theorem nonheavy_earlier_lastExit_upper_tail {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hd : 1000 ≤ d) {law : FreshLaw d} {C : ℝ}
    (hC : 0 ≤ C) (hH1 : H1 law p.T C) (start : Space d) [IsProbabilityMeasure (law start)]
    {A : Set (Space d)} (hA : A ⊆ p.enlargedBall)
    (hn : ¬ HeavyIn (inductionHeavyThreshold d) A p.x (4 * p.r))
    (E : Set (Space d)) (hE : E ⊆ cthickening p.L A)
    {J : ℕ} (hJ : p.localExitTime ≤ J) (hJT : (J : ℝ) < p.T) :
    (law start).real {v | p.localExitTime < lastExitWithin v E J} ≤ C * p.r ^ (-(d : ℝ) / 8) := by
  obtain ⟨hN4, _, hNr, _, _, _⟩ := p.localExitTime_bounds hp
  let N := p.localExitTime - 1
  let M := J - N
  have hN : 0 < N := by dsimp [N]; omega
  have hNM : N + M = J := Nat.add_sub_of_le (by dsimp [N]; omega)
  have hT : ((N + M : ℕ) : ℝ) < p.T := by simpa only [hNM] using hJT
  have hr : 0 < p.r := zero_lt_one.trans_le (p.admissible_scale_bounds hp).1
  have hL := (p.admissible_scale_bounds hp).2.1
  have hB : 1 ≤ 3 * p.L := by linarith
  let F : Set (Path d) := {v | ∃ i ∈ Finset.range M,
    v (i + N + 1) ∈ cthickening ((3 * p.L) * ((i + N + 1 : ℕ) : ℝ) ^ (4 * p.xi)) A}
  have hsub : {v : Path d | p.localExitTime < lastExitWithin v E J} ⊆ F := by
    intro v hv
    have hvisit : ∃ n : ℕ, p.localExitTime ≤ n ∧ n ≤ J ∧ v n ∈ E := by
      by_contra h
      push Not at h
      exact (not_le_of_gt hv) (lastExitWithin_le_of_no_late_visits v E J p.localExitTime (by omega) h)
    obtain ⟨n, hnlo, hnhi, hnE⟩ := hvisit
    have hnN : N < n := by dsimp [N]; omega
    have hidx : n - N - 1 + N + 1 = n := by omega
    refine ⟨n - N - 1, Finset.mem_range.mpr (by dsimp [M]; omega), ?_⟩
    rw [hidx]
    apply cthickening_mono _ A (hE hnE)
    have hscale := p.buffered_clearance_radius_le_scaled hp (show 1 ≤ n by omega)
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ 2 * (n : ℝ) ^ (4 * p.xi))).trans hscale
  have hbase := hH1.late_scaled_clearance_failure_le hp.1 start A hB hN hT
  have hmass := p.thickened_volume_le_of_local_nonheavy hp hA hn
  have hbound : law start F ≤ ENNReal.ofReal ((3 * p.L) ^ d) *
      (ENNReal.ofReal (thickeningKernelConstant d) * ENNReal.ofReal C *
        ENNReal.ofReal ((8 * p.r) ^ ((d : ℝ) / 2)) *
        ENNReal.ofReal ((N : ℝ) ^ (1 - avoidanceExponent d) / (avoidanceExponent d - 1))) := by
    apply hbase.trans
    gcongr
  have hα := avoidanceExponent_gt_one hp.1
  have hD : 0 ≤ thickeningKernelConstant d := by unfold thickeningKernelConstant; positivity
  have htail : 0 ≤ (N : ℝ) ^ (1 - avoidanceExponent d) / (avoidanceExponent d - 1) := by positivity
  have hreal := ENNReal.toReal_mono (by finiteness) hbound
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ (3 * p.L) ^ d),
    ENNReal.toReal_ofReal hD, ENNReal.toReal_ofReal hC,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (8 * p.r) ^ ((d : ℝ) / 2)),
    ENNReal.toReal_ofReal htail] at hreal
  have hscale := (p.earlier_buffered_mass_times_tail hp hNr).trans (p.earlier_avoidance_uniform_bound hp hd)
  have hcscale := mul_le_mul_of_nonneg_left hscale hC
  apply (measureReal_mono hsub).trans
  apply hreal.trans
  convert hcscale using 1
  ring

end Capacity.Parameters
