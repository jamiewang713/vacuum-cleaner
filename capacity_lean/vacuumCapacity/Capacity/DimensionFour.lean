import Capacity.MainStatement
import Capacity.CellGeometry
import Capacity.MeshScales

/-! The dimension-four case of the actual main conclusion.

Here the inner ball in the escape event is empty. Capacity therefore vanishes, but a positive
capacity-volume lower bound cannot hold. The main volume-tail conclusion nevertheless follows
directly from the volume of the local ball. This proves this branch without strengthening the
dimension restriction or using the unresolved stochastic inputs.
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace Capacity.Parameters

theorem localVolume_le_cube {d : ℕ} (p : Parameters d) (hr : 0 ≤ p.r)
    (A : Set (Space d)) : p.localVolume A ≤ (2 * p.r) ^ d := by
  have hsub : p.localBall ⊆ closedCube p.x (2 * p.r) := by
    intro z hz i
    have hcoord : |z i - p.x i| ≤ ‖z - p.x‖ := by
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (z - p.x) i
    have hdist : ‖z - p.x‖ < p.r := by simpa only [localBall, mem_ball, dist_eq_norm] using hz
    dsimp
    linarith
  have hm : volume (A ∩ p.localBall) ≤ ENNReal.ofReal ((2 * p.r) ^ d) :=
    (measure_mono (Set.inter_subset_right.trans hsub)).trans_eq
      (closedCube_volume _ (by positivity))
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  simpa only [localVolume, ENNReal.toReal_ofReal (show 0 ≤ (2 * p.r) ^ d by positivity)]
    using hreal

theorem escapeEvent_empty_dimension_four (p : Parameters 4) (hR : 1 ≤ p.R ^ 2)
    (E : Set (Space 4)) : p.escapeEvent E = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro v hv
  have hlo : p.R ^ 2 ≤ (⌈p.R ^ 2⌉₊ : ℝ) := Nat.le_ceil _
  have hhi : (⌈p.R ^ 2⌉₊ : ℝ) ≤ 2 * p.R ^ 2 := by
    have := Nat.ceil_lt_add_one (sq_nonneg p.R)
    linarith
  have hin := hv.2.2.2 ⌈p.R ^ 2⌉₊ hlo hhi
  simp [innerBall] at hin

theorem annularCapacity_zero_dimension_four (p : Parameters 4) (hR : 1 ≤ p.R ^ 2)
    (law : FreshLaw 4) (A : Set (Space 4)) : p.annularCapacity law A = 0 := by
  classical
  simp [annularCapacity, escapeWeight, p.escapeEvent_empty_dimension_four hR]

/-- The positive-volume capacity lower bound in the proof sketch cannot be used in d = 4. -/
theorem no_positive_capacity_lower_bound_dimension_four (p : Parameters 4)
    (hR : 1 ≤ p.R ^ 2) (law : FreshLaw 4) (A : Set (Space 4))
    {c : ℝ} (hc : 0 < c) (hU : 0 < p.localVolume A) :
    ¬ ENNReal.ofReal (c * p.localVolume A ^ p.volumeExponent) ≤ p.annularCapacity law A := by
  rw [p.annularCapacity_zero_dimension_four hR law A]
  have hpos : 0 < c * p.localVolume A ^ p.volumeExponent :=
    mul_pos hc (Real.rpow_pos_of_pos hU _)
  exact not_le_of_gt (ENNReal.ofReal_pos.mpr hpos)

theorem dimension_four_scale_bounds (p : Parameters 4) (hp : p.AdmissibleScales) :
    1 ≤ p.r ∧ 1 ≤ p.L ∧ 1 ≤ Real.log p.T ∧ 1 ≤ p.R ^ 2 := by
  have hr := hp.2.2.1
  have hT := hp.2.1
  norm_num at hr hT
  have hr1 : 1 ≤ p.r := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 16)).trans hr
  have hL1 : 1 ≤ p.L := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ (4 : ℕ) / 2)).trans
    (p.exp_half_dim_le_L hp)
  have hlog : 1 ≤ Real.log p.T := by
    have h := Real.log_le_log (Real.exp_pos 1)
      ((Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 64)).trans hT.le)
    simpa only [Real.log_exp] using h
  have hTlarge : 4 ≤ p.T := by
    have h := Real.add_one_le_exp 64
    linarith
  have hR : 1 ≤ p.R ^ 2 := by
    unfold R
    rw [div_pow, Real.sq_sqrt (by linarith : 0 ≤ p.T)]
    norm_num
    linarith
  exact ⟨hr1, hL1, hlog, hR⟩

theorem volume_power_le_threshold_dimension_four (p : Parameters 4)
    (hp : p.AdmissibleScales) (A : Set (Space 4)) :
    p.localVolume A ^ p.volumeExponent ≤ p.capacityThreshold 4 := by
  obtain ⟨hr, hL, hlog, _⟩ := p.dimension_four_scale_bounds hp
  have hr0 : 0 ≤ p.r := le_trans (by norm_num) hr
  have hvolume : p.localVolume A ≤ (4 * p.r ^ 2) ^ 2 := by
    have h := p.localVolume_le_cube hr0 A
    nlinarith
  have hbase : 1 ≤ (4 * p.r ^ 2) ^ 2 := by nlinarith [sq_nonneg (p.r - 1)]
  have hβ : 0 ≤ p.volumeExponent := by norm_num [volumeExponent, xi]
  have hβhalf : p.volumeExponent ≤ (1 / 2 : ℝ) := by norm_num [volumeExponent, xi]
  have hpow : p.localVolume A ^ p.volumeExponent ≤ 4 * p.r ^ 2 := by
    calc
      _ ≤ ((4 * p.r ^ 2) ^ 2) ^ p.volumeExponent :=
        Real.rpow_le_rpow ENNReal.toReal_nonneg hvolume hβ
      _ ≤ ((4 * p.r ^ 2) ^ 2) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hbase hβhalf
      _ = _ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ 4 * p.r ^ 2)]
        norm_num
  have hLpow : 1 ≤ p.L ^ ((4 : ℕ) + (101 / 100 : ℝ)) :=
    Real.one_le_rpow hL (by norm_num)
  have hlogpow : 1 ≤ Real.log p.T ^ 6 := one_le_pow₀ hlog
  have hprod : 1 ≤ p.L ^ ((4 : ℕ) + (101 / 100 : ℝ)) * Real.log p.T ^ 6 :=
    one_le_mul_of_one_le_of_one_le hLpow hlogpow
  apply hpow.trans
  unfold capacityThreshold
  nlinarith [mul_le_mul_of_nonneg_left hprod (show 0 ≤ 4 * p.r ^ 2 by positivity)]

/-- Both original tail conclusions in d = 4, uniformly in all admissible scales.
They hold for arbitrary histories and path measures, so in particular for the stopped cleaner. -/
theorem mainEstimate_dimension_four (p : Parameters 4) (hp : p.AdmissibleScales)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (law : FreshLaw 4)
    (stoppedHistory : Ω → Set (Space 4)) :
    p.MainEstimateAtScale μ law stoppedHistory 4 1 1 := by
  obtain ⟨hr, _, _, hR⟩ := p.dimension_four_scale_bounds hp
  have hcap : 0 ≤ p.capacityThreshold 4 := by
    unfold capacityThreshold
    positivity
  have hupperevent : {ω | p.capacityThreshold 4 <
      (p.annularCapacity law (stoppedHistory ω)).toReal} = ∅ := by
    simp [p.annularCapacity_zero_dimension_four hR, not_lt_of_ge hcap]
  have hvolumeevent : {ω | 0 < p.localVolume (stoppedHistory ω) ∧
      p.capacityThreshold 4 < 1 * p.localVolume (stoppedHistory ω) ^ p.volumeExponent} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro ω hω
    have hbound := p.volume_power_le_threshold_dimension_four hp (stoppedHistory ω)
    simpa only [one_mul, not_lt_of_ge hbound] using hω.2
  unfold MainEstimateAtScale
  rw [hupperevent, hvolumeevent, measure_empty]
  norm_num

end Capacity.Parameters
