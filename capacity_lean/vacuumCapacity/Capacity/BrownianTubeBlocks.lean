import Capacity.BrownianTubeSubdivision

/-! Deterministic short Brownian blocks have independent fresh futures.
The event includes the whole path within each block, not just its endpoint. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal ENNReal

namespace Capacity

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- Every one of the first `k` blocks follows the specified small tube step. -/
def brownianTubeBlocks (B : ℝ≥0 → Ω → ℝ) (Δ : ℝ≥0) (a r u : ℝ) : ℕ → Set Ω
  | 0 => univ
  | k + 1 => brownianTubeBlocks B Δ a r u k ∩
      brownianTubeStepEvent (fun s ω ↦ B ((k : ℝ≥0) * Δ + s) ω - B ((k : ℝ≥0) * Δ) ω)
        Δ a r u

omit mΩ in
private theorem measurable_eval_past {s t : ℝ≥0} (hst : s ≤ t) :
    @Measurable Ω ℝ (brownianPast B t) _ (B s) :=
  (measurable_pi_apply (⟨s, hst⟩ : Iic t)).comp
    (comap_measurable (fun ω (s : Iic t) ↦ B s ω))

omit mΩ in
/-- The first `k` tube events are determined by observations through `k*Δ`. -/
theorem brownianTubeBlocks_measurable_past
    (hcont : ∀ ω, Continuous (fun t ↦ B t ω)) (Δ : ℝ≥0) (a r u : ℝ) (k : ℕ) :
    MeasurableSet[brownianPast B ((k : ℝ≥0) * Δ)] (brownianTubeBlocks B Δ a r u k) := by
  induction k with
  | zero => exact MeasurableSet.univ
  | succ k ih =>
    have ht : (k : ℝ≥0) * Δ ≤ ((k + 1 : ℕ) : ℝ≥0) * Δ := by
      push_cast
      nlinarith [show (0 : ℝ≥0) ≤ Δ from zero_le]
    apply MeasurableSet.inter ((brownianPast_mono ht) _ ih)
    apply brownianTubeStepEvent_measurable
      (mΩ := brownianPast B (((k + 1 : ℕ) : ℝ≥0) * Δ))
      (fun ω ↦ ((hcont ω).comp (continuous_const.add continuous_id)).sub continuous_const) Δ
    intro s hs
    apply Measurable.sub (measurable_eval_past (B := B) ?_) (measurable_eval_past ht)
    change (k : ℝ≥0) * Δ + s ≤ ((k + 1 : ℕ) : ℝ≥0) * Δ
    push_cast
    nlinarith [show (0 : ℝ≥0) ≤ Δ from zero_le]

/-- Multiplication of the actual short-block probabilities, using fresh
Brownian increments independent of the entire earlier path. The numerical
subdivision conditions are discharged by the parameter-selection theorem. -/
theorem brownian_tube_blocks_lower
    (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (hcont : ∀ ω, Continuous (fun t ↦ B t ω))
    {lo hi T : ℝ≥0} (hlo : 0 < lo) (hloT : lo ≤ T) (hThi : T ≤ hi)
    {ε u M v : ℝ} (hε : 0 < ε) (hu : 0 < u) (hv : |v| ≤ M)
    {N : ℕ} (hN : 0 < N)
    (hnear : M + ε ≤ (N : ℝ) * Real.sqrt lo)
    (herror : (hi : ℝ) * Real.sqrt hi ≤ gaussianUnitDensityFloor * ε * u ^ 2 * N)
    (k : ℕ) :
    (gaussianUnitDensityFloor * ε / ((N : ℝ) * Real.sqrt hi)) ^ k ≤
      P.real (brownianTubeBlocks B (T / (N : ℝ≥0) ^ 2)
        (v / (N : ℝ) ^ 2) (ε / (N : ℝ) ^ 2) u k) := by
  have : IsProbabilityMeasure P := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  let Δ := T / (N : ℝ≥0) ^ 2
  let a := v / (N : ℝ) ^ 2
  let r := ε / (N : ℝ) ^ 2
  let q := gaussianUnitDensityFloor * ε / ((N : ℝ) * Real.sqrt hi)
  have hq : 0 ≤ q := by
    dsimp [q]
    exact div_nonneg (mul_nonneg gaussianUnitDensityFloor_pos.le hε.le) (by positivity)
  change q ^ k ≤ P.real (brownianTubeBlocks B Δ a r u k)
  induction k with
  | zero => simp [brownianTubeBlocks]
  | succ k ih =>
    let S : ℝ≥0 → Ω → ℝ := fun s ω ↦ B ((k : ℝ≥0) * Δ + s) ω - B ((k : ℝ≥0) * Δ) ω
    have hSc ω : Continuous (fun s ↦ S s ω) :=
      ((hcont ω).comp (continuous_const.add continuous_id)).sub continuous_const
    have hSm s : Measurable (S s) := (hBm _).sub (hBm _)
    have hs := brownian_tube_subdivision_lower (hB.shift ((k : ℝ≥0) * Δ)) hSm
      hlo hloT hThi hε hu hv hN hnear herror
    change q ≤ P.real (brownianTubeStepEvent S Δ a r u) at hs
    let mf := MeasurableSpace.comap (fun ω s ↦ S s ω) inferInstance
    have hfuture : MeasurableSet[mf] (brownianTubeStepEvent S Δ a r u) := by
      apply brownianTubeStepEvent_measurable hSc Δ
      intro s _
      exact (measurable_pi_apply s).comp (comap_measurable (fun ω s ↦ S s ω))
    have hind := (hB.toIsPreBrownianReal.indepFun_shift ((k : ℝ≥0) * Δ)).meas_inter hfuture
      (brownianTubeBlocks_measurable_past hcont Δ a r u k)
    have hprod : P.real (brownianTubeBlocks B Δ a r u (k + 1)) =
        P.real (brownianTubeBlocks B Δ a r u k) * P.real (brownianTubeStepEvent S Δ a r u) := by
      rw [brownianTubeBlocks, inter_comm]
      change (P (brownianTubeStepEvent S Δ a r u ∩ brownianTubeBlocks B Δ a r u k)).toReal = _
      rw [hind, ENNReal.toReal_mul, mul_comm]
      rfl
    rw [hprod, pow_succ]
    exact mul_le_mul ih hs hq measureReal_nonneg

end Capacity
