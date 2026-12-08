import Paper62.ProtectedRace

/-! The local winning-radius measures in the product Bellman argument.
They weight first discoveries by their continuation rewards. -/

noncomputable section
open MeasureTheory Set Metric
open scoped NNReal ENNReal Classical

namespace Capacity.Paper62

def winningRadiusMeasure {d : ℕ} (U : Set (Space d)) (c : Space d) (g : Space d → ℝ) : Measure ℝ :=
  ((volume.restrict U).withDensity (fun w =>
    ENNReal.ofReal (Real.exp (-volume.real (ball c (dist c w) ∩ U))*g w))).map (dist c)

theorem winningRadiusMeasure_apply {d : ℕ} (U : Set (Space d)) (c : Space d) (g : Space d → ℝ)
    {J : Set ℝ} (hJ : MeasurableSet J) :
    winningRadiusMeasure U c g J = ∫⁻ w in ((dist c) ⁻¹' J) ∩ U,
      ENNReal.ofReal (Real.exp (-volume.real (ball c (dist c w) ∩ U))*g w) := by
  have hm : Measurable (dist c) := measurable_const.dist measurable_id
  rw [winningRadiusMeasure,Measure.map_apply hm hJ,withDensity_apply _ (hJ.preimage hm),
    Measure.restrict_restrict (hJ.preimage hm)]

theorem winningRadiusMeasure_finite {d : ℕ} {U : Set (Space d)} (hU : MeasurableSet U) (hu : Bornology.IsBounded U)
    (c : Space d) (g : Space d → ℝ) (hg : ∀ w ∈ U, g w ≤ 1) :
    IsFiniteMeasure (winningRadiusMeasure U c g) := by
  constructor
  rw [winningRadiusMeasure_apply _ _ _ MeasurableSet.univ]
  simp only [preimage_univ,univ_inter]
  apply lt_of_le_of_lt _ (hu.measure_lt_top : volume U < ∞)
  calc
    _ ≤ ∫⁻ _ in U, (1 : ℝ≥0∞) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure (Space d))) hU] with w hw
      apply ENNReal.ofReal_le_one.mpr
      exact (mul_le_of_le_one_right (Real.exp_pos _).le (hg w hw)).trans
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr measureReal_nonneg))
    _ = _ := by simp

theorem winningRadiusMeasure_null_singletons {d : ℕ} (hd : 0 < d) (U : Set (Space d)) (c : Space d)
    (g : Space d → ℝ) : NullSingletonClass (winningRadiusMeasure U c g) := by
  let : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  constructor
  intro r
  rw [winningRadiusMeasure_apply _ _ _ (measurableSet_singleton r)]
  have hz : volume (((dist c) ⁻¹' {r}) ∩ U) = 0 := by
    apply measure_mono_null _ (Measure.addHaar_sphere volume c r)
    exact fun w hw => mem_sphere.mpr ((dist_comm w c).trans hw.1)
  rw [Measure.restrict_eq_zero.mpr hz,lintegral_zero_measure]

end Capacity.Paper62
