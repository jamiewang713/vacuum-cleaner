import Capacity.SpatialVolumeGrowth

/-! Diffusive-time H1 decay under a quantified deterministic volume-growth condition.
The stopped history is not asserted to satisfy the condition. Unlike the localized total-mass
bound, this estimate allows an unbounded obstacle whose thickened mass grows like radius^(d/2).
-/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
namespace Capacity

def spatialGrowthCoefficient (d : ℕ) : ℝ :=
  (2 : ℝ) ^ ((d : ℝ) / 2) + 2 * (4 : ℝ) ^ ((d : ℝ) / 2)

def spatialGrowthDecay (d t : ℕ) : ℝ :=
  (t : ℝ) ^ (-(d : ℝ) / 4 + 1 / (100 * (d : ℝ)))

theorem diffusive_spatial_mass_factors (d : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    (2 * Real.sqrt (t : ℝ)) ^ ((d : ℝ) / 2) * timeDecay d t =
        (2 : ℝ) ^ ((d : ℝ) / 2) * spatialGrowthDecay d t ∧
      (4 * Real.sqrt (t : ℝ)) ^ ((d : ℝ) / 2) *
          (Real.sqrt (t : ℝ)) ^ (-(d : ℝ) + 2 / (100 * (d : ℝ))) =
        (4 : ℝ) ^ ((d : ℝ) / 2) * spatialGrowthDecay d t := by
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have hroot (a : ℝ) : (Real.sqrt (t : ℝ)) ^ a = (t : ℝ) ^ (a / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le]
    congr 1
    ring
  constructor
  · rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _), hroot]
    unfold timeDecay spatialGrowthDecay
    rw [mul_assoc, ← Real.rpow_add ht0]
    congr 2
    ring
  · rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _), hroot, hroot]
    unfold spatialGrowthDecay
    rw [mul_assoc, ← Real.rpow_add ht0]
    congr 2
    ring

/-- For every tested radius at least sqrt(t), the retained thickened volume is at most
M*radius^(d/2). H1 then gives t^(-d/4+xi), with an explicit averaging-ball and dimension cost. -/
theorem H1.transition_cthickening_le_diffusive_growth {d : ℕ} (hd : 4 ≤ d)
    {law : Parameters.FreshLaw d} {T C : ℝ} (hH1 : H1 law T C)
    {t : ℕ} (ht : 1 ≤ t) (htT : (t : ℝ) < T) (u : Space d)
    [IsProbabilityMeasure (law u)] (B : Set (Space d)) {s M : ℝ}
    (hs : 0 ≤ s) (hM : 0 ≤ M) (hS : s + 3 * Real.sqrt d ≤ Real.sqrt (t : ℝ))
    (hmass : ∀ ρ : ℝ, Real.sqrt (t : ℝ) ≤ ρ →
      volume (cthickening (Real.sqrt d) B ∩ ball u ρ) ≤
        ENNReal.ofReal (M * ρ ^ ((d : ℝ) / 2))) :
    transitionLaw law t u (cthickening s B) ≤
      (ENNReal.ofReal C * volume (ball (0 : Space d) (s + 3 * Real.sqrt d)) *
        ENNReal.ofReal M) *
          (ENNReal.ofReal (spatialGrowthCoefficient d) * ENNReal.ofReal (spatialGrowthDecay d t)) := by
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have hbase := spatialBallAverage_integral_le_of_volume_growth (t := t) hd C u
    (cthickening (Real.sqrt d) B) (Real.sqrt_pos.mpr ht0) hS hM hmass
  have hfirst := hH1.transition_cthickening_le_spatial_integral (by omega) ht htT u B hs
  change transitionLaw law t u (cthickening s B) ≤
    ∫⁻ z in cthickening (Real.sqrt d) B, spatialBallAverage d t C u (s + 3 * Real.sqrt d) z at hfirst
  obtain ⟨hnear, hfar⟩ := diffusive_spatial_mass_factors d ht
  have hcoeff : ENNReal.ofReal (spatialGrowthCoefficient d) =
      ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) / 2)) +
        2 * ENNReal.ofReal ((4 : ℝ) ^ ((d : ℝ) / 2)) := by
    unfold spatialGrowthCoefficient
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  apply (hfirst.trans hbase).trans_eq
  rw [hnear, hfar, hcoeff,
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((d : ℝ) / 2)),
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ ((d : ℝ) / 2))]
  ring

end Capacity
