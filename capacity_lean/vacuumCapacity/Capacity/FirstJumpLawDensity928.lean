import Capacity.Section4FirstJumpDensity928

/-! Identification of the original Poisson first-jump law with its explicit
radial density. The only model premise is the unit Poisson count law. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal

namespace Capacity

theorem firstJumpDensityLaw928_tail {d : ℕ} (hd : 0 < d)
    {R : ℝ} (hR : 0 ≤ R) :
    firstJumpDensityLaw928 d (ball (0 : Space d) R)ᶜ =
      ENNReal.ofReal (Real.exp (-(unitBallCoefficient d * R ^ d))) := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hκ : 0 < unitBallCoefficient d := unitBallCoefficient_pos d
  have hv : volume.real (ball (0 : Space d) 1) = unitBallCoefficient d := by
    rw [Measure.real, EuclideanSpace.volume_ball, Fintype.card_fin]
    simp only [ENNReal.ofReal_one, one_pow, one_mul]
    exact ENNReal.toReal_ofReal hκ.le
  have hind : (ball (0 : Space d) R)ᶜ.indicator (firstJumpDensity928 d) =
      fun x : Space d => (Ici R).indicator
        (fun r : ℝ => Real.exp (-(unitBallCoefficient d) * r ^ d)) ‖x‖ := by
    funext x
    simp only [Set.indicator, Set.mem_compl_iff, Metric.mem_ball, dist_zero_right,
      not_lt, mem_Ici, firstJumpDensity928, neg_mul]
  have hi : (∫ x in (ball (0 : Space d) R)ᶜ, firstJumpDensity928 d x) =
      Real.exp (-(unitBallCoefficient d * R ^ d)) := by
    rw [← integral_indicator measurableSet_ball.compl, hind,
      integral_fun_norm_addHaar (volume : Measure (Space d))]
    simp only [finrank_euclideanSpace_fin, smul_eq_mul, nsmul_eq_mul, hv]
    have hmul : (fun r : ℝ => r ^ (d - 1) * (Ici R).indicator
        (fun u : ℝ => Real.exp (-(unitBallCoefficient d) * u ^ d)) r) =
        (Ici R).indicator (fun r : ℝ =>
          r ^ (d - 1) * Real.exp (-(unitBallCoefficient d) * r ^ d)) := by
      funext r
      by_cases hr : R ≤ r <;> simp [hr]
    rw [hmul, setIntegral_indicator measurableSet_Ici]
    have htail : (∫ r in Ioi (0 : ℝ) ∩ Ici R,
        r ^ (d - 1) * Real.exp (-(unitBallCoefficient d) * r ^ d)) =
        Real.exp (-(unitBallCoefficient d) * R ^ d) / (d * unitBallCoefficient d) := by
      rcases eq_or_lt_of_le hR with (rfl | hRpos)
      · rw [inter_eq_left.mpr Ioi_subset_Ici_self]
        exact firstJumpDensity928_radial_tail_integral hd le_rfl
      · have hsub : Ici R ⊆ Ioi (0 : ℝ) := fun _ hx => hRpos.trans_le hx
        rw [inter_eq_right.mpr hsub, integral_Ici_eq_integral_Ioi]
        exact firstJumpDensity928_radial_tail_integral hd hRpos.le
    rw [htail]
    field_simp
  rw [firstJumpDensityLaw928, withDensity_apply _ measurableSet_ball.compl,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_firstJumpDensity928 hd).integrableOn
      (Filter.Eventually.of_forall (fun x => (firstJumpDensity928_pos d x).le)), hi]

theorem UnitPoissonCountLaw.firstJumpLaw_eq_density928 {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d) :
    poissonFirstJumpLaw μ config = firstJumpDensityLaw928 d := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : IsProbabilityMeasure (poissonFirstJumpLaw μ config) := hProcess.firstJumpLaw_probability
  have : IsProbabilityMeasure (firstJumpDensityLaw928 d) := firstJumpDensityLaw928_probability hd
  apply OrthogonallyInvariant.eq_radial_withDensity_of_map_norm928 hd
    (hProcess.firstJumpLaw_isometry hd)
    (Measure.absolutelyContinuous_of_le (hProcess.firstJumpLaw_le_volume hd))
    (g := fun r : ℝ => ENNReal.ofReal (Real.exp (-(unitBallCoefficient d * r ^ d))))
    (by fun_prop)
  change (poissonFirstJumpLaw μ config).map norm = (firstJumpDensityLaw928 d).map norm
  apply Measure.ext_of_Ici
  intro R
  rw [Measure.map_apply measurable_norm measurableSet_Ici,
    Measure.map_apply measurable_norm measurableSet_Ici]
  have hpre : (fun x : Space d => ‖x‖) ⁻¹' Ici R = (ball (0 : Space d) R)ᶜ := by
    ext x
    simp
  rw [hpre, hProcess.firstJumpLaw_tail hd R]
  by_cases hR : 0 ≤ R
  · rw [firstJumpDensityLaw928_tail hd hR]
    congr 2
    rw [EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hR]
    change -(R ^ d * (ENNReal.ofReal (unitBallCoefficient d)).toReal) = _
    rw [ENNReal.toReal_ofReal (unitBallCoefficient_nonneg d)]
    ring
  · rw [ball_eq_empty.mpr (le_of_lt (lt_of_not_ge hR))]
    simp

theorem UnitPoissonCountLaw.firstJumpLaw_eq_withDensity928 {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d) :
    poissonFirstJumpLaw μ config =
      volume.withDensity (fun x : Space d =>
        ENNReal.ofReal (Real.exp (-(unitBallCoefficient d * ‖x‖ ^ d)))) :=
  hProcess.firstJumpLaw_eq_density928 hd

end Capacity
