import Paper62.CompactFunctionalLimit

/-! The coupling, calibration and functional limit of Theorem 1.1 together. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal
namespace Capacity.Paper62

/-- One coefficient per dimension and one extension of the original Poisson
space work for every observation time and every compact time interval. -/
theorem theorem_one_one_joint :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀, ∃ σ ∈ Ioo (0 : ℝ) 1,
      |d * σ^2 / (unitVolumeRadius d^2 * Real.Gamma (1 + 2/(d:ℝ))) - 1| ≤ C * Real.exp (-c*d) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (cfg : Ω → Configuration d),
      UnitPoissonCountLaw μ cfg →
      ∃ (P : Measure (Ω × BrownianTrajectory d)) (_ : IsProbabilityMeasure P),
        HasLaw Prod.fst μ P ∧ StandardBrownianMotion (fun t z => z.2 t) P ∧
        (∀ n : ℕ, 2 ≤ n →
          P {z | ∃ j ≤ n, C * unitVolumeRadius d * (n:ℝ)^(0.48:ℝ) <
            ‖greedyPath (cfg z.1).1 0 j - σ • z.2 j‖} ≤
            ENNReal.ofReal (C * Real.exp (-c * Real.log (2*(n:ℝ))^2))) ∧
        ∀ T : ℝ≥0, TendstoInDistribution
          (fun n z => compactWalkInterpolation T n (greedyPath (cfg z.1).1 0)) atTop
          (fun z => compactBrownianPath T σ z.2) (fun _ => P) P := by
  obtain ⟨c,C,cp,Cp,all⟩ := original_cloud_strong_approximation
  obtain ⟨d₀,large⟩ := eventually_atTop.mp all
  refine ⟨c,C,cp,Cp,d₀,?_⟩
  intro d hd
  obtain ⟨σ,band,cal,cloud⟩ := large d hd
  have pos : 0 < σ := lt_of_lt_of_le (by norm_num : (0:ℝ) < 0.1) band.1
  refine ⟨σ,⟨pos,lt_of_le_of_lt band.2 (by norm_num)⟩,cal,?_⟩
  intro Ω _ μ cfg hp
  obtain ⟨P,hP,orig,bm,tail⟩ := cloud Ω μ cfg hp
  let := hP
  refine ⟨P,hP,orig,bm,tail,?_⟩
  let X (z : Ω × BrownianTrajectory d) := greedyPath (cfg z.1).1 0
  have law := (hp.greedyPath_hasLaw (0:Space d)).comp orig
  let w := bm.toCleanerCoupling law pos
  have bounds : maximalTail w c C := by
    intro n hn
    apply (measure_mono ?_).trans (tail n hn)
    rintro z ⟨j,hj,far⟩
    refine ⟨j,hj,?_⟩
    change _ < dist (X z j) (0 + σ • z.2 j) at far
    rwa [zero_add,dist_eq_norm] at far
  apply compact_limit_of_unit_limit (X:=X) (F:=Prod.snd) (σ:=σ) bm
  exact functional_limit_of_strong_comparison (X:=X) (F:=Prod.snd) law.aemeasurable bm
    (mul_nonneg Cp.le (unitVolumeRadius_pos d).le) (ae_maximal_error_of_tail w cp Cp.le bounds)

end Capacity.Paper62
