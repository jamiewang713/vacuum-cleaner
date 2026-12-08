import Paper62.BrownianMeshLimit
import Paper62.TheoremOneOne

/-! The functional limit in the uniform topology on C([0,1], ℝᵈ). -/
noncomputable section
open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped Topology NNReal
namespace Capacity.Paper62

private theorem diffusive_error_bound {d n : ℕ} (np : 0<n) (X : Path d) (B : BrownianTrajectory d)
    {σ K : ℝ} (K0 : 0≤K) (error : ∀ j≤n, dist (X j) (σ • B j)≤K*(n:ℝ)^(0.48:ℝ)) :
    dist (rescaledWalkInterpolation n X) (interpolatedScaledBrownian σ n B) ≤ K*(n:ℝ)^(-(0.02:ℝ)) := by
  have nr : 0<(n:ℝ) := Nat.cast_pos.mpr np
  have costs : (Real.sqrt n)⁻¹*(K*(n:ℝ)^(0.48:ℝ))=K*(n:ℝ)^(-(0.02:ℝ)) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_neg nr.le]
    calc
      _ = K*((n:ℝ)^(-(1/2:ℝ))*(n:ℝ)^(0.48:ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add nr]; norm_num
  apply walkInterpolation_distance np _ _ (mul_nonneg K0 (Real.rpow_nonneg nr.le _))
  intro j jn
  let t : ℝ≥0 := ⟨(meshTime n j:ℝ),(meshTime n j).property.1⟩
  have time : (n:ℝ≥0)*t=(j:ℝ≥0) := by
    apply NNReal.eq
    change (n:ℝ)*(meshTime n j:ℝ)=j
    rw [meshTime_val np jn]; field_simp
  change dist ((Real.sqrt n)⁻¹ • X j) (σ • ((Real.sqrt (max 1 n:ℕ))⁻¹ • B
    (((max 1 n:ℕ):ℝ≥0)*t)))≤_
  rw [max_eq_right np,time,smul_comm σ,dist_smul₀,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (error j jn) (by positivity)).trans_eq costs

theorem functional_limit_of_strong_comparison {d : ℕ} {Z : Type*} [MeasurableSpace Z] {P : Measure Z}
    [IsProbabilityMeasure P] {X : Z → Path d} (mx : AEMeasurable X P) {F : Z → BrownianTrajectory d}
    (bm : StandardBrownianMotion (fun t z => F z t) P) {K σ : ℝ} (K0 : 0≤K)
    (errors : ∀ᵐ z ∂P, ∀ᶠ n : ℕ in atTop, ∀ j≤n, dist (X z j) (σ • F z j)≤K*(n:ℝ)^(0.48:ℝ)) :
    TendstoInDistribution (fun n z => rescaledWalkInterpolation n (X z)) atTop
      (fun z => diffusionUnitPath σ (F z)) (fun _ => P) P := by
  let Y (n : ℕ) (z : Z) := rescaledWalkInterpolation n (X z)
  let V (n : ℕ) (z : Z) := interpolatedScaledBrownian σ n (F z)
  have weak := brownian_interpolation_limit bm σ
  have my (n : ℕ) : AEMeasurable (Y n) P := (measurable_rescaledWalkInterpolation n).comp_aemeasurable mx
  apply tendstoInDistribution_of_tendstoInMeasure_sub Y _ weak _ my
  apply tendstoInMeasure_of_tendsto_ae (fun n => ((my n).sub (weak.forall_aemeasurable n)).aestronglyMeasurable)
  filter_upwards [errors] with z bound
  apply Metric.tendsto_nhds.mpr
  intro e ep
  have lim : Tendsto (fun n : ℕ => K*(n:ℝ)^(-(0.02:ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.02)).comp tendsto_natCast_atTop_atTop).const_mul K
  filter_upwards [lim.eventually (gt_mem_nhds ep),bound,eventually_ge_atTop 1] with n small ext n0
  change dist (Y n z-V n z) 0<e
  rw [dist_zero_right,← dist_eq_norm]
  exact (diffusive_error_bound n0 (X z) (F z) K0 ext).trans_lt small

/-- The original walk laws converge after linear interpolation and diffusive
rescaling. The limit is the restriction of σ times a standard Brownian path. -/
theorem poisson_greedy_functional_limit :
    ∀ᶠ d : ℕ in atTop, ∃ σ∈Icc (0.1:ℝ) 0.4, ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
      (cfg : Ω → Configuration d) (hp : UnitPoissonCountLaw μ cfg),
      letI := hp.isProbabilityMeasure
      ∃ (Q : Measure (BrownianTrajectory d)) (_ : IsProbabilityMeasure Q),
        StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q ∧
        TendstoInDistribution (fun n ω => rescaledWalkInterpolation n (greedyPath (cfg ω).1 0)) atTop
          (diffusionUnitPath σ) (fun _ => μ) Q := by
  obtain ⟨c,C,cp,Cp,all⟩ := original_cloud_strong_approximation
  filter_upwards [all] with d dim
  obtain ⟨σ,band,_,cloud⟩ := dim
  refine ⟨σ,band,?_⟩
  intro Ω _ μ cfg hp
  let := hp.isProbabilityMeasure
  obtain ⟨P,hP,orig,bm,tail⟩ := cloud Ω μ cfg hp
  let := hP
  let F : Ω × BrownianTrajectory d → BrownianTrajectory d := Prod.snd
  let Q := P.map F
  let : IsProbabilityMeasure Q := Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  let X (ω : Ω) := greedyPath (cfg ω).1 0
  have xlaw := hp.greedyPath_hasLaw (0:Space d)
  let w := bm.toCleanerCoupling (xlaw.comp orig) (lt_of_lt_of_le (by norm_num : (0:ℝ)<0.1) band.1)
  have bounds : maximalTail w c C := by
    intro n n₂
    apply (measure_mono ?_).trans (tail n n₂)
    rintro z ⟨j,hj,far⟩; refine ⟨j,hj,?_⟩
    change _ < dist (X z.1 j) (0+σ • z.2 j) at far
    rwa [zero_add,dist_eq_norm] at far
  have weak := functional_limit_of_strong_comparison (xlaw.comp orig).aemeasurable bm
    (mul_nonneg Cp.le (unitVolumeRadius_pos d).le) (ae_maximal_error_of_tail w cp Cp.le bounds)
  have limitlaw := standardBrownian_trajectory_law bm (fun z => z.2.continuous)
  refine ⟨Q,inferInstance,limitlaw,?_⟩
  have meas (n : ℕ) : AEMeasurable (fun ω => rescaledWalkInterpolation n (X ω)) μ :=
    (measurable_rescaledWalkInterpolation n).comp_aemeasurable xlaw.aemeasurable
  refine ⟨meas,(continuous_diffusionUnitPath σ).measurable.aemeasurable,?_⟩
  have limEq : (⟨Q.map (diffusionUnitPath σ),Measure.isProbabilityMeasure_map (continuous_diffusionUnitPath σ).measurable.aemeasurable⟩ : ProbabilityMeasure (UnitTrajectory d)) =
      ⟨P.map (fun z : Ω × BrownianTrajectory d => diffusionUnitPath σ z.2),Measure.isProbabilityMeasure_map ((continuous_diffusionUnitPath σ).measurable.comp measurable_snd).aemeasurable⟩ := by
    exact Subtype.ext (Measure.map_map (continuous_diffusionUnitPath σ).measurable measurable_snd)
  rw [limEq]
  apply weak.tendsto.congr'
  exact Eventually.of_forall fun n => Subtype.ext
    ((show HasLaw (fun ω => rescaledWalkInterpolation n (X ω)) _ μ from ⟨meas n,rfl⟩).comp orig).map_eq

end Capacity.Paper62
