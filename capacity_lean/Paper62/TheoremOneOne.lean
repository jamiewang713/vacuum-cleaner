import Paper62.FinalObservation
import Paper62.DimensionDiffusion
import Paper62.OriginalCloudCoupling
import Paper62.Coupling
import Paper62.CouplingWeakLimit

/-! Theorem 1.1 for the given unit-intensity Poisson cloud. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
namespace Capacity.Paper62

theorem original_cloud_strong_approximation :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ d : ℕ in atTop, ∃ σ∈Icc (0.1:ℝ) 0.4,
      |d*σ^2/(unitVolumeRadius d^2*Real.Gamma (1+2/(d:ℝ)))-1|≤C*Real.exp (-c*d) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (cfg : Ω → Configuration d), UnitPoissonCountLaw μ cfg →
      ∃ Q : Measure (Ω × BrownianTrajectory d), IsProbabilityMeasure Q ∧ HasLaw Prod.fst μ Q ∧
        StandardBrownianMotion (fun t z => z.2 t) Q ∧ ∀ n : ℕ, 2≤n →
        Q {z | ∃ j ≤ n, C*unitVolumeRadius d*(n:ℝ)^(0.48:ℝ) <
          ‖greedyPath (cfg z.1).1 0 j-σ • z.2 j‖} ≤ ENNReal.ofReal (C*Real.exp (-c*Real.log (2*(n:ℝ))^2)) := by
  obtain ⟨A,B,H,A1,Bp,hH,induct⟩ := all_scale_return_and_windows.{0,0}
  obtain ⟨D,c,V,Dp,cp,hV,diffuse⟩ := dimension_diffusion_coefficient
  obtain ⟨P,hP,paste⟩ := horizon_maximal_tail_on_stream.{0}
  let h₁ := min H (min V P)
  have h1 : 0<h₁ := lt_min hH (lt_min hV hP)
  let h := Real.log 1.02/12
  have lg := Real.log_pos (by norm_num : (1:ℝ)<1.02)
  have hp : 0<h := by dsimp only [h]; positivity
  have gap : 6*h<Real.log 1.02 := by dsimp only [h]; linarith
  let α := min h₁ h/100
  have pos : 0<α := div_pos (lt_min h1 hp) (by norm_num)
  have sep : 20*α<h₁ := by dsimp only [α]; linarith only [min_le_left h₁ h,h1]
  have small : 6*α<h/4 := by dsimp only [α]; linarith only [min_le_right h₁ h,hp]
  let c' := min c (1/25600000)
  have c'pos : 0<c' := lt_min cp (by norm_num)
  refine ⟨c',10^26,c'pos,by norm_num,?_⟩
  filter_upwards [induct h₁ h1 (min_le_left ..) h α hp gap pos sep small,
    diffuse h₁ h1 ((min_le_right ..).trans (min_le_left ..)) h α hp gap pos sep small,
    paste h₁ h1 ((min_le_right ..).trans (min_le_right ..)) α A B h pos sep (zero_le_one.trans A1) Bp.le hp gap,
    eventually_ge_atTop 1] with d ind coeff paste hd
  obtain ⟨σ,band,cal,unique⟩ := coeff
  refine ⟨σ,band,cal.trans (mul_le_mul (by norm_num) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by norm_num)),?_⟩
  · exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left ..)) (Nat.cast_nonneg d)
  intro Ω _ μ cfg poisson
  let := poisson.completion.isProbabilityMeasure
  let cfg' : NullMeasurableSpace Ω μ → Configuration d := cfg
  have hc : Measurable cfg' := poisson.configuration_measurable_completion
  obtain ⟨returns,windows⟩ := ind poisson.completion hc
  let N := baseHorizon α d
  let ε := 1/(1000*((d:ℝ)+B+1))
  have ef : (1/(10*((d:ℝ)+B+1)))/100=ε := by dsimp only [ε]; field_simp; ring
  have win (T : ℕ) : earlierCoreWindows μ.completion cfg' N T A (Real.exp (h*d)) ε (ε/(10*(d+1))) := by
    intro _ _ _ r lower _ o π ν _
    simpa only [ef] using windows r lower o π ν
  have dt := (unique (NullMeasurableSpace Ω μ) μ.completion cfg' poisson.completion).2
  have power : 2*(1/(1000*((d:ℝ)+D+1)))≤1/4 := by
    rw [mul_one_div]; apply (div_le_iff₀ (by positivity)).mpr; linarith only [Nat.cast_nonneg (α:=ℝ) d,Dp]
  -- The finite slab estimates use the limiting coefficient before taking the
  -- subsequence. Only the path laws, not the original cloud space, need be Polish.
  let X (w : (ℕ → NullMeasurableSpace Ω μ) × BrownianTrajectory d) := intervalPath cfg' 0 w.1
  have mX : Measurable X := (measurable_intervalPath hc 0).comp measurable_fst
  have mp : MeasurePreserving (intervalPath cfg' 0) (Measure.infinitePi fun _ : ℕ => μ.completion) (poissonGreedyLaw μ cfg 0) :=
    ⟨measurable_intervalPath hc 0,(intervalPath_law poisson.completion hc hd 0).trans (congrFun poisson.poissonGreedyLaw_completion 0)⟩
  obtain ⟨M,prob,pathLaw,br,est⟩ := weak_limit_of_finite_path_couplings
    (ν:=poissonGreedyLaw μ cfg 0) mX measurable_snd σ
    (fun n => 10^26*unitVolumeRadius d*(n:ℝ)^(0.48:ℝ))
    (fun n => ENNReal.ofReal (10^26*Real.exp (-(Real.log (2*n))^2/25600000))) (by
      intro S
      obtain ⟨q,hq,stream,brown,finite⟩ := paste poisson.completion hc returns win _ σ power band dt (some S)
      refine ⟨q,hq,mp.comp_hasLaw stream,brown,?_⟩
      intro n n₂ nS
      exact finite n n₂ (by simpa [withinObservation] using nS))
  let := prob
  obtain ⟨Q,hQ,fstLaw,bm,joint⟩ := realize_coupling_on_poisson_cloud poisson measurable_fst pathLaw br
  refine ⟨Q,hQ,fstLaw,bm,?_⟩
  intro n n₂
  let r := 10^26*unitVolumeRadius d*(n:ℝ)^(0.48:ℝ)
  let bad := {v : BrownianTrajectory d × Path d | ∃ j ≤ n, r<‖v.2 j-σ • v.1 j‖}
  have mbad : MeasurableSet bad := by
    have eq : bad = ⋃ j : ℕ, ⋃ (_ : j≤n), {v | r<‖v.2 j-σ • v.1 j‖} := by ext; simp [bad]
    rw [eq]
    exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => measurableSet_lt measurable_const
      (((measurable_pi_apply (X:=fun _ : ℕ => Space d) j).comp measurable_snd).sub (((measurable_trajectory_eval (d:=d) j).comp measurable_fst).const_smul σ)).norm
  have law := joint.measure_eq (p:=fun v => v∈bad) mbad
  change Q _ = M.map (fun w => (w.2,w.1)) bad at law
  rw [Measure.map_apply (measurable_snd.prodMk measurable_fst) mbad] at law
  apply law.le.trans ((est n n₂).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))))
  have expBound := mul_le_mul_of_nonneg_right (min_le_right c (1/25600000:ℝ)) (sq_nonneg (Real.log (2*(n:ℝ))))
  dsimp only [c']; linarith only [expBound]

theorem theorem_one_one : brownianCouplingTheorem := by
  obtain ⟨c,C,cp,Cp,all⟩ := original_cloud_strong_approximation
  obtain ⟨d₀,large⟩ := eventually_atTop.mp all
  refine ⟨c,C,cp,Cp,d₀,?_⟩
  intro d hd
  obtain ⟨σ,band,cal,cloud⟩ := large d hd
  have pos : 0<σ := lt_of_lt_of_le (by norm_num : (0:ℝ)<0.1) band.1
  refine ⟨σ,pos,cal,?_⟩
  intro Ω _ μ cfg poisson
  obtain ⟨Q,hQ,orig,br,tail⟩ := cloud Ω μ cfg poisson
  let := hQ
  let w := br.toCleanerCoupling ((poisson.greedyPath_hasLaw 0).comp orig) pos
  refine ⟨w,rfl,?_⟩
  intro n n₂
  apply (measure_mono ?_).trans (tail n n₂)
  rintro z ⟨j,hj,far⟩
  refine ⟨j,hj,?_⟩
  change _ < dist (greedyPath (cfg z.1).1 0 j) (0+σ • z.2 j) at far
  rwa [zero_add,dist_eq_norm] at far

end Capacity.Paper62
