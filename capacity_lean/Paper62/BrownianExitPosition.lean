import Paper62.BrownianPathLaw
import Paper62.IsotropicResampling
import Paper62.RandomRadiusClock

/-! The law of the Brownian exit displacement at an independent radius. -/

noncomputable section
open MeasureTheory ProbabilityTheory Metric Set
open scoped NNReal ENNReal

namespace Capacity.Paper62

/-- Position at the first sphere exit in the covariance tI/d normalization. -/
def brownianExitPosition {d : ℕ} {Ω : Type*} (B : ℝ≥0 → Ω → Space d) (r : ℝ) (w : Ω) : Space d :=
  (Real.sqrt d)⁻¹ • B (brownianBallExit B r w).toNNReal w

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → Space d} {P : Measure Ω}

theorem measurable_exitPosition (mB : ∀ t, Measurable (B t)) (cB : ∀ w, Continuous (fun t => B t w))
    (r : ℝ) : Measurable (brownianExitPosition B r) :=
  ((measurable_uncurry_of_continuous_of_measurable cB mB).comp
    (((brownianBallExit_measurable mB cB r).ennreal_toNNReal).prodMk measurable_id)).const_smul (Real.sqrt d)⁻¹

theorem measurable_random_exitPosition {A : Type*} [MeasurableSpace A] (mB : ∀ t, Measurable (B t))
    (cB : ∀ w, Continuous (fun t => B t w)) {R : A → ℝ} (mR : Measurable R) :
    Measurable (fun z : A × Ω => brownianExitPosition B (R z.1) z.2) :=
  ((measurable_uncurry_of_continuous_of_measurable cB mB).comp
    (((measurable_random_exit mB cB mR).ennreal_toNNReal).prodMk measurable_snd)).const_smul (Real.sqrt d)⁻¹

omit [MeasurableSpace Ω] in
theorem brownianExitPosition_congr {C : ℝ≥0 → Ω → Space d} (r : ℝ) (w : Ω)
    (h : ∀ t, B t w = C t w) : brownianExitPosition B r w = brownianExitPosition C r w := by
  simp only [brownianExitPosition,brownianBallExit_congr r w h,h]

private theorem exitPosition_isotropic (hB : StandardBrownianMotion B P)
    (hc : ∀ w, Continuous (fun t => B t w)) (r : ℝ) : OrthogonallyInvariant (P.map (brownianExitPosition B r)) := by
  intro e
  let C (t : ℝ≥0) (w : Ω) := e (B t w)
  have mC (t : ℝ≥0) : Measurable (C t) := e.continuous.measurable.comp (hB.measurable t)
  have cC (w : Ω) : Continuous (fun t => C t w) := e.continuous.comp (hc w)
  have hclock (w : Ω) : brownianBallExit C r w = brownianBallExit B r w := by
    simp only [brownianBallExit,C,e.norm_map]
    rfl
  have hpos : e ∘ brownianExitPosition B r = brownianExitPosition C r := by
    funext w
    simp only [Function.comp_apply,brownianExitPosition,hclock,C,e.map_smul]
  let F := {f : ℝ≥0 → Space d // Continuous f}
  let X (w : Ω) : F := ⟨_,hc w⟩
  let Y (w : Ω) : F := ⟨_,cC w⟩
  let eval (t : ℝ≥0) (f : F) := f.1 t
  let stop := brownianExitPosition eval r
  have mstop : Measurable stop := measurable_exitPosition
    (fun t => (measurable_pi_apply t).comp measurable_subtype_coe) (fun f => f.2) r
  have mX : Measurable X := (measurable_pi_lambda _ hB.measurable).subtype_mk
  have mY : Measurable Y := (measurable_pi_lambda _ mC).subtype_mk
  have hlaw : P.map Y = P.map X := continuous_brownian_path_map_eq
    (brownian_family_after_isometry hB.gaussian hB.mean hB.covariance hB.continuous_paths e) mC cC
    (brownian_family_of_euclidean hB.gaussian hB.mean hB.covariance hB.continuous_paths) hB.measurable hc
  rw [Measure.map_map e.continuous.measurable (measurable_exitPosition hB.measurable hc r),hpos]
  change P.map (stop ∘ Y) = P.map (stop ∘ X)
  rw [← Measure.map_map mstop mY,← Measure.map_map mstop mX,hlaw]

/-- For each fixed radius the normalized exit position is uniformly distributed
on its sphere, including the point mass at zero for radius zero. -/
theorem brownian_exit_position_law (hB : StandardBrownianMotion B P) (hd : 0 < d) {r : ℝ} (hr : 0 ≤ r) :
    P.map (brownianExitPosition B r) =
      (uniformDirection d).map (fun θ : sphere (0 : Space d) 1 => r • θ.1) := by
  let : IsProbabilityMeasure P := hB.gaussian.isProbabilityMeasure
  let : IsProbabilityMeasure (uniformDirection d) := uniformDirection_probability hd
  obtain ⟨C,hC,cC,he⟩ := standardBrownian_continuous_version hB
  let Z := brownianExitPosition C r
  let μ := P.map Z
  have mZ : Measurable Z := measurable_exitPosition hC.measurable cC r
  let : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map mZ.aemeasurable
  have hsame : brownianExitPosition B r =ᵐ[P] Z := he.mono fun w hw => (brownianExitPosition_congr r w hw).symm
  have hhit := (brownian_ball_exit_clock hC hd hr).2.2.2
  have hRad : ∀ᵐ x ∂μ, ‖x‖ = r := by
    apply (ae_map_iff mZ.aemeasurable (measurableSet_eq_fun measurable_norm measurable_const)).mpr
    filter_upwards [hhit] with w hw
    have hd₀ : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
    have hnorm : ‖C (brownianBallExit C r w).toNNReal w‖ = Real.sqrt d*r := by
      apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hd₀.le hr)).mp
      rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
      exact hw.2
    change ‖(Real.sqrt d)⁻¹ • _‖ = _
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hd₀.le),hnorm,inv_mul_cancel_left₀ hd₀.ne']
  have hres := isotropic_resample_direction hd (exitPosition_isotropic hC cC r)
  have hs : MeasurePreserving (Prod.snd : Space d × sphere (0 : Space d) 1 → _) (μ.prod (uniformDirection d))
      (uniformDirection d) := measurePreserving_snd
  have hf : (fun z : Space d × sphere (0 : Space d) 1 => ‖z.1‖ • z.2.1) =ᵐ[μ.prod (uniformDirection d)]
      (fun θ : sphere (0 : Space d) 1 => r • θ.1) ∘ Prod.snd := by
    filter_upwards [(measurePreserving_fst (μ := μ) (ν := uniformDirection d)).quasiMeasurePreserving.ae hRad] with z hz
    change ‖z.1‖ • z.2.1 = r • z.2.1
    rw [hz]
  calc
    _ = μ := Measure.map_congr hsame
    _ = _ := hres.symm.trans ((Measure.map_congr hf).trans (by rw [← Measure.map_map (by fun_prop) hs.measurable,hs.map_eq]))

/-- Brownian exit at the norm of an independent isotropic vector reproduces
that vector's full law, including any radial atoms. -/
theorem independent_isotropic_exit_law {A : Type*} [MeasurableSpace A] {ν : Measure A}
    [IsProbabilityMeasure ν] (hB : StandardBrownianMotion B P) (hd : 0 < d)
    (X : A → Space d) (mX : Measurable X) (hi : OrthogonallyInvariant (ν.map X)) :
    (ν.prod P).map (fun z => brownianExitPosition B ‖X z.1‖ z.2) = ν.map X := by
  let : IsProbabilityMeasure P := hB.gaussian.isProbabilityMeasure
  let U := uniformDirection d
  let : IsProbabilityMeasure U := uniformDirection_probability hd
  let : IsProbabilityMeasure (ν.map X) := Measure.isProbabilityMeasure_map mX.aemeasurable
  obtain ⟨C,hC,cC,he⟩ := standardBrownian_continuous_version hB
  have hcmp : (fun z : A × Ω => brownianExitPosition B ‖X z.1‖ z.2) =ᵐ[ν.prod P]
      (fun z => brownianExitPosition C ‖X z.1‖ z.2) := by
    filter_upwards [(measurePreserving_snd (μ := ν) (ν := P)).quasiMeasurePreserving.ae he] with z hz
    exact (brownianExitPosition_congr _ _ hz).symm
  let G (z : A × sphere (0 : Space d) 1) := ‖X z.1‖ • z.2.1
  have mG : Measurable G := ((mX.comp measurable_fst).norm).smul (measurable_subtype_coe.comp measurable_snd)
  have hmix : (ν.prod P).map (fun z => brownianExitPosition C ‖X z.1‖ z.2) = (ν.prod U).map G := by
    have hm := measurable_random_exitPosition hC.measurable cC mX.norm
    ext s hs
    rw [Measure.map_apply hm hs,Measure.map_apply mG hs,Measure.prod_apply (hm hs),Measure.prod_apply (mG hs)]
    apply lintegral_congr
    intro x
    have h := congrArg (fun M : Measure (Space d) => M s) (brownian_exit_position_law hC hd (norm_nonneg (X x)))
    rwa [Measure.map_apply (measurable_exitPosition hC.measurable cC _) hs,Measure.map_apply (by fun_prop) hs] at h
  have hX : MeasurePreserving X ν (ν.map X) := ⟨mX,rfl⟩
  have hprod := hX.prod (MeasurePreserving.id U)
  have hmap : (ν.prod U).map G = ((ν.map X).prod U).map (fun z => ‖z.1‖ • z.2.1) := by
    rw [← hprod.map_eq,Measure.map_map (by fun_prop) hprod.measurable]
    rfl
  exact (Measure.map_congr hcmp).trans (hmix.trans (hmap.trans (isotropic_resample_direction hd hi)))

end Capacity.Paper62
