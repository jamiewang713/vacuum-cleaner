import Paper62.OrdinaryCutoffMoment
import Paper62.FreeVariance
import Paper62.FirstJump
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! The diffusion-coefficient estimate in Proposition 2.1(2). -/

noncomputable section
open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal Classical Topology

namespace Capacity.Paper62

theorem abs_L2_sub_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} {f g : Ω → Space d} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |(eLpNorm f 2 μ).toReal-(eLpNorm g 2 μ).toReal| ≤ (eLpNorm (f-g) 2 μ).toReal := by
  rw [toReal_eLpNorm hf.1,toReal_eLpNorm hg.1,toReal_eLpNorm (hf.sub hg).1]
  have h := lpNorm_le_lpNorm_add_lpNorm_sub' (f := f) hg (by norm_num)
  have h' := lpNorm_le_lpNorm_add_lpNorm_sub (f := g) hf (by norm_num)
  exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

private theorem first_endpoint_rms {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hp : UnitPoissonCountLaw μ config) (hd : 2 ≤ d) :
    Real.sqrt (∫ v, ‖v 1‖^2 ∂poissonGreedyLaw μ config 0) =
      unitVolumeRadius d * Real.sqrt (Real.Gamma (1+2/(d : ℝ))) := by
  have hev : Measurable (fun v : Path d => v 1) := measurable_pi_apply _
  have he : (poissonGreedyLaw μ config 0).map (fun v => v 1) = poissonFirstJumpLaw μ config := by
    unfold poissonGreedyLaw poissonFirstJumpLaw
    rw [AEMeasurable.map_map_of_aemeasurable hev.aemeasurable (hp.greedyPath_aemeasurable 0)]
    rfl
  have h := firstJump_secondMoment hp hd
  have hcost : Measurable (fun y : Space d => ‖y‖^(2 : ℕ)) := measurable_id.norm.pow_const 2
  rw [← he,integral_map hev.aemeasurable hcost.aestronglyMeasurable] at h
  rw [h,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (unitVolumeRadius_pos d).le]

/-- The finite-time root-mean-square coefficient differs from the Gamma
reference by at most `3 a_d exp(-c d)` for every `1 ≤ m ≤ N`. -/
theorem ordinary_diffusion_coefficient_through_base.{u} :
    ∃ c h₀ : ℝ, 0 < c ∧ 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α : ℝ, 0 < α → 20*α < h₁ → ∀ᶠ d : ℕ in atTop,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d},
      UnitPoissonCountLaw μ config → ∀ m : ℕ, 1 ≤ m → m ≤ baseHorizon α d →
      |Real.sqrt ((∫ v, ‖v m‖^2 ∂poissonGreedyLaw μ config 0)/m) -
        unitVolumeRadius d * Real.sqrt (Real.Gamma (1+2/(d : ℝ)))| ≤
        3*unitVolumeRadius d*Real.exp (-c*d) := by
  obtain ⟨c,hy,hc,hypos,hfree⟩ := cutoff_diffusive_comparison.{u}
  obtain ⟨hw,hwpos,hord⟩ := ordinary_cutoff_L2_through_base.{u}
  obtain ⟨hr,hrpos,hret⟩ := cutoff_return_through_base.{u}
  refine ⟨min c 1,min hy (min hw hr),lt_min hc zero_lt_one,lt_min hypos (lt_min hwpos hrpos),?_⟩
  intro h₁ hp₁ hh α hα hhα
  have hh' := hh.trans (min_le_right ..)
  filter_upwards [hfree h₁ hp₁ (hh.trans (min_le_left ..)) α hα hhα,
    hord h₁ hp₁ (hh'.trans (min_le_left ..)) α hα hhα,
    hret h₁ hp₁ (hh'.trans (min_le_right ..)) α hα hhα,eventually_ge_atTop 4000000]
    with d hfree hord hret hd₀
  intro Ω _ μ config hp m hm hmN
  have hd : 0 < d := by omega
  let := hp.completion.isProbabilityMeasure
  let cfg : NullMeasurableSpace Ω μ → Configuration d := config
  have hcfg : Measurable cfg := hp.configuration_measurable_completion
  let N := baseHorizon α d
  let a := unitVolumeRadius d
  have ha : 0 < a := unitVolumeRadius_pos d
  let P := cutoffInnovationLaw hd μ.completion
  let X (w : ℕ → NullMeasurableSpace Ω μ × sphere (0 : Space d) 1) := intervalPath cfg 0 (fun j => (w j).1)
  let W (i : ℕ) (w : ℕ → NullMeasurableSpace Ω μ × sphere (0 : Space d) 1) := X w i
  let Y (i : ℕ) (w : ℕ → NullMeasurableSpace Ω μ × sphere (0 : Space d) 1) :=
    (sampledCutoffRun a cfg (0,∅) w i).1
  let Z := freeBlockEndpoint a cfg 0
  let L (f : (ℕ → NullMeasurableSpace Ω μ × sphere (0 : Space d) 1) → Space d) := (eLpNorm f 2 P).toReal
  let η := a*Real.exp (-min c 1*d)
  have htail (w : ℕ → NullMeasurableSpace Ω μ × sphere (0 : Space d) 1) : noiseTail 0 w = w := by
    funext i; simp [noiseTail]
  let := uniformDirection_probability hd
  let : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure
    (Measure.infinitePi (fun _ : ℕ => μ.completion.prod (uniformDirection d))))
  have hX : Measurable X := (measurable_intervalPath hcfg 0).comp
    (measurable_pi_lambda _ (fun j => measurable_fst.comp (measurable_pi_apply j)))
  have hW (i : ℕ) : Measurable (W i) := (measurable_pi_apply i).comp hX
  have hY (i : ℕ) : MemLp (Y i) 2 P := by
    apply MemLp.of_bound (sampledCutoffRun_tip_measurable a hcfg (0,∅) MeasurableSet.empty i).aestronglyMeasurable
      ((i : ℝ)*(1.05*a)) (ae_of_all _ ?_)
    intro w
    simpa only [Y,sampledCutoffRun,dist_zero_right] using (cutoffRun_dist_start ha.le
      (0,∅) (fun j => cfg (w j).1) (fun j => (w j).2) i)
  have hZ (i : ℕ) : MemLp (Z i) 2 P := MemLp.of_bound (freeBlockEndpoint_measurable hcfg a 0 i).aestronglyMeasurable _
    (ae_of_all _ (freeBlockEndpoint_le ha.le cfg 0 i))
  have herr (i : ℕ) (hi : i ≤ N) : eLpNorm (W i-Y i) 2 P ≤ ENNReal.ofReal (a*Real.exp (-(d : ℝ))) :=
    hord hd hp.completion hcfg i hi
  have hWmem (i : ℕ) (hi : i ≤ N) : MemLp (W i) 2 P := by
    have hD : MemLp (W i-Y i) 2 P :=
      ⟨(hW i).aestronglyMeasurable.sub (hY i).1,(herr i hi).trans_lt ENNReal.ofReal_lt_top⟩
    simpa only [sub_add_cancel] using hD.add (hY i)
  have hWY (i : ℕ) (hi : i ≤ N) : |L (W i)-L (Y i)| ≤ η := by
    apply (abs_L2_sub_le (hWmem i hi) (hY i)).trans
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (herr i hi)
    rw [ENNReal.toReal_ofReal (by positivity)] at h
    apply h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ha.le)
    have hmin := mul_le_mul_of_nonneg_right (min_le_right c 1) (Nat.cast_nonneg d)
    linarith only [hmin]
  have hlow (j : ℕ) (hj : d^100 ≤ j) (hjN : j < N) : P {w | ‖Y j w‖ ≤ a*(j : ℝ)^(1/4 : ℝ)} ≤
      ENNReal.ofReal (((j : ℝ)^10)⁻¹) := by
    have h := (hret hd hp.completion hcfg j hj hjN.le 0).trans
      (ENNReal.ofReal_le_ofReal (cutoff_return_scales hd₀ hj).2.2)
    simpa [Y,P,a,mem_closedBall,dist_zero_right] using h
  have hYZ : |L (Y m)-L (Z m)| ≤ η*Real.sqrt m := by
    apply (abs_L2_sub_le (hY m) (hZ m)).trans
    have h := hfree hd hp.completion hcfg N (hm.trans hmN) (baseHorizon_spec α d).2 N le_rfl hlow 0 m hm hmN
    have hdif : cutoffDifference a cfg 0 m = Y m-Z m := by
      funext w
      simp [cutoffDifference,cutoffBlockState,Y,Z,htail]
    rw [hdif] at h
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rw [ENNReal.toReal_ofReal (by positivity)] at hr
    apply hr.trans
    dsimp only [η,a]
    gcongr
    exact min_le_left ..
  have hlaw : P.map X = poissonGreedyLaw μ config 0 :=
    (ordinary_cutoff_stream_law hd hp.completion hcfg 0).trans (congrFun hp.poissonGreedyLaw_completion 0)
  have hrms (j : ℕ) (hj : j ≤ N) :
      Real.sqrt (∫ v, ‖v j‖^2 ∂poissonGreedyLaw μ config 0) = L (W j) := by
    rw [← hlaw,integral_map hX.aemeasurable (((measurable_pi_apply j).norm.pow_const 2).aestronglyMeasurable)]
    change Real.sqrt (∫ w, ‖W j w‖^2 ∂P) = _
    rw [← eLpNorm_two_toReal_sq (hWmem j hj),Real.sqrt_sq ENNReal.toReal_nonneg]
  have hfirst := first_endpoint_rms hp (by omega : 2 ≤ d)
  rw [hrms 1 (hm.trans hmN)] at hfirst
  have hstep : Z 1 = Y 1 := by funext w; simp [Z,freeBlockEndpoint,cutoffBlockState,Y,htail]
  have hZm : L (Z m) = Real.sqrt m * L (Y 1) := by
    simpa only [← hstep] using free_endpoint_L2 hp.completion hcfg hd m
  have hroot : 1 ≤ Real.sqrt m := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by exact_mod_cast hm : (1 : ℝ) ≤ m)
  have hη : 0 ≤ η := mul_nonneg ha.le (Real.exp_pos _).le
  have h₁ := hWY 1 (hm.trans hmN)
  have h₂ := hWY m hmN
  rw [Real.sqrt_div (integral_nonneg (fun _ => sq_nonneg _)),hrms m hmN,← hfirst]
  rw [mul_assoc 3]
  change |L (W m)/Real.sqrt m-L (W 1)| ≤ 3*η
  have h₃ : |L (W m)/Real.sqrt m-L (Y 1)| ≤ 2*η := by
    have hpos : 0 < Real.sqrt m := zero_lt_one.trans_le hroot
    rw [div_sub' hpos.ne',abs_div,abs_of_pos hpos,div_le_iff₀ hpos]
    rw [← hZm]
    have htri := abs_sub_le (L (W m)) (L (Y m)) (L (Z m))
    linarith only [htri,h₂,hYZ,le_mul_of_one_le_right hη hroot]
  have htri := abs_sub_le (L (W m)/Real.sqrt m) (L (Y 1)) (L (W 1))
  rw [abs_sub_comm (L (Y 1)) (L (W 1))] at htri
  linarith only [htri,h₃,h₁]

end Capacity.Paper62
