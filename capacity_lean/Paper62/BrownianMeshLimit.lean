import Paper62.InterpolationConvergence
import Paper62.SlabDiffusion
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! Brownian scaling and uniform mesh interpolation on the compact time interval. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
namespace Capacity.Paper62

def diffusionUnitPath {d : ℕ} (σ : ℝ) (f : BrownianTrajectory d) : UnitTrajectory d :=
  ⟨fun t => σ • f ⟨(t:ℝ),t.property.1⟩,
    (f.continuous.comp (continuous_subtype_val.subtype_mk _)).const_smul σ⟩

theorem continuous_diffusionUnitPath {d : ℕ} (σ : ℝ) : Continuous (diffusionUnitPath (d:=d) σ) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun v : BrownianTrajectory d × unitInterval => σ • v.1 ⟨(v.2:ℝ),v.2.property.1⟩)
  exact (continuous_eval.comp (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _))).const_smul σ

def brownianDiffusiveScaling {d : ℕ} (n : ℕ) (f : BrownianTrajectory d) : BrownianTrajectory d :=
  ⟨fun t => (Real.sqrt n)⁻¹ • f ((n:ℝ≥0)*t), by fun_prop⟩

theorem brownian_scaling_trajectory_law {d : ℕ} {Z : Type*} [MeasurableSpace Z] {P : Measure Z}
    {F : Z → BrownianTrajectory d} (bm : StandardBrownianMotion (fun t z => F z t) P) {n : ℕ} (pos : 0<n) :
    HasLaw (fun z => brownianDiffusiveScaling n (F z)) (P.map F) P := by
  let r : ℝ≥0 := ⟨Real.sqrt n,Real.sqrt_nonneg _⟩
  have rp : 0<r := Real.sqrt_pos.mpr (Nat.cast_pos.mpr pos)
  have square : r^2=(n:ℝ≥0) := by apply NNReal.eq; exact Real.sq_sqrt (Nat.cast_nonneg n)
  have scaled := standardBrownian_diffusion_rescale bm rp
  rw [square] at scaled
  have law : StandardBrownianMotion (fun t z => brownianDiffusiveScaling n (F z) t) P := scaled
  exact ⟨(measurable_trajectory law.measurable).aemeasurable,standardBrownian_trajectory_unique
    (standardBrownian_trajectory_law law (fun z => (brownianDiffusiveScaling n (F z)).continuous))
    (standardBrownian_trajectory_law bm (fun z => (F z).continuous))⟩

def interpolatedScaledBrownian {d : ℕ} (σ : ℝ) (n : ℕ) (f : BrownianTrajectory d) : UnitTrajectory d :=
  interpolateUnitPath n (diffusionUnitPath σ (brownianDiffusiveScaling (max 1 n) f))

theorem brownian_interpolation_limit {d : ℕ} {Z : Type*} [MeasurableSpace Z] {P : Measure Z} [IsProbabilityMeasure P]
    {F : Z → BrownianTrajectory d} (bm : StandardBrownianMotion (fun t z => F z t) P) (σ : ℝ) :
    TendstoInDistribution (fun n z => interpolatedScaledBrownian σ n (F z)) atTop
      (fun z => diffusionUnitPath σ (F z)) (fun _ => P) P := by
  let f (n : ℕ) (b : BrownianTrajectory d) := interpolateUnitPath n (diffusionUnitPath σ b)
  have mf (n : ℕ) : Measurable (f n) := ((continuous_interpolateUnitPath n).comp (continuous_diffusionUnitPath σ)).measurable
  have mF := measurable_trajectory bm.measurable
  have mlimit := (continuous_diffusionUnitPath σ).measurable.comp mF
  have canon := tendstoInDistribution_of_ae_tendsto (fun n => ((mf n).comp mF).aemeasurable) mlimit.aemeasurable
    (ae_of_all P (fun z => interpolateUnitPath_tendsto (diffusionUnitPath σ (F z))))
  have same (n : ℕ) : HasLaw (fun z => interpolatedScaledBrownian σ n (F z)) (P.map (fun z => f n (F z))) P := by
    have scaled := brownian_scaling_trajectory_law bm (show 0<max 1 n by omega)
    have push : HasLaw (f n) (P.map (fun z => f n (F z))) (P.map F) :=
      ⟨(mf n).aemeasurable,Measure.map_map (mf n) mF⟩
    exact push.comp scaled
  refine ⟨fun n => (same n).aemeasurable,mlimit.aemeasurable,?_⟩
  apply canon.tendsto.congr'
  exact Eventually.of_forall fun n => Subtype.ext (same n).map_eq.symm

end Capacity.Paper62
