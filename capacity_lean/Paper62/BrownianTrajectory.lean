import Paper62.BrownianPathLaw
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.UniformSpace.CompactConvergence

/-! Continuous Euclidean trajectories as a standard Borel state space. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped NNReal

namespace Capacity.Paper62

/-- Full continuous paths with the compact-open Borel sigma algebra. -/
abbrev BrownianTrajectory (d : ℕ) := C(ℝ≥0, Space d)

instance trajectoryMeasurableSpace (d : ℕ) : MeasurableSpace (BrownianTrajectory d) := borel _
instance trajectoryBorelSpace (d : ℕ) : BorelSpace (BrownianTrajectory d) := ⟨rfl⟩

instance trajectoryStandardBorel (d : ℕ) : StandardBorelSpace (BrownianTrajectory d) := by
  let := UniformSpace.metricSpace (BrownianTrajectory d)
  infer_instance

theorem measurable_trajectory_eval {d : ℕ} (t : ℝ≥0) :
    Measurable (fun f : BrownianTrajectory d => f t) :=
  (continuous_eval_const t).measurable

private theorem trajectory_dense_embedding {d : ℕ} :
    MeasurableEmbedding (fun (f : BrownianTrajectory d) (n : ℕ) => f (denseSeq ℝ≥0 n)) := by
  apply (measurable_pi_lambda _ fun n => measurable_trajectory_eval _).measurableEmbedding
  intro f g h
  apply DFunLike.coe_injective
  apply Continuous.ext_on (denseRange_denseSeq ℝ≥0) f.continuous g.continuous
  rintro _ ⟨n,rfl⟩
  exact congrFun h n

/-- Measurability of the path-valued variable follows from its evaluations
on a countable dense sequence. -/
theorem measurable_trajectory {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {F : Ω → BrownianTrajectory d} (hm : ∀ t, Measurable (fun w => F w t)) :
    Measurable F :=
  trajectory_dense_embedding.measurable_comp_iff.mp
    (measurable_pi_lambda _ fun n => hm (denseSeq ℝ≥0 n))

/-- Uniqueness on the compact-open Borel sigma algebra of continuous paths. -/
theorem standardBrownian_trajectory_unique {d : ℕ} {P Q : Measure (BrownianTrajectory d)}
    (hP : StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) P)
    (hQ : StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q) : P = Q := by
  apply trajectory_dense_embedding.map_injective
  let res (f : ℝ≥0 → Space d) (n : ℕ) := f (denseSeq ℝ≥0 n)
  have m : Measurable res := measurable_pi_lambda _ fun n => measurable_pi_apply _
  have hp := brownian_family_path_map_eq
    (brownian_family_of_euclidean hP.gaussian hP.mean hP.covariance hP.continuous_paths) hP.measurable
    (brownian_family_of_euclidean hQ.gaussian hQ.mean hQ.covariance hQ.continuous_paths) hQ.measurable
  have H := congrArg (Measure.map res) hp
  rwa [Measure.map_map m (measurable_pi_lambda _ hP.measurable),
    Measure.map_map m (measurable_pi_lambda _ hQ.measurable)] at H

/-- Transferring a continuous version to its path law gives standard Brownian
motion on the trajectory space, with evaluation as the coordinate process. -/
theorem standardBrownian_trajectory_law {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → Space d} (hB : StandardBrownianMotion B P)
    (hc : ∀ w, Continuous (fun t => B t w)) :
    let F (w : Ω) : BrownianTrajectory d := ⟨_,hc w⟩
    StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) (P.map F) := by
  intro F
  have mF : Measurable F := measurable_trajectory hB.measurable
  have hF : HasLaw F (P.map F) P := ⟨mF.aemeasurable,rfl⟩
  refine ⟨measurable_trajectory_eval,?_,?_,?_,ae_of_all _ fun f => f.continuous⟩
  · constructor
    intro I
    constructor
    have m : Measurable (fun f : BrownianTrajectory d => I.restrict (fun t => f t)) :=
      measurable_pi_lambda _ fun t => measurable_trajectory_eval t.1
    rw [Measure.map_map m mF]
    exact (hB.gaussian.hasGaussianLaw I).isGaussian_map
  · intro t
    exact (hF.integral_comp (measurable_trajectory_eval t).aestronglyMeasurable).symm.trans (hB.mean t)
  · intro i j s t
    exact (hF.covariance_fun_comp
      ((EuclideanSpace.proj i).continuous.measurable.comp (measurable_trajectory_eval s)).aemeasurable
      ((EuclideanSpace.proj j).continuous.measurable.comp (measurable_trajectory_eval t)).aemeasurable).symm.trans
      (hB.covariance i j s t)

end Capacity.Paper62
