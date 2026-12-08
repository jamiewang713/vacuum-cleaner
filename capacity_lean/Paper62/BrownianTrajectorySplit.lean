import Paper62.BrownianTrajectory
import Paper62.BrownianBallTail
import Capacity.BrownianEuclideanBlocks

/-! The independent past and future of a continuous vector Brownian path
at a deterministic cut, as full trajectory-valued random variables. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace Capacity.Paper62

variable {d : ℕ}

def trajectoryBefore (t : ℝ≥0) (f : BrownianTrajectory d) : BrownianTrajectory d :=
  ⟨fun s => f (min s t),f.continuous.comp (continuous_id.min continuous_const)⟩

def trajectoryAfter (t : ℝ≥0) (f : BrownianTrajectory d) : BrownianTrajectory d :=
  ⟨fun s => f (t+s)-f t,(f.continuous.comp (continuous_const.add continuous_id)).sub continuous_const⟩

theorem continuous_trajectoryBefore : Continuous (Function.uncurry (trajectoryBefore (d := d))) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : (ℝ≥0 × BrownianTrajectory d) × ℝ≥0 => z.1.2 (min z.2 z.1.1))
  exact continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk
    (continuous_snd.min (continuous_fst.comp continuous_fst)))

theorem continuous_trajectoryAfter : Continuous (Function.uncurry (trajectoryAfter (d := d))) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : (ℝ≥0 × BrownianTrajectory d) × ℝ≥0 => z.1.2 (z.1.1 + z.2)-z.1.2 z.1.1)
  have hf : Continuous (fun z : (ℝ≥0 × BrownianTrajectory d) × ℝ≥0 => z.1.2) := continuous_snd.comp continuous_fst
  have ht : Continuous (fun z : (ℝ≥0 × BrownianTrajectory d) × ℝ≥0 => z.1.1) := continuous_fst.comp continuous_fst
  exact (continuous_eval.comp (hf.prodMk (ht.add continuous_snd))).sub (continuous_eval.comp (hf.prodMk ht))

theorem trajectoryAfter_law {Q : Measure (BrownianTrajectory d)}
    (hQ : StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q) (t : ℝ≥0) :
    HasLaw (trajectoryAfter t) Q Q := by
  have h := standardBrownian_shift hQ t
  have hc (f : BrownianTrajectory d) : Continuous (fun s => f (t+s)-f t) := (trajectoryAfter t f).continuous
  exact ⟨(measurable_trajectory h.measurable).aemeasurable,
    standardBrownian_trajectory_unique (standardBrownian_trajectory_law h hc) hQ⟩

/-- On any event known at the cut, the entire future has the original
Brownian law independently of every variable observed through the cut. -/
theorem trajectoryAfter_joint_restrict {Q : Measure (BrownianTrajectory d)}
    (hQ : StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q)
    (t : ℝ≥0) {A : Type*} [MeasurableSpace A] {U : BrownianTrajectory d → A}
    (hU : Measurable[euclideanBrownianPast (fun s (f : BrownianTrajectory d) => f s) t] U)
    {S : Set (BrownianTrajectory d)}
    (hS : MeasurableSet[euclideanBrownianPast (fun s (f : BrownianTrajectory d) => f s) t] S) :
    (Q.restrict S).map (fun f => (U f,trajectoryAfter t f)) = ((Q.restrict S).map U).prod Q := by
  let E (s : ℝ≥0) (f : BrownianTrajectory d) := f s
  have h := brownian_family_of_euclidean hQ.gaussian hQ.mean hQ.covariance hQ.continuous_paths
  have mf : Measurable[euclideanBrownianFuture E t] (trajectoryAfter t) :=
    @measurable_trajectory d _ (euclideanBrownianFuture E t) (trajectoryAfter t)
      (fun s => euclideanBrownianFuture_eval t s)
  let : IsProbabilityMeasure Q := hQ.gaussian.isProbabilityMeasure
  have mU : Measurable U := hU.mono (brownianFamilyPast_le
    (fun i s => (EuclideanSpace.proj i).continuous.measurable.comp (hQ.measurable s)) t) le_rfl
  have hafter := trajectoryAfter_law hQ t
  have ma : Measurable (trajectoryAfter (d := d) t) := measurable_trajectory
    (fun s => (hQ.measurable (t+s)).sub (hQ.measurable t))
  symm
  apply Measure.prod_eq
  intro s u hs hu
  rw [Measure.map_apply (mU.prodMk ma) (hs.prod hu),Set.mk_preimage_prod,
    Measure.restrict_apply ((mU hs).inter (ma hu)),Measure.map_apply mU hs,Measure.restrict_apply (mU hs)]
  have he := (h.indep_future_past t).meas_inter (mf hu) ((hU hs).inter hS)
  have heq : Q ((trajectoryAfter t) ⁻¹' u) = Q u := (Measure.map_apply ma hu).symm.trans
    (congrArg (fun μ : Measure (BrownianTrajectory d) => μ u) hafter.map_eq)
  rw [heq] at he
  simpa only [inter_assoc,inter_left_comm,inter_comm,mul_comm] using he

/-- Any variable measurable using the path through t is independent of the
entire recentered trajectory after t. -/
theorem trajectoryAfter_joint {Q : Measure (BrownianTrajectory d)}
    (hQ : StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q)
    (t : ℝ≥0) {A : Type*} [MeasurableSpace A] {U : BrownianTrajectory d → A}
    (hU : Measurable[euclideanBrownianPast (fun s (f : BrownianTrajectory d) => f s) t] U) :
    Q.map (fun f => (U f,trajectoryAfter t f)) = (Q.map U).prod Q := by
  simpa only [Measure.restrict_univ] using trajectoryAfter_joint_restrict hQ t hU MeasurableSet.univ

end Capacity.Paper62
