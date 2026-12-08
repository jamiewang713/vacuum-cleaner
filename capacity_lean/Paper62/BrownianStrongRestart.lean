import Paper62.BrownianGridRestart
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! Restart of the full Euclidean Brownian path at an almost surely finite
stopping time, including the first exit from a sphere. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace Capacity.Paper62

private def gridTime (n j : ℕ) : ℝ≥0 := j / (n+1)
private def cappedTime (n : ℕ) (u : ℝ≥0∞) : ℝ≥0 := (min u n).toNNReal
private def gridIndex (n : ℕ) (u : ℝ≥0∞) := ⌈cappedTime n u * (n+1)⌉₊

private theorem cappedTime_le (n : ℕ) (u : ℝ≥0∞) (t : ℝ≥0) :
    cappedTime n u ≤ t ↔ u ≤ t ∨ (n : ℝ≥0) ≤ t := by
  rw [← ENNReal.coe_le_coe (r := cappedTime n u),cappedTime,
    ENNReal.coe_toNNReal (ne_of_lt ((min_le_right _ _).trans_lt (ENNReal.natCast_lt_top n))),min_le_iff]
  norm_cast

private theorem gridIndex_le (n j : ℕ) (u : ℝ≥0∞) :
    gridIndex n u ≤ j ↔ cappedTime n u ≤ gridTime n j := by
  simp only [gridIndex,gridTime,Nat.ceil_le]
  exact (le_div_iff₀ (by positivity : (0 : ℝ≥0) < n+1)).symm

private theorem grid_converges (u : ℝ≥0∞) (hu : u < ∞) :
    Tendsto (fun n => gridTime n (gridIndex n u)) atTop (𝓝 u.toNNReal) := by
  lift u to ℝ≥0 using hu.ne with x
  rw [ENNReal.toNNReal_coe]
  apply NNReal.tendsto_coe.mp
  have hden : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  apply ((tendsto_nat_ceil_mul_div_atTop x.coe_nonneg).comp hden).congr'
  filter_upwards [eventually_ge_atTop ⌈x⌉₊] with n hn
  have hx : x ≤ n := (Nat.ceil_le.mp hn)
  have hc : cappedTime n (x : ℝ≥0∞) = x := by
    rw [cappedTime,min_eq_left (by exact_mod_cast hx),ENNReal.toNNReal_coe]
  simp only [Function.comp_apply,gridTime,gridIndex,hc,NNReal.coe_div,NNReal.coe_natCast,
    NNReal.coe_add,NNReal.coe_one]
  rfl

variable {d : ℕ}

private abbrev pathPast (t : ℝ≥0) :=
  euclideanBrownianPast (fun s (f : BrownianTrajectory d) => f s) t

private theorem grid_cells {τ : BrownianTrajectory d → ℝ≥0∞}
    (hτ : ∀ t : ℝ≥0, MeasurableSet[pathPast t] {w | τ w ≤ t}) (n j : ℕ) :
    MeasurableSet[pathPast (gridTime n j)] {w | gridIndex n (τ w) = j} := by
  have hle (k : ℕ) : MeasurableSet[pathPast (gridTime n k)] {w | gridIndex n (τ w) ≤ k} := by
    simp only [gridIndex_le,cappedTime_le]
    by_cases h : (n : ℝ≥0) ≤ gridTime n k
    · simp only [h,or_true,ofPred_true,MeasurableSet.univ]
    · simpa only [h,or_false] using hτ (gridTime n k)
  cases j with
  | zero => simpa only [Nat.le_zero] using hle 0
  | succ j =>
    have hmono : gridTime n j ≤ gridTime n (j+1) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast Nat.le_succ j
    have h := (hle (j+1)).diff ((brownianFamilyPast_mono hmono) _ (hle j))
    convert h using 1
    ext w
    change gridIndex n (τ w) = j+1 ↔ gridIndex n (τ w) ≤ j+1 ∧ ¬gridIndex n (τ w) ≤ j
    omega

private def stoppedObservation (t : ℝ≥0) (f : BrownianTrajectory d) :=
  (t,trajectoryBefore t f)

private theorem continuous_observation : Continuous (Function.uncurry (stoppedObservation (d := d))) :=
  continuous_fst.prodMk continuous_trajectoryBefore

private theorem measurable_observation_past (t : ℝ≥0) :
    Measurable[pathPast t] (stoppedObservation (d := d) t) :=
  measurable_const.prodMk (@measurable_trajectory d _ (pathPast t) (trajectoryBefore t)
    (fun s => euclideanBrownianPast_eval (min_le_right s t)))

private theorem integral_test_tendsto {Ω S : Type*} [MeasurableSpace Ω] [TopologicalSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S] (μ : Measure Ω) [IsFiniteMeasure μ]
    {X : ℕ → Ω → S} {Y : Ω → S} (hm : ∀ n, Measurable (X n))
    (h : ∀ᵐ w ∂μ, Tendsto (fun n => X n w) atTop (𝓝 (Y w))) (g : S →ᵇ ℝ) :
    Tendsto (fun n => ∫ w, g (X n w) ∂μ) atTop (𝓝 (∫ w, g (Y w) ∂μ)) :=
  tendsto_integral_of_dominated_convergence (fun _ => ‖g‖)
    (fun n => (g.continuous.measurable.comp (hm n)).aestronglyMeasurable) (integrable_const _)
    (fun _ => .of_forall fun _ => g.norm_coe_le_norm _) (h.mono fun _ hw => (g.continuous.tendsto _).comp hw)

/-- The elapsed time and the full stopped path are jointly independent of
the recentered trajectory following an almost surely finite stopping time. -/
theorem trajectoryAfter_stopping_restart {Q : Measure (BrownianTrajectory d)}
    (hQ : StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q)
    (τ : BrownianTrajectory d → ℝ≥0∞) (mτ : Measurable τ)
    (hτ : ∀ t : ℝ≥0, MeasurableSet[euclideanBrownianPast (fun s (f : BrownianTrajectory d) => f s) t] {w | τ w ≤ t})
    (hfin : ∀ᵐ w ∂Q, τ w < ∞) :
    let T (f : BrownianTrajectory d) := (τ f).toNNReal
    Q.map (fun f => ((T f,trajectoryBefore (T f) f),trajectoryAfter (T f) f)) =
      (Q.map (fun f => (T f,trajectoryBefore (T f) f))).prod Q := by
  intro T
  let := UniformSpace.metricSpace (BrownianTrajectory d)
  let : IsProbabilityMeasure Q := hQ.gaussian.isProbabilityMeasure
  let C (n : ℕ) (w : BrownianTrajectory d) := gridTime n (gridIndex n (τ w))
  let obs (u : BrownianTrajectory d → ℝ≥0) (w : BrownianTrajectory d) := stoppedObservation (u w) w
  let joint (u : BrownianTrajectory d → ℝ≥0) (w : BrownianTrajectory d) := (obs u w,trajectoryAfter (u w) w)
  let fresh (u : BrownianTrajectory d → ℝ≥0) := Prod.map (obs u) (id (α := BrownianTrajectory d))
  have mObs (u) (hu : Measurable u) : Measurable (obs u) :=
    continuous_observation.measurable.comp (hu.prodMk measurable_id)
  have mJoint (u) (hu : Measurable u) : Measurable (joint u) :=
    (mObs u hu).prodMk (continuous_trajectoryAfter.measurable.comp (hu.prodMk measurable_id))
  have mFresh (u) (hu : Measurable u) : Measurable (fresh u) := (mObs u hu).prodMap measurable_id
  have mT : Measurable T := mτ.ennreal_toNNReal
  have mC (n) : Measurable (C n) := by
    change Measurable (fun w => (⌈(min (τ w) n).toNNReal * (n+1)⌉₊ : ℝ≥0) / (n+1))
    fun_prop
  have prodLaw (u) (hu : Measurable u) : (Q.prod Q).map (fresh u) = (Q.map (obs u)).prod Q :=
    (MeasurePreserving.prod (show MeasurePreserving (obs u) Q (Q.map (obs u)) from ⟨mObs u hu,rfl⟩)
      (MeasurePreserving.id Q)).map_eq
  have hgrid (n : ℕ) : Q.map (joint (C n)) = (Q.prod Q).map (fresh (C n)) := by
    rw [prodLaw _ (mC n)]
    exact trajectoryAfter_countable_restart hQ (fun w => gridIndex n (τ w)) (gridTime n)
      (grid_cells hτ n) (fun j => stoppedObservation (gridTime n j)) (fun j => measurable_observation_past _)
  change Q.map (joint T) = (Q.map (obs T)).prod Q
  rw [← prodLaw T mT]
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  rw [integral_map (mJoint _ mT).aemeasurable g.continuous.aestronglyMeasurable,
    integral_map (mFresh _ mT).aemeasurable g.continuous.aestronglyMeasurable]
  have hCT : ∀ᵐ w ∂Q, Tendsto (fun n => C n w) atTop (𝓝 (T w)) := hfin.mono fun w hw => grid_converges _ hw
  have left := integral_test_tendsto Q (fun n => mJoint _ (mC n))
    (Y := joint T) (hCT.mono fun w hw =>
      ((continuous_observation.prodMk continuous_trajectoryAfter).tendsto (T w,w)).comp
        (hw.prodMk_nhds tendsto_const_nhds)) g
  have right := integral_test_tendsto (Q.prod Q) (fun n => mFresh _ (mC n))
    (Y := fresh T) (((measurePreserving_fst (μ := Q) (ν := Q)).quasiMeasurePreserving.ae hCT).mono
      fun z hz => (((continuous_observation.tendsto (T z.1,z.1)).comp
        (hz.prodMk_nhds tendsto_const_nhds)).prodMk_nhds tendsto_const_nhds)) g
  apply tendsto_nhds_unique left
  apply right.congr'
  apply Filter.Eventually.of_forall
  intro n
  have he := congrArg (fun μ => ∫ x, g x ∂μ) (hgrid n)
  simpa only [integral_map (mJoint _ (mC n)).aemeasurable g.continuous.aestronglyMeasurable,
    integral_map (mFresh _ (mC n)).aemeasurable g.continuous.aestronglyMeasurable] using he.symm

/-- Strong restart at the actual first sphere exit, for every nonnegative
radius in positive dimension. -/
theorem brownian_ball_exit_restart {Q : Measure (BrownianTrajectory d)}
    (hQ : StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q)
    (hd : 0 < d) {r : ℝ} (hr : 0 ≤ r) :
    let τ := brownianBallExit (fun t (f : BrownianTrajectory d) => f t) r
    let T (f : BrownianTrajectory d) := (τ f).toNNReal
    Q.map (fun f => ((T f,trajectoryBefore (T f) f),trajectoryAfter (T f) f)) =
      (Q.map (fun f => (T f,trajectoryBefore (T f) f))).prod Q := by
  apply trajectoryAfter_stopping_restart hQ
  · exact brownianBallExit_measurable hQ.measurable (fun f => f.continuous) r
  · exact brownianBallExit_stopping (fun (f : BrownianTrajectory d) => f.continuous) r
  · exact (brownian_ball_exit_clock hQ hd hr).2.2.2.mono fun _ h => h.1

end Capacity.Paper62
