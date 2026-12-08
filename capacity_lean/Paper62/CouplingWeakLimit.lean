import Paper62.BrownianTrajectory
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! Weak limits of finite-horizon couplings on the full path spaces. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped Topology ENNReal NNReal
namespace Capacity.Paper62

/-- Fixed marginals give tightness. The weak limit retains the marginals
and every upper bound on an open event valid from some index onward. -/
theorem coupling_subsequence {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PolishSpace X] [PolishSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y] (P : ℕ → ProbabilityMeasure (X × Y))
    (left : ∀ i, (P i : Measure (X × Y)).fst = (P 0 : Measure (X × Y)).fst)
    (right : ∀ i, (P i : Measure (X × Y)).snd = (P 0 : Measure (X × Y)).snd) :
    ∃ Q : ProbabilityMeasure (X × Y), (∃ f : ℕ → ℕ, StrictMono f ∧ Tendsto (P ∘ f) atTop (𝓝 Q)) ∧
      (Q : Measure (X × Y)).fst = (P 0 : Measure (X × Y)).fst ∧
      (Q : Measure (X × Y)).snd = (P 0 : Measure (X × Y)).snd ∧
      ∀ G : Set (X × Y), IsOpen G → ∀ b : ℝ≥0∞, (∀ᶠ i in atTop, (P i : Measure (X × Y)) G ≤ b) →
        (Q : Measure (X × Y)) G ≤ b := by
  have tight : IsTightMeasureSet {((p : ProbabilityMeasure (X × Y)) : Measure (X × Y)) | p ∈ range P} := by
    apply IsTightMeasureSet.prodMk
    · apply (isTightMeasureSet_singleton (μ:=(P 0 : Measure (X × Y)).fst)).subset
      rintro _ ⟨_,⟨_,⟨i,rfl⟩,rfl⟩,rfl⟩
      exact left i
    · apply (isTightMeasureSet_singleton (μ:=(P 0 : Measure (X × Y)).snd)).subset
      rintro _ ⟨_,⟨_,⟨i,rfl⟩,rfl⟩,rfl⟩
      exact right i
  have compact := isCompact_closure_of_isTightMeasureSet (S:=range P) tight
  obtain ⟨Q,_,f,strict,lim⟩ := compact.tendsto_subseq (x:=P) (fun n => subset_closure (mem_range_self n))
  refine ⟨Q,⟨f,strict,lim⟩,?_,?_,?_⟩
  · have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ lim continuous_fst
    have same : ∀ i, (P (f i)).map measurable_fst.aemeasurable = (P 0).map measurable_fst.aemeasurable :=
      fun i => Subtype.ext (left (f i))
    exact congrArg (fun p : ProbabilityMeasure X => (p : Measure X))
      (tendsto_nhds_unique h (tendsto_const_nhds.congr (fun i => (same i).symm)))
  · have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ lim continuous_snd
    have same : ∀ i, (P (f i)).map measurable_snd.aemeasurable = (P 0).map measurable_snd.aemeasurable :=
      fun i => Subtype.ext (right (f i))
    exact congrArg (fun p : ProbabilityMeasure Y => (p : Measure Y))
      (tendsto_nhds_unique h (tendsto_const_nhds.congr (fun i => (same i).symm)))
  · intro G hG b hb
    exact (ProbabilityMeasure.le_liminf_measure_open_of_tendsto lim hG).trans
      (liminf_le_of_frequently_le' (strict.tendsto_atTop.eventually hb).frequently)

/-- The coefficient correction is already included in the finite-horizon
estimates. Taking a weak limit on paths avoids a topology on the original
Poisson sample space. The strict error event is open for every fixed n. -/
theorem weak_limit_of_finite_path_couplings {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {X : Z → Path d} {F : Z → BrownianTrajectory d} (mX : Measurable X) (mF : Measurable F)
    {ν : Measure (Path d)} (σ : ℝ) (r : ℕ → ℝ) (b : ℕ → ℝ≥0∞)
    (finite : ∀ S : ℕ, ∃ M : Measure Z, IsProbabilityMeasure M ∧ HasLaw X ν M ∧
      StandardBrownianMotion (fun t z => F z t) M ∧
      ∀ n : ℕ, 2 ≤ n → n ≤ S → M {z | ∃ j ≤ n, r n < ‖X z j - σ • F z j‖} ≤ b n) :
    ∃ Q : Measure (Path d × BrownianTrajectory d), IsProbabilityMeasure Q ∧ HasLaw Prod.fst ν Q ∧
      StandardBrownianMotion (fun t z => z.2 t) Q ∧
      ∀ n : ℕ, 2 ≤ n → Q {z | ∃ j ≤ n, r n < ‖z.1 j - σ • z.2 j‖} ≤ b n := by
  let := UniformSpace.metricSpace (BrownianTrajectory d)
  choose M prob walk br tail using finite
  let pair (z : Z) := (X z,F z)
  have mp : Measurable pair := mX.prodMk mF
  let P (i : ℕ) : ProbabilityMeasure (Path d × BrownianTrajectory d) :=
    ⟨(M i).map pair,Measure.isProbabilityMeasure_map mp.aemeasurable⟩
  have first (i : ℕ) : (P i : Measure (Path d × BrownianTrajectory d)).fst = ν := by
    change ((M i).map pair).map Prod.fst = _
    rw [Measure.map_map measurable_fst mp]
    exact (walk i).map_eq
  have second (i : ℕ) : (P i : Measure (Path d × BrownianTrajectory d)).snd = (M i).map F := by
    exact Measure.map_map measurable_snd mp
  have brown (i : ℕ) : StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) ((M i).map F) :=
    standardBrownian_trajectory_law (br i) (fun z => (F z).continuous)
  obtain ⟨Q,_,fst,snd,pass⟩ := coupling_subsequence P (fun i => (first i).trans (first 0).symm)
    (fun i => (second i).trans ((standardBrownian_trajectory_unique (brown i) (brown 0)).trans (second 0).symm))
  refine ⟨Q,Q.property,⟨measurable_fst.aemeasurable,fst.trans (first 0)⟩,
    (brown 0).pullback measurable_snd ⟨measurable_snd.aemeasurable,snd.trans (second 0)⟩,?_⟩
  intro n n₂
  let G := {z : Path d × BrownianTrajectory d | ∃ j ≤ n, r n < ‖z.1 j - σ • z.2 j‖}
  have op : IsOpen G := by
    change IsOpen {z : Path d × BrownianTrajectory d | ∃ j ≤ n, r n < ‖z.1 j - σ • z.2 j‖}
    simp only [ofPred_exists, ofPred_and]
    apply isOpen_iUnion
    intro j
    by_cases h : j ≤ n
    · simp only [h, ofPred_true, univ_inter]
      exact isOpen_lt continuous_const (((continuous_apply j).comp continuous_fst).sub
        (((continuous_eval_const (j:ℝ≥0)).comp continuous_snd).const_smul σ)).norm
    · simp [h]
  apply pass G op
  filter_upwards [eventually_ge_atTop n] with i hi
  change (M i).map pair G ≤ _
  rw [Measure.map_apply mp op.measurableSet]
  exact tail i n n₂ hi

end Capacity.Paper62
