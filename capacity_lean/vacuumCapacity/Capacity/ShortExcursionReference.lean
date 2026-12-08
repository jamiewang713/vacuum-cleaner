import Capacity.CyclicCounting
import Capacity.ShortExcursionGeometry

/-! Quantitative reduction of short confinement to endpoint mass and a
quadratic path envelope. Endpoint and envelope probabilities retain their
actual values; their uniform Poisson numerical estimates are not assumed as
part of the model and are not asserted by this file. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace Classical

namespace Capacity

def inwardAffineScore {d : ℕ} (e : Space d) (a C : ℝ) (y : Space d) : ℝ :=
  -⟪e, y⟫ - C / a

theorem measurable_inwardAffineScore {d : ℕ} (e : Space d) (a C : ℝ) :
    Measurable (inwardAffineScore e a C) := by unfold inwardAffineScore; fun_prop

theorem finitePartialSum_inwardAffineScore {d n : ℕ} [NeZero n]
    (e : Space d) (a C : ℝ) (x : Fin n → Space d) {k : ℕ} (hk : k ≤ n) :
    finitePartialSum (fun i => inwardAffineScore e a C (x i)) k =
      -⟪e, finitePartialSum x k⟫ - (k : ℝ) * (C / a) := by
  rw [finitePartialSum_eq_range _ hk, finitePartialSum_eq_range _ hk]
  simp [inwardAffineScore, Finset.sum_sub_distrib, inner_sum]

def shortInwardScores {d : ℕ} (z e : Space d) (a C K : ℝ) (n : ℕ) : Set (Path d) :=
  {v | (∀ k ≤ n, a * ⟪e, v k - z⟫ ≤ -C * k) ∧ ⟪e, v n - z⟫ ≤ -K * a}

def shortNormFailure {d : ℕ} (z : Space d) (C : ℝ) (n : ℕ) : Set (Path d) :=
  {v | ∃ k ≤ n, C * (d : ℝ) * k < ‖v k - z‖ ^ 2}

theorem measurableSet_shortInwardScores {d : ℕ} (z e : Space d) (a C K : ℝ) (n : ℕ) :
    MeasurableSet (shortInwardScores z e a C K n) := by
  unfold shortInwardScores
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (MeasurableSet.iInter fun k : ℕ => MeasurableSet.iInter fun _ : k ≤ n =>
    measurableSet_le (by fun_prop) measurable_const).inter
    (measurableSet_le (by fun_prop) measurable_const)

theorem measurableSet_shortNormFailure {d : ℕ} (z : Space d) (C : ℝ) (n : ℕ) :
    MeasurableSet (shortNormFailure z C n) := by
  unfold shortNormFailure
  simp only [Set.ofPred_exists, Set.ofPred_and]
  exact MeasurableSet.iUnion fun k : ℕ =>
    (by simp : MeasurableSet {v : Path d | k ≤ n}).inter
      (measurableSet_lt measurable_const (by fun_prop))

theorem cyclicGood_inwardAffineScore_subset {d n : ℕ} [NeZero n]
    (z e : Space d) {a C K : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    {x : Fin n → Space d} (hx : x ∈ cyclicGood (inwardAffineScore e a C) n (K * a)) :
    finiteIncrementPath z x ∈ shortInwardScores z e a C K n := by
  have heq (k : ℕ) : finiteIncrementPath z x k - z = finitePartialSum x k := by
    simp [finiteIncrementPath]
  refine ⟨?_, ?_⟩
  · intro k hk
    have h := hx.1 k hk
    rw [finitePartialSum_inwardAffineScore e a C x hk] at h
    have hs := mul_le_mul_of_nonneg_left h ha.le
    have hc : a * ((k : ℝ) * (C / a)) = C * k := by field_simp
    change a * ⟪e, finiteIncrementPath z x k - z⟫ ≤ -C * k
    rw [heq]
    nlinarith
  · have h := hx.2
    rw [finitePartialSum_inwardAffineScore e a C x le_rfl] at h
    have hn : 0 ≤ (n : ℝ) * (C / a) := by positivity
    change ⟪e, finiteIncrementPath z x n - z⟫ ≤ -K * a
    rw [heq]
    linarith

/-- The finite-product endpoint mass actually used by the cycle argument.
Its score includes the small radial drift C/a. -/
def shortEndpointMass {d : ℕ} (ν : Measure (Space d)) (e : Space d)
    (a C K ρ : ℝ) (n : ℕ) : ℝ≥0∞ :=
  (Measure.pi (fun _ : Fin n => ν))
    (boundedCyclicEndpoint (inwardAffineScore e a C) n (K * a) ρ)

theorem iid_short_scores_lower {d n : ℕ} [NeZero n]
    (ν : Measure (Space d)) [IsProbabilityMeasure ν] (z e : Space d)
    {a C K ρ : ℝ} (ha : 0 < a) (hC : 0 ≤ C) (hK : 0 ≤ K) (hρ : 0 < ρ) :
    ENNReal.ofReal (K * a) * shortEndpointMass ν e a C K ρ n /
        (ENNReal.ofReal ρ * n) ≤
      iidReferencePathLaw ν z n (shortInwardScores z e a C K n) := by
  have h := iid_cyclic_counting_lower ν (measurable_inwardAffineScore e a C)
    (n := n) (b := K * a) (M := ρ) (by positivity) hρ.le
  have hden0 : ENNReal.ofReal ρ * (n : ℝ≥0∞) ≠ 0 := by
    exact mul_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr hρ)
      (by exact_mod_cast (NeZero.ne n))
  have hdenfin : ENNReal.ofReal ρ * (n : ℝ≥0∞) ≠ ∞ := by finiteness
  have hdiv : ENNReal.ofReal (K * a) * shortEndpointMass ν e a C K ρ n /
      (ENNReal.ofReal ρ * n) ≤
        (Measure.pi (fun _ : Fin n => ν)) (cyclicGood (inwardAffineScore e a C) n (K * a)) := by
    apply (ENNReal.div_le_iff hden0 hdenfin).mpr
    simpa only [shortEndpointMass, mul_comm] using h
  apply hdiv.trans
  rw [iidReferencePathLaw_eq_product_map,
    Measure.map_apply (measurable_finiteIncrementPath z n)
      (measurableSet_shortInwardScores z e a C K n)]
  exact measure_mono (fun x hx => cyclicGood_inwardAffineScore_subset z e ha hC hx)

/-- Remove the quadratic-envelope failure from the inward score event. -/
theorem iid_short_confinement_lower {d n : ℕ} [NeZero n]
    (ν : Measure (Space d)) [IsProbabilityMeasure ν]
    {r a C K ρ : ℝ} (hd : 2 ≤ d) (ha : 0 < a) (hr : r = (d : ℝ) * a)
    (hC : 0 ≤ C) (hK : C + 2 < K) (hρ : 0 < ρ) (htime : (n : ℝ) ≤ a ^ 2)
    {z e : Space d} (halign : z = ‖z‖ • e)
    (hzlo : r / 2 ≤ ‖z‖) (hzhi : ‖z‖ < r) :
    ENNReal.ofReal (K * a) * shortEndpointMass ν e a C K ρ n /
        (ENNReal.ofReal ρ * n) -
      iidReferencePathLaw ν z n (shortNormFailure z C n) ≤
      iidReferencePathLaw ν z n (shortBallExcursion 0 r n) := by
  have h := iid_short_scores_lower (n := n) ν z e ha hC (by linarith : 0 ≤ K) hρ
  apply tsub_le_iff_right.mpr
  apply h.trans
  have hsub : shortInwardScores z e a C K n ⊆
      shortBallExcursion 0 r n ∪ shortNormFailure z C n := by
    intro v hv
    by_cases hb : v ∈ shortNormFailure z C n
    · exact Or.inr hb
    · left
      exact shortBallExcursion_of_inward_scores hd ha hr hC hK htime halign hzlo hzhi
        (fun k hk => le_of_not_gt (fun h => hb ⟨k, hk, h⟩)) hv.1 hv.2
  exact (measure_mono hsub).trans (measure_union_le _ _)

/-- Original-model finite bound. It uses only the Poisson laws and numerical
geometry. The endpoint mass and path-envelope failure are not silently
replaced by unproved dimension-uniform estimates. -/
theorem UnitPoissonCountLaw.short_confinement_finite_lower
    {d n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config)
    {r a C K ρ : ℝ} (hd : 2 ≤ d) (ha : 0 < a) (hr : r = (d : ℝ) * a)
    (hC : 0 ≤ C) (hK : C + 2 < K) (hρ : 0 < ρ) (htime : (n : ℝ) ≤ a ^ 2)
    {z e : Space d} (halign : z = ‖z‖ • e)
    (hzlo : r / 2 ≤ ‖z‖) (hzhi : ‖z‖ < r) :
    ENNReal.ofReal (K * a) *
        shortEndpointMass (poissonFirstJumpLaw μ config) e a C K ρ n /
        (ENNReal.ofReal ρ * n) -
      iidReferencePathLaw (poissonFirstJumpLaw μ config) z n (shortNormFailure z C n) -
      finiteComparisonError d n ρ ≤
      poissonGreedyLaw μ config z (shortBallExcursion 0 r n) := by
  have := hProcess.firstJumpLaw_probability
  apply le_trans (tsub_le_tsub_right
    (iid_short_confinement_lower (poissonFirstJumpLaw μ config) hd ha hr hC hK hρ
      htime halign hzlo hzhi) _)
  exact hProcess.capped_reference_event_lower (by omega) z n hρ
    (measurableSet_shortBallExcursion 0 r n) (measurableSet_shortBallExcursion 0 r n)
    (shortBallExcursion_freeze 0 r n) (fun _ _ _ h => h)

end Capacity
