import Paper62.LargeRouteTube
import Paper62.BrownianTrajectorySplit

/-! Concatenating the straight Brownian segments of the large-radius
test. Later route tests may depend on the endpoint observed at the cut. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric
open scoped Classical NNReal ENNReal Topology
namespace Capacity.Paper62
variable {d : ℕ}

def segmentTube (σ : ℝ) (T : ℝ≥0) (y : Space d) (r : ℝ) : Set (BrownianTrajectory d) :=
  {f | ∀ t ≤ T, ‖σ • f t-((t:ℝ)/T) • y‖ ≤ r}

/-- The displacement of the segment can itself be the observed endpoint
of an earlier segment. -/
theorem isClosed_segmentTube_joint (σ : ℝ) (T : ℝ≥0) (r : ℝ) :
    IsClosed {p : Space d × BrownianTrajectory d | p.2 ∈ segmentTube σ T p.1 r} := by
  change IsClosed {p : Space d × BrownianTrajectory d | ∀ t ≤ T, ‖σ • p.2 t-((t:ℝ)/T) • p.1‖ ≤ r}
  simp only [ofPred_forall]
  apply isClosed_iInter; intro t; apply isClosed_iInter; intro _
  have h : Continuous (fun p : Space d × BrownianTrajectory d => σ • p.2 t-((t:ℝ)/T) • p.1) := by fun_prop
  exact isClosed_le h.norm continuous_const

theorem measurableSet_segmentTube (σ : ℝ) (T : ℝ≥0) (y : Space d) (r : ℝ) :
    MeasurableSet (segmentTube σ T y r) := by
  change MeasurableSet ((fun f : BrownianTrajectory d => (y,f)) ⁻¹'
    {p : Space d × BrownianTrajectory d | p.2 ∈ segmentTube σ T p.1 r})
  exact (isClosed_segmentTube_joint σ T r).measurableSet.preimage (measurable_const.prodMk measurable_id)

theorem segmentTube_after_past (t T : ℝ≥0) (σ : ℝ) (y : Space d) (r : ℝ) :
    MeasurableSet[euclideanBrownianPast (fun s (f : BrownianTrajectory d) => f s) (t+T)]
      ((trajectoryAfter t) ⁻¹' segmentTube σ T y r) := by
  let P := euclideanBrownianPast (fun s (f : BrownianTrajectory d) => f s) (t+T)
  let F (f : BrownianTrajectory d) := trajectoryBefore T (trajectoryAfter t f)
  have mF : @Measurable _ _ P (trajectoryMeasurableSpace d) F := by
    apply @measurable_trajectory d _ P F
    intro u
    exact (euclideanBrownianPast_eval (V := fun s (f : BrownianTrajectory d) => f s)
      (add_le_add_right (min_le_right u T) t)).sub (euclideanBrownianPast_eval (le_add_of_nonneg_right (zero_le : 0 ≤ T)))
  have eq : (trajectoryAfter t) ⁻¹' segmentTube σ T y r = F ⁻¹' segmentTube σ T y r := by
    ext f
    constructor <;> intro hf s hs <;> simpa only [F,trajectoryBefore,ContinuousMap.coe_mk,min_eq_left hs] using hf s hs
  rw [eq]; exact (measurableSet_segmentTube σ T y r).preimage mF

theorem segmentTube_past (T : ℝ≥0) (σ : ℝ) (y : Space d) (r : ℝ) :
    MeasurableSet[euclideanBrownianPast (fun s (f : BrownianTrajectory d) => f s) T] (segmentTube σ T y r) := by
  let P := euclideanBrownianPast (fun s (f : BrownianTrajectory d) => f s) T
  have m : @Measurable _ _ P (trajectoryMeasurableSpace d) (trajectoryBefore T) :=
    @measurable_trajectory d _ P (trajectoryBefore T) fun s =>
      euclideanBrownianPast_eval (V := fun t (f : BrownianTrajectory d) => f t) (min_le_right s T)
  have eq : segmentTube σ T y r = (trajectoryBefore T) ⁻¹' segmentTube σ T y r := by
    ext f
    constructor <;> intro h s hs <;> simpa only [trajectoryBefore,ContinuousMap.coe_mk,min_eq_left hs] using h s hs
  rw [eq]; exact (measurableSet_segmentTube σ T y r).preimage m

/-- Integrate the fresh route at each endpoint of an eligible prefix.
All dependence on the earlier path is retained in the restricted law. -/
theorem brownian_route_restart_lower {Q : Measure (BrownianTrajectory d)}
    (hQ : StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q) (t : ℝ≥0)
    {U : BrownianTrajectory d → Space d}
    (hU : Measurable[euclideanBrownianPast (fun s (f : BrownianTrajectory d) => f s) t] U)
    {S : Set (BrownianTrajectory d)}
    (hS : MeasurableSet[euclideanBrownianPast (fun s (f : BrownianTrajectory d) => f s) t] S)
    {A : Set (Space d × BrownianTrajectory d)} (mA : MeasurableSet A) {p : ℝ≥0∞}
    (future : ∀ f ∈ S, p ≤ Q {g | (U f,g) ∈ A}) :
    p*Q S ≤ Q (S ∩ {f | (U f,trajectoryAfter t f) ∈ A}) := by
  let := hQ.gaussian.isProbabilityMeasure
  have past := brownianFamilyPast_le (fun i s => (EuclideanSpace.proj i).continuous.measurable.comp (hQ.measurable s)) t
  have mU := hU.mono past le_rfl
  have mS := past S hS
  let F (f : BrownianTrajectory d) := (U f,trajectoryAfter t f)
  have mF : Measurable F := mU.prodMk (measurable_trajectory fun s => (hQ.measurable (t+s)).sub (hQ.measurable t))
  have law := trajectoryAfter_joint_restrict hQ t hU hS
  have sections := measurable_measure_prodMk_left (ν := Q) mA
  calc
    _ = ∫⁻ _ in S, p ∂Q := by simp
    _ ≤ ∫⁻ f in S, Q (Prod.mk (U f) ⁻¹' A) ∂Q := setLIntegral_mono' mS future
    _ = ∫⁻ u, Q (Prod.mk u ⁻¹' A) ∂((Q.restrict S).map U) := (lintegral_map sections mU).symm
    _ = ((Q.restrict S).map F) A := by rw [law,Measure.prod_apply mA]
    _ = _ := by rw [Measure.map_apply mF mA,Measure.restrict_apply (mA.preimage mF),inter_comm]; rfl

theorem brownian_after_lower {Q : Measure (BrownianTrajectory d)}
    (hQ : StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q) (t : ℝ≥0)
    {E F : Set (BrownianTrajectory d)}
    (past : MeasurableSet[euclideanBrownianPast (fun s (f : BrownianTrajectory d) => f s) t] E)
    (mF : MeasurableSet F) : Q E*Q F ≤ Q (E ∩ (trajectoryAfter t) ⁻¹' F) := by
  have pair := brownian_route_restart_lower hQ t (U := fun _ => (0:Space d)) measurable_const past
    (A := (univ : Set (Space d)) ×ˢ F) (MeasurableSet.univ.prod mF) (p := Q F)
    (fun _ _ => by simp only [mem_prod,mem_univ,true_and,ofPred_mem_eq,le_refl])
  have eq : {f : BrownianTrajectory d | ((0:Space d),trajectoryAfter t f) ∈ (univ : Set (Space d)) ×ˢ F} =
      (trajectoryAfter t) ⁻¹' F := by ext f; simp
  rwa [eq,mul_comm] at pair

/-- Two consecutive prescribed tube segments have a single exponential
lower bound. The second constraint uses increments from the actual cut. -/
theorem brownian_two_segment_tube {b M : ℝ} (hb : 0 < b) (hM : 0 ≤ M) :
    ∃ L : ℝ, 0 < L ∧ ∀ {d : ℕ}, 0 < d → ∀ {Q : Measure (BrownianTrajectory d)},
      StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q →
      ∀ (T S : ℝ≥0), 0 < T → 0 < S → ∀ {σ : ℝ}, σ ∈ Icc 0.1 0.4 →
      ∀ (y z : Space d), ‖y‖ ≤ M*Real.sqrt d*Real.sqrt T → ‖z‖ ≤ M*Real.sqrt d*Real.sqrt S →
      ENNReal.ofReal (Real.exp (-L*d)) ≤ Q (segmentTube σ T y (b*Real.sqrt d*Real.sqrt T) ∩
        (trajectoryAfter T) ⁻¹' segmentTube σ S z (b*Real.sqrt d*Real.sqrt S)) := by
  obtain ⟨C,hC,tube⟩ := large_route_linear_tube.{0} hb hM
  refine ⟨2*C,by positivity,?_⟩
  intro d hd Q hQ T S hT hS σ hσ y z hy hz
  let E := segmentTube σ T y (b*Real.sqrt d*Real.sqrt T)
  let F := segmentTube σ S z (b*Real.sqrt d*Real.sqrt S)
  let p := ENNReal.ofReal (Real.exp (-C*d))
  have first : p ≤ Q E := (ENNReal.ofReal_le_ofReal (tube hd hQ (fun f => f.continuous) T hT hσ y hy)).trans ENNReal.ofReal_toReal_le
  have second : p ≤ Q F := (ENNReal.ofReal_le_ofReal (tube hd hQ (fun f => f.continuous) S hS hσ z hz)).trans ENNReal.ofReal_toReal_le
  have past := segmentTube_past T σ y (b*Real.sqrt d*Real.sqrt T)
  have mF := measurableSet_segmentTube σ S z (b*Real.sqrt d*Real.sqrt S)
  calc
    _ = p*p := by dsimp [p]; rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]; congr 2; ring
    _ ≤ Q E*Q F := mul_le_mul' first second
    _ ≤ _ := brownian_after_lower hQ T past mF

theorem brownian_three_segment_tube {b M : ℝ} (hb : 0 < b) (hM : 0 ≤ M) :
    ∃ L : ℝ, 0 < L ∧ ∀ {d : ℕ}, 0 < d → ∀ {Q : Measure (BrownianTrajectory d)},
      StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q →
      ∀ (T U S : ℝ≥0), 0 < T → 0 < U → 0 < S → ∀ {σ : ℝ}, σ ∈ Icc 0.1 0.4 →
      ∀ (x y z : Space d), ‖x‖ ≤ M*Real.sqrt d*Real.sqrt T → ‖y‖ ≤ M*Real.sqrt d*Real.sqrt U →
      ‖z‖ ≤ M*Real.sqrt d*Real.sqrt S →
      ENNReal.ofReal (Real.exp (-L*d)) ≤ Q ((segmentTube σ T x (b*Real.sqrt d*Real.sqrt T) ∩
        (trajectoryAfter T) ⁻¹' segmentTube σ U y (b*Real.sqrt d*Real.sqrt U)) ∩
        (trajectoryAfter (T+U)) ⁻¹' segmentTube σ S z (b*Real.sqrt d*Real.sqrt S)) := by
  obtain ⟨C,hC,pair⟩ := brownian_two_segment_tube hb hM
  obtain ⟨D,hD,one⟩ := large_route_linear_tube.{0} hb hM
  refine ⟨C+D,add_pos hC hD,?_⟩
  intro d hd Q hQ T U S hT hU hS σ band x y z hx hy hz
  have init := pair hd hQ T U hT hU band x y hx hy
  have final := (ENNReal.ofReal_le_ofReal (one hd hQ (fun f => f.continuous) S hS band z hz)).trans ENNReal.ofReal_toReal_le
  have past := brownianFamilyPast_mono (B := fun i s (f : BrownianTrajectory d) => f s i)
    (le_add_of_nonneg_right (zero_le : 0 ≤ U) : T ≤ T+U)
  have mt := past _ (segmentTube_past T σ x (b*Real.sqrt d*Real.sqrt T))
  have mu := segmentTube_after_past T U σ y (b*Real.sqrt d*Real.sqrt U)
  have prob := brownian_after_lower hQ (T+U) (mt.inter mu) (measurableSet_segmentTube σ S z (b*Real.sqrt d*Real.sqrt S))
  rw [show -(C+D)*(d:ℝ) = -C*d+ -D*d by ring,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact (mul_le_mul' init final).trans prob

end Capacity.Paper62
