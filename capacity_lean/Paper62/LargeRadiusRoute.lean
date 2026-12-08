import Paper62.LargeRouteComparable
import Paper62.LargeRouteTransfer
import Paper62.LargeRouteErrors
import Paper62.LateHitExponent

/-! The large-monitor last-exit test of Proposition 4.1 on the original fresh walk. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped Classical NNReal ENNReal Topology
namespace Capacity.Paper62

private theorem large_route_on_coupling {d N T m H : ℕ} {R s h σ g ε : ℝ}
    (sc : LargeRouteScales d N R s h T m H) (o x v : Space d) (F : Set (Space d))
    {Z : Type*} [MeasurableSpace Z] (M : Measure Z) [IsProbabilityMeasure M]
    (W : Z → Path d) (V : Z → BrownianTrajectory d)
    (start : M.real {z | W z 0 ∉ F} = 0)
    (good : g ≤ M.real {z | V z ∈ largeMonitorRoute v x o σ R s T m H})
    (compare : M.real {z | ∃ j ≤ N, ((max T j:ℕ):ℝ)^(2/5:ℝ) < dist (W z j) (v+σ • V z (j:ℕ))} ≤ ε)
    (hit : M.real {z | ∃ j ∈ Finset.Ioc T (T+H), W z j ∈ F ∩ ball o (2.7006*R)} ≤ ε)
    (steps : M.real {z | ∃ j < T+H, Real.sqrt R < ‖σ • (V z (j+1:ℕ)-V z (j:ℕ))‖} ≤ ε) :
    g-3*ε ≤ M.real {z | W z ∈ lastExitRoute (ball o (4*R)) (ball o R) (ball x (2*s)) F T m H} := by
  let E := {z | W z ∈ lastExitRoute (ball o (4*R)) (ball o R) (ball x (2*s)) F T m H}
  let A := {z | W z 0 ∉ F}
  let B := {z | ∃ j ≤ N, ((max T j:ℕ):ℝ)^(2/5:ℝ) < dist (W z j) (v+σ • V z (j:ℕ))}
  let C := {z | ∃ j ∈ Finset.Ioc T (T+H), W z j ∈ F ∩ ball o (2.7006*R)}
  let D := {z | ∃ j < T+H, Real.sqrt R < ‖σ • (V z (j+1:ℕ)-V z (j:ℕ))‖}
  have sub : {z | V z ∈ largeMonitorRoute v x o σ R s T m H} ⊆ E ∪ (A ∪ (B ∪ (C ∪ D))) := by
    intro z hz
    by_cases bad : z ∈ A ∪ (B ∪ (C ∪ D))
    · exact Or.inr bad
    simp only [mem_union,not_or] at bad
    obtain ⟨a,b,c,e⟩ := bad
    apply Or.inl (large_route_transfer sc F o x v (W z) (V z) (by simpa [A] using a) hz ?_ ?_ ?_)
    · exact fun j hj => le_of_not_gt fun p => b ⟨j,hj.trans sc.horizon,p⟩
    · exact fun j hj p => c ⟨j,Finset.mem_Ioc.mpr hj,p⟩
    · intro j hj
      rw [dist_comm,dist_add_left,dist_eq_norm,← smul_sub]
      exact le_of_not_gt fun p => e ⟨j,hj,p⟩
  have total := good.trans (measureReal_mono (μ := M) sub)
  change M.real A = 0 at start
  change M.real B ≤ ε at compare
  change M.real C ≤ ε at hit
  change M.real D ≤ ε at steps
  change _ ≤ M.real E
  linarith only [total,start,compare,hit,steps,measureReal_union_le (μ := M) E (A ∪ (B ∪ (C ∪ D))),
    measureReal_union_le (μ := M) A (B ∪ (C ∪ D)),measureReal_union_le (μ := M) B (C ∪ D),measureReal_union_le (μ := M) C D]

theorem large_radius_route_through_base.{u} :
    ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α : ℝ, 0 < α → 20*α < h₁ → ∀ h A : ℝ, 0 < h → h ≤ A →
      ∀ᶠ d : ℕ in atTop, ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → ∀ (o x v : Space d) (F : Set (Space d)), MeasurableSet F → v ∈ F →
      ∀ {R s : ℝ}, Real.exp (A*d) ≤ s → 1000*s ≤ R → 100*R^2 ≤ baseHorizon α d → dist x o ≤ 2.7*R →
      dist v x ≤ s+3*unitVolumeRadius d+3 →
      (∀ u : ℝ, 1 ≤ u → ∃ J : Finset (Space d), (F ∩ ball o (2.7006*R)) ∩ ball v u ⊆ ⋃ z ∈ J, ball z 1 ∧
        (J.card:ℝ) ≤ (5000000*Real.sqrt d)^(8*d)*(max (Real.exp (A*d)) (max s (u+2)))^6) →
      ENNReal.ofReal (Real.exp (-C*d)) ≤ poissonGreedyLaw μ cfg v (lastExitRoute (ball o (4*R)) (ball o R) (ball x (2*s)) F
        ⌊(1/4096)*s^2/d⌋₊ ⌈40*s^2/d⌉₊ (2*⌈R^2/d⌉₊)) := by
  obtain ⟨B,Bp,route⟩ := large_monitor_brownian_route
  obtain ⟨b,bp,compare⟩ := route_coupling_through_base.{u}
  obtain ⟨c,cp,hit⟩ := late_localized_hit_through_base.{u}
  refine ⟨B+1,min b c,by linarith,lt_min bp cp,?_⟩
  intro h₁ hp₁ hsmall α hα hαle h A hh hA
  filter_upwards [route h hh,compare h₁ hp₁ (hsmall.trans (min_le_left ..)) α hα hαle h hh,
    hit h₁ hp₁ (hsmall.trans (min_le_right ..)) α hα hαle h A (1/4096) hh (hh.le.trans hA) (by norm_num),
    large_route_scales hh,large_route_errors hh (show 0 < B+1 by linarith),eventually_ge_atTop 4] with d route joint hit scales errors hd
  intro Ω _ μ cfg hp o x v F mF hv R s hAlo ratio hN center near cover
  let N := baseHorizon α d
  let T := ⌊(1/4096)*s^2/d⌋₊
  let m := ⌈40*s^2/d⌉₊
  let H := 2*⌈R^2/d⌉₊
  let σ := Real.sqrt ((∫ w, ‖w N‖^2 ∂poissonGreedyLaw μ cfg 0)/(N:ℝ))/Real.sqrt d
  let Z := Path d × BrownianTrajectory d
  have hlo := (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg d))).trans hAlo
  have sc : LargeRouteScales d N R s h T m H := scales hlo ratio hN
  obtain ⟨band,M,prob,walk,brown,approx⟩ := joint hp
  change σ ∈ Icc 0.1 0.4 at band
  let := prob
  let V (t : ℝ≥0) (z : Z) := z.2 t
  have hc (z : Z) : Continuous fun t => V t z := z.2.continuous
  let W (z : Z) (j : ℕ) := v+z.1 j
  have shift : Measurable (fun (w : Path d) (j : ℕ) => v+w j) :=
    measurable_pi_lambda _ fun j => measurable_const.add (measurable_pi_apply j)
  have law : HasLaw W (poissonGreedyLaw μ cfg v) M := by
    refine ⟨(shift.comp measurable_fst).aemeasurable,?_⟩
    change M.map ((fun (w : Path d) (j : ℕ) => v+w j) ∘ Prod.fst) = _
    rw [← Measure.map_map shift measurable_fst,walk.map_eq,congrFun hp.poissonGreedyLaw_eq_translatedFreshLaw v]
    rfl
  have orig : HasLaw (fun ω => greedyPath (cfg ω).1 v) (poissonGreedyLaw μ cfg v) μ :=
    ⟨hp.greedyPath_aemeasurable v,rfl⟩
  have hQ : StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) (M.map Prod.snd) :=
    standardBrownian_trajectory_law brown hc
  have mRoute := measurableSet_largeMonitorRoute v x o σ R s T m H
  have lower := route sc hQ v x o band center near hlo
  rw [Measure.map_apply measurable_snd mRoute] at lower
  have good := ENNReal.toReal_mono (measure_ne_top M _) lower
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at good
  obtain ⟨err₁,err₂,err₃⟩ := errors sc.cutoff_large (hlo.trans (by linarith [sc.testRadius] : s ≤ R)) sc.horizon_size
  have hcomp := ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le (approx T sc.cutoff_large ((Nat.le_add_right T H).trans sc.horizon))
  have hsteps := ENNReal.toReal_le_of_le_ofReal (by positivity) (route_increment_tail sc.dimension brown hc band sc.step_radius (T+H))
  let K := F ∩ ball o (2.7006*R)
  have mK : MeasurableSet K := mF.inter measurableSet_ball
  have mHit : MeasurableSet {w : Path d | ∃ j ∈ Finset.Ioc T (T+H), w j ∈ K} := by
    simp only [ofPred_exists,ofPred_and]
    exact MeasurableSet.iUnion fun j => (MeasurableSet.const _).inter (mK.preimage (measurable_pi_apply j))
  have frozen : M {z | ∃ j ∈ Finset.Ioc T (T+H), W z j ∈ K} ≤ ENNReal.ofReal (Real.exp (-(h/64)*(d:ℝ)^2)) := by
    rw [law.measure_eq mHit,← orig.measure_eq mHit]
    exact hit hp v K mK (Real.exp (A*d)) s (T+H) le_rfl hlo sc.horizon cover
  have mStart : MeasurableSet {w : Path d | w 0 ∉ F} := mF.compl.preimage (measurable_pi_apply 0)
  have start : M.real {z | W z 0 ∉ F} = 0 := by
    rw [law.measureReal_eq mStart,← orig.measureReal_eq mStart]; simp [hv]
  have cmp (z : Z) (j : ℕ) : dist (W z j) (v+σ • z.2 j) = ‖z.1 j-σ • z.2 j‖ := by
    change dist (v+z.1 j) (v+σ • z.2 j) = _; rw [dist_add_left,dist_eq_norm]
  have result := large_route_on_coupling sc o x v F M W Prod.snd start good
    (by simpa only [cmp,Measure.real] using hcomp.trans err₁)
    ((ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le frozen).trans err₂) (hsteps.trans err₃)
  have meas := measurableSet_lastExitRoute (ball o (4*R)) (measurableSet_ball (x := o) (ε := R))
    (measurableSet_ball (x := x) (ε := 2*s)) mF T m H
  have bound := result.trans_eq (law.measureReal_eq (p := fun w =>
    w ∈ lastExitRoute (ball o (4*R)) (ball o R) (ball x (2*s)) F T m H) meas)
  apply (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_toReal_le
  apply le_trans _ bound
  have dr : (4:ℝ) ≤ d := by exact_mod_cast hd
  have eq : Real.exp (-B*d) = Real.exp (-(B+1)*d)*Real.exp d := by rw [← Real.exp_add]; congr 1; ring
  rw [eq]
  linarith only [mul_le_mul_of_nonneg_left (show 4 ≤ Real.exp (d:ℝ) by linarith [Real.add_one_le_exp (d:ℝ)])
    (Real.exp_pos (-(B+1)*(d:ℝ))).le]

end Capacity.Paper62
