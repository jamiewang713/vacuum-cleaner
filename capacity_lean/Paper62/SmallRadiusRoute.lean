import Paper62.SmallInwardRoute
import Paper62.SmallRouteTransfer
import Paper62.SmallRouteReturns
import Paper62.LateHitExponent

/-! The positive-probability small-radius last-exit test on the original
Poisson walk, for a frozen history with the localized cover (4.4). -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped Classical NNReal ENNReal Topology
namespace Capacity.Paper62

private theorem small_route_errors {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ {T S : ℕ} {R : ℝ}, Real.exp (h*d) ≤ T → Real.exp (h*d) ≤ R →
      (S:ℝ) ≤ 8*R^2 → Real.exp (-(Real.log (2*T))^2/4) ≤ ε ∧ Real.exp (-(d:ℝ)) ≤ ε ∧
      Real.exp (-(h/64)*(d:ℝ)^2) ≤ ε ∧ S*Real.exp (-R/64) ≤ ε := by
  have grow := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hh
  have decay := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp grow)).eventually (gt_mem_nhds hε)
  have decay' := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))).eventually (gt_mem_nhds hε)
  obtain ⟨L,hL⟩ := eventually_atTop.mp ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (1/64)
    (by norm_num)).eventually (gt_mem_nhds (show 0 < ε/8 by positivity)))
  filter_upwards [decay,decay',grow.eventually_ge_atTop 4,(Real.tendsto_exp_atTop.comp grow).eventually_ge_atTop L,
    eventually_ge_atTop 64] with d hd hd' large threshold d64
  intro T S R ht hr hS
  change Real.exp (-(h*d)) < ε at hd
  change Real.exp (-(d:ℝ)) < ε at hd'
  have loglo : h*d ≤ Real.log (2*T) := (Real.le_log_iff_exp_le (by linarith [Real.exp_pos (h*d)] )).mpr (by linarith [Real.exp_pos (h*d)])
  change 4 ≤ h*d at large
  have dr : (64:ℝ) ≤ d := by exact_mod_cast d64
  have tail := hL R (threshold.trans hr)
  change R^(2:ℝ)*Real.exp (-(1/64)*R) < ε/8 at tail
  rw [Real.rpow_two,show -(1/64:ℝ)*R = -R/64 by ring] at tail
  refine ⟨(Real.exp_le_exp.mpr ?_).trans hd.le,hd'.le,(Real.exp_le_exp.mpr ?_).trans hd.le,?_⟩
  · nlinarith only [loglo,large,mul_nonneg (show 0 ≤ Real.log (2*T)-4 by linarith) (show 0 ≤ Real.log (2*T) by linarith)]
  · nlinarith only [mul_le_mul_of_nonneg_right dr (show 0 ≤ h*d by positivity)]
  · linarith [mul_le_mul_of_nonneg_right hS (Real.exp_pos (-R/64)).le]

private theorem small_route_on_coupling {d N T m H : ℕ} {R s h σ g ε : ℝ}
    (sc : SmallRouteScales d N R s h T m H) (o x v : Space d) (F : Set (Space d))
    (near : dist v x ≤ s+3*unitVolumeRadius d+3) {Z : Type*} [MeasurableSpace Z]
    (M : Measure Z) [IsProbabilityMeasure M] (W : Z → Path d) (B : ℝ≥0 → Z → Space d)
    (start : M.real {z | W z 0 ∉ F} = 0)
    (inward : g ≤ M.real {z | (∀ t : ℝ≥0, (t:ℝ) ≤ 8*(R/d)^2 → ‖v-o+σ • B t z‖ < 2*R) ∧
      ∀ t : ℝ≥0, (R/d)^2 ≤ (t:ℝ) → (t:ℝ) ≤ 8*(R/d)^2 → ‖v-o+σ • B t z‖ ≤ R-2*(R/d)})
    (compare : M.real {z | ∃ j ≤ N, ((max T j:ℕ):ℝ)^(2/5:ℝ) < dist (W z j) (v+σ • B j z)} ≤ ε)
    (early : M.real {z | ∃ t ≤ (T:ℝ≥0), s/4 < ‖σ • B t z‖} ≤ ε)
    (late : M.real {z | ∃ j : ℕ, s^2 ≤ j ∧ j ≤ T+H ∧ ‖v+σ • B j z-x‖ ≤ 2*s+(j:ℝ)^(2/5:ℝ)} ≤ ε)
    (hit : M.real {z | ∃ j ∈ Finset.Ioc T (T+H), W z j ∈ F ∩ ball o (2.7006*R)} ≤ ε)
    (steps : M.real {z | ∃ j < T+H, Real.sqrt R < ‖σ • (B (j+1:ℕ) z-B j z)‖} ≤ ε) :
    g-5*ε ≤ M.real {z | W z ∈ lastExitRoute (ball o (4*R)) (ball o R) (ball x (2*s)) F T m H} := by
  let E := {z | W z ∈ lastExitRoute (ball o (4*R)) (ball o R) (ball x (2*s)) F T m H}
  let E₀ := {z | W z 0 ∉ F}
  let E₁ := {z | ∃ j ≤ N, ((max T j:ℕ):ℝ)^(2/5:ℝ) < dist (W z j) (v+σ • B j z)}
  let E₂ := {z | ∃ t ≤ (T:ℝ≥0), s/4 < ‖σ • B t z‖}
  let E₃ := {z | ∃ j : ℕ, s^2 ≤ j ∧ j ≤ T+H ∧ ‖v+σ • B j z-x‖ ≤ 2*s+(j:ℝ)^(2/5:ℝ)}
  let E₄ := {z | ∃ j ∈ Finset.Ioc T (T+H), W z j ∈ F ∩ ball o (2.7006*R)}
  let E₅ := {z | ∃ j < T+H, Real.sqrt R < ‖σ • (B (j+1:ℕ) z-B j z)‖}
  let I := {z | (∀ t : ℝ≥0, (t:ℝ) ≤ 8*(R/d)^2 → ‖v-o+σ • B t z‖ < 2*R) ∧
    ∀ t : ℝ≥0, (R/d)^2 ≤ (t:ℝ) → (t:ℝ) ≤ 8*(R/d)^2 → ‖v-o+σ • B t z‖ ≤ R-2*(R/d)}
  have sub : I ⊆ E ∪ (E₀ ∪ (E₁ ∪ (E₂ ∪ (E₃ ∪ (E₄ ∪ E₅))))) := by
    intro z hz
    by_cases bad : z ∈ E₀ ∪ (E₁ ∪ (E₂ ∪ (E₃ ∪ (E₄ ∪ E₅))))
    · exact Or.inr bad
    simp only [mem_union,not_or] at bad
    obtain ⟨a,b,c,e,f,k⟩ := bad
    have time (j : ℕ) (hj : j ≤ T+H) := (Nat.cast_le (α := ℝ).mpr hj).trans sc.terminal_end
    have center (j : ℕ) : dist (v+σ • B j z) o = ‖v-o+σ • B j z‖ := by rw [dist_eq_norm]; congr 1; abel
    apply Or.inl (small_route_transfer sc F o x v (W z) (fun j => v+σ • B j z) (by simpa [E₀] using a) near ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · exact fun j hj => le_of_not_gt fun h => b ⟨j,hj.trans sc.horizon,h⟩
    · intro j hj
      simpa [dist_eq_norm] using (le_of_not_gt fun h' => c ⟨(j:ℝ≥0),Nat.cast_le.mpr hj,h'⟩ : ‖σ • B j z‖ ≤ s/4)
    · intro j hj
      rw [center]
      exact hz.1 j (by simpa using time j hj)
    · intro j hj
      rw [center]
      exact hz.2 j (by simpa using sc.terminal_start.trans (Nat.cast_le.mpr hj.1)) (by simpa using time j hj.2)
    · intro j hj
      rw [dist_eq_norm]
      exact lt_of_not_ge fun hit' => e ⟨j,sc.avoidance.trans (Nat.cast_le.mpr hj.1),hj.2,hit'⟩
    · exact fun j hj hit' => f ⟨j,Finset.mem_Ioc.mpr hj,hit'⟩
    · intro j hj
      rw [dist_comm,dist_add_left,dist_eq_norm,← smul_sub]
      exact le_of_not_gt fun h' => k ⟨j,hj,h'⟩
  have u := inward.trans (measureReal_mono (μ := M) sub)
  change M.real E₀ = 0 at start
  change M.real E₁ ≤ ε at compare
  change M.real E₂ ≤ ε at early
  change M.real E₃ ≤ ε at late
  change M.real E₄ ≤ ε at hit
  change M.real E₅ ≤ ε at steps
  change _ ≤ M.real E
  linarith only [u,start,compare,early,late,hit,steps,
    measureReal_union_le (μ := M) E (E₀ ∪ (E₁ ∪ (E₂ ∪ (E₃ ∪ (E₄ ∪ E₅))))),
    measureReal_union_le (μ := M) E₀ (E₁ ∪ (E₂ ∪ (E₃ ∪ (E₄ ∪ E₅)))),
    measureReal_union_le (μ := M) E₁ (E₂ ∪ (E₃ ∪ (E₄ ∪ E₅))),
    measureReal_union_le (μ := M) E₂ (E₃ ∪ (E₄ ∪ E₅)),
    measureReal_union_le (μ := M) E₃ (E₄ ∪ E₅),measureReal_union_le (μ := M) E₄ E₅]

/-- The small monitors of Proposition 4.1 have an absolute positive route
probability. Each fresh test starts in the frozen history, and its only
history-dependent input is the localized geometric cover (4.4). -/
theorem small_radius_route_through_base.{u} :
    ∃ g h₀ : ℝ, 0 < g ∧ 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α : ℝ, 0 < α → 20*α < h₁ → ∀ h A : ℝ, 0 < h → h ≤ A →
      ∀ᶠ d : ℕ in atTop, ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → ∀ (o x v : Space d) (F : Set (Space d)), MeasurableSet F → v ∈ F →
      ∀ {R s : ℝ}, Real.exp (2*A*d) ≤ R → 100*R^2 ≤ baseHorizon α d →
      Real.exp (h*d) ≤ s → s ≤ 2*Real.exp (A*d) → dist x o ≤ R+4*(R/d) →
      dist v x ≤ s+3*unitVolumeRadius d+3 →
      (∀ u : ℝ, 1 ≤ u → ∃ J : Finset (Space d), (F ∩ ball o (2.7006*R)) ∩ ball v u ⊆ ⋃ z ∈ J, ball z 1 ∧
        (J.card:ℝ) ≤ (5000000*Real.sqrt d)^(8*d)*(max (Real.exp (A*d)) (max s (u+2)))^6) →
      ENNReal.ofReal g ≤ poissonGreedyLaw μ cfg v (lastExitRoute (ball o (4*R)) (ball o R) (ball x (2*s)) F
        ⌊(1/4096)*s^2/d⌋₊ ⌈40*s^2⌉₊ (2*⌈(R/d)^2⌉₊)) := by
  obtain ⟨g,gp,inward⟩ := small_inward_route.{0}
  obtain ⟨b,bp,compare⟩ := route_coupling_through_base.{u}
  obtain ⟨c,cp,hit⟩ := late_localized_hit_through_base.{u}
  refine ⟨g/2,min b c,by positivity,lt_min bp cp,?_⟩
  intro h₁ hp₁ hsmall α hα hαle h A hh hA
  let ε := g/10
  have ep : 0 < ε := by dsimp [ε]; positivity
  have hAp := hh.le.trans hA
  filter_upwards [inward,compare h₁ hp₁ (hsmall.trans (min_le_left ..)) α hα hαle h hh,
    hit h₁ hp₁ (hsmall.trans (min_le_right ..)) α hα hαle h A (1/4096) hh hAp (by norm_num),
    small_route_late_return.{0} hAp hh ep,small_route_scales hh hA,small_route_errors hh ep] with d inward joint hit late scales errors
  intro Ω _ μ cfg hp o x v F mF hv R s hR hN hlo hhi center near cover
  let N := baseHorizon α d
  let T := ⌊(1/4096)*s^2/d⌋₊
  let m := ⌈40*s^2⌉₊
  let H := 2*⌈(R/d)^2⌉₊
  let σ := Real.sqrt ((∫ w, ‖w N‖^2 ∂poissonGreedyLaw μ cfg 0)/(N:ℝ))/Real.sqrt d
  let Z := Path d × BrownianTrajectory d
  obtain ⟨band,M,prob,walk,brown,approx⟩ := joint hp
  change σ ∈ Icc 0.1 0.4 at band
  let := prob
  let B (t : ℝ≥0) (z : Z) := z.2 t
  have hc (z : Z) : Continuous fun t => B t z := z.2.continuous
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
  have sc : SmallRouteScales d N R s h T m H := scales hR hN hlo hhi
  have one : (1:ℝ) ≤ d := by exact_mod_cast sc.dimension
  have rd := div_le_self sc.radius.le one
  have eR : Real.exp (h*d) ≤ R := (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith : h ≤ 2*A) (Nat.cast_nonneg d))).trans hR
  obtain ⟨err₁,err₂,err₃,err₄⟩ := errors sc.cutoff_large eR (sc.terminal_end.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg sc.radius.le (Nat.cast_nonneg d)) rd 2) (by norm_num)))
  have normv : ‖v-o‖ ≤ R+5*(R/d) := by
    rw [← dist_eq_norm]
    linarith [dist_triangle v x o,sc.start_radius]
  have hold := inward brown hc (v-o) sc.radius band normv
  have realBound {E : Set Z} {a : ℝ} (ha : 0 ≤ a) (he : M E ≤ ENNReal.ofReal a) : M.real E ≤ a := by
    simpa only [Measure.real,ENNReal.toReal_ofReal ha] using ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  have hcomp := realBound (Real.exp_pos _).le (approx T sc.cutoff_large ((Nat.le_add_right T H).trans sc.horizon))
  have hearly := realBound (Real.exp_pos _).le (route_early_displacement sc.dimension brown hc
    (Nat.cast_pos.mpr sc.cutoff_pos : (0:ℝ≥0) < T) sc.testRadius (show (0:ℝ) ≤ 1 by norm_num) band (by simpa using sc.cutoff_early))
  have hsteps := realBound (by positivity) (route_increment_tail sc.dimension brown hc band sc.step_radius (T+H))
  let K := F ∩ ball o (2.7006*R)
  have mK : MeasurableSet K := mF.inter measurableSet_ball
  have mHit : MeasurableSet {w : Path d | ∃ j ∈ Finset.Ioc T (T+H), w j ∈ K} := by
    simp only [ofPred_exists,ofPred_and]
    exact MeasurableSet.iUnion fun j => (MeasurableSet.const _).inter (mK.preimage (measurable_pi_apply j))
  have hhit := hit hp v K mK (Real.exp (A*d)) s (T+H) le_rfl hlo sc.horizon cover
  have frozen : M {z | ∃ j ∈ Finset.Ioc T (T+H), W z j ∈ K} ≤ ENNReal.ofReal (Real.exp (-(h/64)*(d:ℝ)^2)) := by
    rw [law.measure_eq mHit,← orig.measure_eq mHit]
    exact hhit
  have mStart : MeasurableSet {w : Path d | w 0 ∉ F} := mF.compl.preimage (measurable_pi_apply 0)
  have start : M.real {z | W z 0 ∉ F} = 0 := by
    rw [law.measureReal_eq mStart,← orig.measureReal_eq mStart]
    simp [hv]
  have cmp_dist (z : Z) (j : ℕ) : dist (W z j) (v+σ • B j z) = ‖z.1 j-σ • z.2 j‖ := by
    change dist (v+z.1 j) (v+σ • z.2 j) = _
    rw [dist_add_left,dist_eq_norm]
  have result := small_route_on_coupling sc o x v F near M W B start hold
    (by simpa only [cmp_dist] using hcomp.trans err₁)
    (by simpa only [one_mul,B] using hearly.trans (by simpa only [one_mul] using err₂))
    (late brown v x band hlo hhi (T+H)) ((realBound (Real.exp_pos _).le frozen).trans err₃)
    (hsteps.trans err₄)
  have mRoute := measurableSet_lastExitRoute (ball o (4*R)) (measurableSet_ball (x := o) (ε := R))
    (measurableSet_ball (x := x) (ε := 2*s)) mF T m H
  have lower := result.trans_eq (law.measureReal_eq (p := fun w =>
    w ∈ lastExitRoute (ball o (4*R)) (ball o R) (ball x (2*s)) F T m H) mRoute)
  apply (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_toReal_le
  change g/2 ≤ (poissonGreedyLaw μ cfg v).real _
  calc
    g/2 = g-5*ε := by dsimp [ε]; ring
    _ ≤ _ := by simpa only [ofPred_mem_eq] using lower

end Capacity.Paper62
