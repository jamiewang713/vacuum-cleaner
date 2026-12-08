import Paper62.InductionPrefixBlocks
import Paper62.InductionClockCoupling
import Paper62.PhysicalClockWindows

/-! Comparison of the ordinary path at every integer time with the physical
Brownian path at the deterministic clock of the rounded Section 5 block. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
namespace Capacity.Paper62

set_option maxHeartbeats 800000 in
theorem induction_grid_comparison.{u} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α A B h : ℝ, 0 < α → 20*α < h₁ → 0 ≤ A → 0 ≤ B → 0 < h → 6*h < Real.log 1.02 →
      ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, baseHorizon α d < n →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → Measurable cfg →
      let ε := 1/(1000*((d:ℝ)+B+1))
      (∀ j ∈ Finset.Ioc (d^100) (n-1), poissonGreedyLaw μ cfg 0 {Y | ‖Y j‖ ≤ (j:ℝ)^(1/4:ℝ)} ≤ ENNReal.ofReal (((j:ℝ)^10)⁻¹)) →
      earlierCoreWindows μ cfg (baseHorizon α d) n A (Real.exp (h*d)) ε (ε/(10*(d+1))) →
      ∀ s : ℕ, let z := Real.log (2*(n:ℝ))
      let b : ℕ := 2^⌊(3/4)*(Real.log n/Real.log 2)⌋₊
      let k := n/b
      let L := 160000*(d:ℝ)^4*b*z^9
      let V := ∫ Y, ‖Y b‖^2 ∂poissonGreedyLaw μ cfg 0
      let Δ := 25*L*Real.sqrt k*z
      let J := k*(n:ℝ)^(2*ε)+100*(d:ℝ)^2*Real.sqrt b*z^3
      ∃ M : Measure ((ℕ → Ω) × BrownianTrajectory d), IsProbabilityMeasure M ∧
        HasLaw Prod.fst (Measure.infinitePi (fun _ : ℕ => μ)) M ∧
        StandardBrownianMotion (fun t w => w.2 t) M ∧
        M {w | ∃ j ≤ n, J+1024*Real.exp 1*Real.sqrt ((Δ+V)*z^2) <
          ‖intervalEndpoint cfg s j w.1-(Real.sqrt d)⁻¹ • w.2 ((V.toNNReal/b)*j)‖} ≤
          ENNReal.ofReal (321*Real.exp (-(Real.log n)^2/32000)) := by
  obtain ⟨H,hH,clock⟩ := induction_clock_coupling.{u}
  obtain ⟨G,hG,prefixes⟩ := induction_prefix_blocks.{u}
  refine ⟨min H G,lt_min hH hG,?_⟩
  intro h₁ h₁p small α A B h hα sep hA hB hh gap
  filter_upwards [clock h₁ h₁p (small.trans (min_le_left ..)) α A B h hα sep hA hB hh gap,
    prefixes h₁ h₁p (small.trans (min_le_right ..)) α A B h hα sep hA hB hh gap,
    free_window_log_size hα (10^9) (by positivity),eventually_ge_atTop 1] with d clock prefixes size hd
  intro n hn Ω _ μ _ cfg hp hc ε prior windows s z b k L V Δ J
  obtain ⟨Q,M,hQ,hM,stream,pair,br,_,ends,_,clocks⟩ := clock n hn hp hc prior windows s
  let := hM
  let : IsProbabilityMeasure Q := hQ.gaussian.isProbabilityMeasure
  let := hp.greedyLaw_isProbabilityMeasure (0:Space d)
  let ν := poissonGreedyLaw μ cfg 0
  let ξ := ν.map (fun Y => Y b)
  let : IsProbabilityMeasure ξ := Measure.isProbabilityMeasure_map (measurable_pi_apply b).aemeasurable
  let Z := (ℕ → Ω) × ((Fin k → Space d) × BrownianTrajectory d)
  let F (w : Z) := w.2.2
  have path : HasLaw F Q M := (measurePreserving_snd (μ:=Measure.pi (fun _ : Fin k => ξ)) (ν:=Q)).comp_hasLaw pair
  let π (w : Z) := (w.1,F w)
  have mπ : Measurable π := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have mf : HasLaw (Prod.snd : (ℕ → Ω) × BrownianTrajectory d → _) Q (M.map π) :=
    ⟨measurable_snd.aemeasurable,(Measure.map_map measurable_snd mπ).trans path.map_eq⟩
  refine ⟨M.map π,Measure.isProbabilityMeasure_map mπ.aemeasurable,
    ⟨measurable_fst.aemeasurable,(Measure.map_map measurable_fst mπ).trans stream.map_eq⟩,hQ.pullback measurable_snd mf,?_⟩
  have big : 10^12*((d:ℝ)+1) ≤ Real.log n := by nlinarith only [size n hn,Nat.cast_nonneg (α:=ℝ) d]
  have bn := (induction_block_scales hd big).2.1
  change b ≤ n at bn
  have bp : 0 < b := Nat.two_pow_pos _
  have np := bp.trans_le bn
  have kp : 0 < k := Nat.div_pos bn bp
  have kn : k ≤ n := Nat.div_le_self ..
  have lx : Real.log n ≤ z := by
    dsimp only [z]; rw [Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr np.ne')]
    linarith [Real.log_two_gt_d9]
  have z₂ : 2 ≤ z := by linarith [Nat.cast_nonneg (α:=ℝ) d]
  have zpos : 0 < z := by linarith
  have Δpos : 0 < Δ := by dsimp only [Δ,L]; positivity
  let D : ℝ≥0 := ⟨Δ,Δpos.le⟩
  let mean := V.toNNReal
  have Vpos : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
  have mval : (mean:ℝ) = V := Real.coe_toNNReal _ Vpos
  let X (w : ℕ → Ω) (i : Fin k) := intervalEndpoint cfg (s+i.val*b) b w
  let v (w : Z) (i : Fin k) := (sampledSphereExitRecords w.2 i).2.1
  let K := 1024*Real.exp 1*Real.sqrt ((Δ+V)*z^2)
  let E := Real.exp (-(Real.log n)^2/32000)
  let A₁ := {w | ∃ i ≤ k, ∃ j ≤ b, i*b+j ≤ n ∧ J < ‖intervalEndpoint cfg s (i*b+j) w-exitPrefixSum (X w) i‖}
  let A₂ := {w : Z | ∃ i ≤ k, ∃ t ∈ Icc ((i:ℝ≥0)*mean) ((i:ℝ≥0)*mean+mean),
    K < ‖exitPrefixSum (X w.1) i-(Real.sqrt d)⁻¹ • F w t‖}
  have hA₁ : M (Prod.fst ⁻¹' A₁) ≤ ENNReal.ofReal (218*E) :=
    (Measure.le_map_apply measurable_fst.aemeasurable _).trans (by rw [stream.map_eq]; exact prefixes n hn hp hc prior windows s)
  have hclock : M {w | (D:ℝ) < clockDeviation (fun i => (v w i:ℝ)) mean} ≤ ENNReal.ofReal (102*E) := by
    rw [mval]; exact clocks
  have hA₂ := physical_block_windows hd np kn hQ path v (fun w => X w.1) mean (Δ:=D) Δpos
    (ends.mono fun _ h => h.2) hclock (p:=z^2) (by nlinarith [sq_nonneg (z-1)])
    (by change 2*z ≤ z^2; nlinarith only [mul_nonneg zpos.le (show 0 ≤ z-2 by linarith)])
  simp only [NNReal.coe_add,mval] at hA₂
  change M A₂ ≤ _ at hA₂
  let bad := {w : (ℕ → Ω) × BrownianTrajectory d | ∃ j ≤ n, J+K <
    ‖intervalEndpoint cfg s j w.1-(Real.sqrt d)⁻¹ • w.2 ((mean/b)*j)‖}
  have mbad : MeasurableSet bad := by
    have eq : bad = ⋃ j : ℕ, ⋃ (_ : j ≤ n), {w | J+K <
        ‖intervalEndpoint cfg s j w.1-(Real.sqrt d)⁻¹ • w.2 ((mean/b)*j)‖} := by ext; simp [bad]
    rw [eq]
    refine MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => measurableSet_lt measurable_const ?_
    have endpt : Measurable (intervalEndpoint cfg s j) := (measurable_pi_apply j).comp (measurable_intervalPath hc s)
    exact ((endpt.comp measurable_fst).sub (((measurable_trajectory_eval (d:=d) ((mean/b)*j)).comp measurable_snd).const_smul (Real.sqrt d)⁻¹)).norm
  change M.map π bad ≤ _
  rw [Measure.map_apply mπ mbad]
  apply (measure_mono (t:=Prod.fst ⁻¹' A₁ ∪ A₂) ?_).trans ((measure_union_le ..).trans ((add_le_add hA₁ hA₂).trans ?_))
  · rintro w ⟨j,hj,far⟩
    by_contra good
    let q := j/b
    let a := j%b
    have qk : q ≤ k := Nat.div_le_div_right hj
    have ab : a ≤ b := (Nat.mod_lt _ bp).le
    have split : q*b+a = j := by simpa [Nat.mul_comm,Nat.add_comm,q,a] using Nat.mod_add_div j b
    have close₁ : ‖intervalEndpoint cfg s j w.1-exitPrefixSum (X w.1) q‖ ≤ J :=
      le_of_not_gt fun h => good (Or.inl ⟨q,qk,a,ab,split ▸ hj,split ▸ h⟩)
    have castb : (b:ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr bp.ne'
    have time : (mean/b)*j ∈ Icc ((q:ℝ≥0)*mean) ((q:ℝ≥0)*mean+mean) := by
      have eq : (mean/b)*(q*b : ℕ) = (q:ℝ≥0)*mean := by push_cast; field_simp
      have eq' : (mean/b)*((q+1)*b : ℕ) = (q:ℝ≥0)*mean+mean := by push_cast; field_simp
      rw [← eq',← eq]
      constructor
      · gcongr; omega
      · gcongr; rw [Nat.add_mul]; omega
    have close₂ : ‖exitPrefixSum (X w.1) q-(Real.sqrt d)⁻¹ • F w ((mean/b)*j)‖ ≤ K :=
      le_of_not_gt fun h => good (Or.inr ⟨q,qk,_,time,h⟩)
    exact far.not_ge ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add close₁ close₂))
  · have et : Real.exp (-z^2) ≤ E := by
      apply Real.exp_le_exp.mpr
      nlinarith only [pow_le_pow_left₀ (by linarith [Nat.cast_nonneg (α:=ℝ) d] : 0 ≤ Real.log n) lx 2,sq_nonneg (Real.log n)]
    apply (ENNReal.toReal_le_toReal (by finiteness) ENNReal.ofReal_ne_top).mp
    simp (disch := first | positivity | finiteness) only [ENNReal.toReal_add,ENNReal.toReal_ofReal]
    linarith

end Capacity.Paper62
