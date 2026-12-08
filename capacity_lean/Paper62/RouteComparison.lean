import Paper62.PropositionTwoOne
import Capacity.QuarterBallVolumeLower

/-! The physical diffusion interval and the simultaneous finite comparison
used for the two routes in §4.3. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped ENNReal NNReal Topology Classical
namespace Capacity.Paper62

theorem radius_le_quarter : ∀ᶠ d : ℕ in atTop, unitVolumeRadius d ≤ Real.sqrt d/4 := by
  filter_upwards [quarter_ball_volume_above_short_history_eventually,eventually_ge_atTop 1] with d big hd
  by_contra! h
  have small := measure_mono (μ := volume) (ball_subset_ball (x := (0 : Space d)) h.le)
  rw [volume_ball_unitVolumeRadius hd] at small
  have one : 1 ≤ shortOldHistoryVolume d := Real.one_le_exp (by positivity)
  rw [show (1/4:ℝ)*Real.sqrt d = Real.sqrt d/4 by ring] at big
  exact ((ENNReal.ofReal_le_ofReal one).trans_lt big).not_ge (by simpa using small)

/-- Convert the rms step estimate in (2.1) to the physical diffusion
interval required by the Brownian route bounds. -/
theorem route_diffusion_interval {c : ℝ} (hc : 0 < c) :
    ∀ᶠ d : ℕ in atTop, ∀ β : ℝ,
      |β-unitVolumeRadius d*Real.sqrt (Real.Gamma (1+2/(d:ℝ)))| ≤
        3*unitVolumeRadius d*Real.exp (-c*d) → β/Real.sqrt d ∈ Icc 0.1 0.4 := by
  have arg : Tendsto (fun d : ℕ => 1+2/(d:ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add (tendsto_const_div_atTop_nhds_zero_nat (2:ℝ))
  have gamma : ContinuousAt Real.Gamma 1 := (Real.differentiableAt_Gamma (fun n => by linarith [Nat.cast_nonneg (α := ℝ) n])).continuousAt
  have lim : Tendsto (fun d : ℕ => Real.sqrt (Real.Gamma (1+2/(d:ℝ)))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp (gamma.tendsto.comp arg)
  have vanish : Tendsto (fun d : ℕ => Real.exp (-c*d)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_nhds (x := -c)).neg_mul_atTop (neg_lt_zero.mpr hc) tendsto_natCast_atTop_atTop)
  filter_upwards [radius_le_quarter,eventually_ge_atTop 1,lim.eventually (lt_mem_nhds (by norm_num : (3/4:ℝ)<1)),
    lim.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<5/4)),vanish.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/12))] with d upper hd lo hi err
  intro β hβ
  obtain ⟨below,above⟩ := abs_le.mp hβ
  have ha := unitVolumeRadius_pos d
  have lower := unitVolumeRadius_ge_sqrt_div_five hd
  have root : 0 < Real.sqrt (d:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  exact ⟨(le_div_iff₀ root).mpr (by nlinarith [mul_lt_mul_of_pos_left lo ha,mul_lt_mul_of_pos_left err ha]),
    (div_le_iff₀ root).mpr (by nlinarith [mul_lt_mul_of_pos_left hi ha,mul_lt_mul_of_pos_left err ha])⟩

private theorem route_comparison_scale {h : ℝ} (hh : 0 < h) :
    ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, Real.exp (h*d) ≤ n →
      3000000000000*unitVolumeRadius d*(n:ℝ)^(1/3:ℝ)*Real.log (2*n)^6 ≤ (n:ℝ)^(2/5:ℝ) := by
  let C := 3000000000000*64/h
  have cp : 0 < C := by dsimp [C]; positivity
  have grow := (isLittleO_log_rpow_rpow_atTop 7 (by norm_num : (0:ℝ)<1/15)).bound (inv_pos.mpr cp)
  obtain ⟨X,hX⟩ := eventually_atTop.mp grow
  have reach := (Real.tendsto_exp_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hh)).eventually_ge_atTop (max 2 X)
  filter_upwards [reach,radius_le_quarter,eventually_ge_atTop 1] with d large ha hd
  intro n hn
  change max 2 X ≤ Real.exp (h*d) at large
  have nx := large.trans hn
  have n₂ : (2:ℝ) ≤ n := (le_max_left ..).trans nx
  have np : (0:ℝ) < n := by linarith
  have lp := Real.log_nonneg (show (1:ℝ) ≤ n by linarith)
  have dlog := (Real.le_log_iff_exp_le np).mpr hn
  have da : unitVolumeRadius d ≤ d := by
    have ds : (1:ℝ) ≤ d := by exact_mod_cast hd
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg d),Real.sqrt_nonneg (d:ℝ),sq_nonneg (Real.sqrt d-1)]
  have coeff : 3000000000000*unitVolumeRadius d ≤ (3000000000000/h)*Real.log n := by
    have H := mul_le_mul_of_nonneg_left da hh.le
    have h' : unitVolumeRadius d ≤ Real.log n/h := (le_div_iff₀ hh).mpr (by linarith)
    calc
      _ ≤ 3000000000000*(Real.log n/h) := by gcongr
      _ = _ := by ring
  have l₂ : Real.log (2*n) ≤ 2*Real.log n := by
    rw [Real.log_mul (by norm_num) np.ne']
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) n₂]
  have logbound := hX (n:ℝ) ((le_max_right ..).trans nx)
  change ‖Real.log (n:ℝ)^(7:ℝ)‖ ≤ C⁻¹*‖(n:ℝ)^(1/15:ℝ)‖ at logbound
  rw [show (7:ℝ)=(7:ℕ) by norm_num,Real.rpow_natCast,Real.norm_of_nonneg (pow_nonneg lp _),
    Real.norm_of_nonneg (Real.rpow_nonneg np.le _)] at logbound
  have lng : C*(Real.log n)^7 ≤ (n:ℝ)^(1/15:ℝ) := by
    simpa only [← mul_assoc,mul_inv_cancel₀ cp.ne',one_mul] using mul_le_mul_of_nonneg_left logbound cp.le
  have growth : 3000000000000*unitVolumeRadius d*Real.log (2*n)^6 ≤ (n:ℝ)^(1/15:ℝ) := by
    apply le_trans _ lng
    calc
      _ ≤ (3000000000000/h*Real.log n)*(2*Real.log n)^6 := by
        apply mul_le_mul coeff (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) l₂ _) (by positivity) (by positivity)
      _ = _ := by dsimp [C]; ring
  calc
    _ = (3000000000000*unitVolumeRadius d*Real.log (2*n)^6)*(n:ℝ)^(1/3:ℝ) := by ring
    _ ≤ (n:ℝ)^(1/15:ℝ)*(n:ℝ)^(1/3:ℝ) := mul_le_mul_of_nonneg_right growth (by positivity)
    _ = _ := by rw [← Real.rpow_add np]; norm_num

/-- One coupling works for every test time through the full base horizon,
including all observations before the comparison cutoff. -/
theorem route_coupling_through_base.{u} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α : ℝ, 0 < α → 20*α < h₁ → ∀ h : ℝ, 0 < h → ∀ᶠ d : ℕ in atTop,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg →
      let N := baseHorizon α d
      let W := poissonGreedyLaw μ cfg 0
      let σ := Real.sqrt ((∫ w, ‖w N‖^2 ∂W)/(N:ℝ))/Real.sqrt d
      σ ∈ Icc 0.1 0.4 ∧ ∃ M : Measure (Path d × BrownianTrajectory d),
        IsProbabilityMeasure M ∧ HasLaw Prod.fst W M ∧ StandardBrownianMotion (fun t z => z.2 t) M ∧
        ∀ t : ℕ, Real.exp (h*d) ≤ t → t ≤ N →
          M {z | ∃ j ≤ N, ((max t j : ℕ):ℝ)^(2/5:ℝ) < ‖z.1 j-σ • z.2 (j:ℕ)‖} ≤
            ENNReal.ofReal (Real.exp (-(Real.log (2*t))^2/4)) := by
  obtain ⟨c,h₀,hc,h₀pos,base⟩ := proposition_two_one.{u}
  refine ⟨h₀,h₀pos,?_⟩
  intro h₁ hpos hle α hα hsmall h hh
  let C := 6*∑' j : ℕ, ((j:ℝ)^2)⁻¹
  have inc := ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hh).eventually_ge_atTop (max 4 C)
  filter_upwards [base h₁ hpos hle α hα hsmall,route_diffusion_interval hc,route_comparison_scale hh,inc] with d H band scale big
  intro Ω _ μ cfg hp N W σ
  obtain ⟨_,_,_,coef,coupling⟩ := H hp
  let L := Nat.log 2 ⌊Real.exp (Real.exp (α*d))⌋₊+1
  have dyad : 2^L=N := rfl
  have Npos : 1 ≤ N := Nat.one_le_two_pow
  obtain ⟨M,prob,law,brownian,tail⟩ := coupling L dyad.le
  refine ⟨band _ (coef N Npos le_rfl),M,prob,law,brownian,?_⟩
  intro t ht hN
  change max 4 C ≤ h*d at big
  have tp : (0:ℝ) < t := (Real.exp_pos _).trans_le ht
  have four : 4 ≤ Real.log t := (le_max_left ..).trans (big.trans ((Real.le_log_iff_exp_le tp).mpr ht))
  have t₂ : 2 ≤ t := by
    by_contra! hbad
    have ht' : (t:ℝ) ≤ 1 := by exact_mod_cast (show t ≤ 1 by omega)
    linarith [Real.log_le_log tp ht',Real.log_one]
  let I := Finset.Icc t N
  let bad (n : ℕ) := {z : Path d × BrownianTrajectory d | ∃ j ≤ n, (n:ℝ)^(2/5:ℝ) < ‖z.1 j-σ • z.2 (j:ℕ)‖}
  have each (n) (hn : n ∈ I) : M (bad n) ≤ ENNReal.ofReal
      (6*Real.exp (-(Real.log (2*t))^2/2)*((n:ℝ)^2)⁻¹) := by
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hn
    have nr : (t:ℝ) ≤ n := by exact_mod_cast lo
    have np := tp.trans_le nr
    have err := scale n (ht.trans nr)
    have sub : bad n ⊆ {z : Path d × BrownianTrajectory d | ∃ j ≤ n,
        3000000000000*unitVolumeRadius d*(n:ℝ)^(1/3:ℝ)*Real.log (2*n)^6 < ‖z.1 j-σ • z.2 (j:ℕ)‖} := by
      rintro z ⟨j,hj,hit⟩
      exact ⟨j,hj,err.trans_lt hit⟩
    apply ((measure_mono sub).trans (tail n (t₂.trans lo) hi)).trans (ENNReal.ofReal_le_ofReal ?_)
    have loglo : Real.log (2*t) ≤ Real.log (2*n) := Real.log_le_log (by positivity) (by linarith)
    have tlog : Real.log t ≤ Real.log (2*t) := Real.log_le_log tp (by linarith)
    have nlog : Real.log n ≤ Real.log (2*n) := Real.log_le_log np (by linarith)
    have lsq := pow_le_pow_left₀ (by linarith : 0 ≤ Real.log (2*t)) loglo 2
    have mul := mul_nonneg (show 0 ≤ Real.log (2*n)-4 by linarith) (show 0 ≤ Real.log (2*n) by linarith)
    rw [mul_assoc,← Real.exp_log (show 0 < ((n:ℝ)^2)⁻¹ by positivity),← Real.exp_add,Real.log_inv,Real.log_pow]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    push_cast; nlinarith
  have sub : {z : Path d × BrownianTrajectory d | ∃ j ≤ N, ((max t j : ℕ):ℝ)^(2/5:ℝ) < ‖z.1 j-σ • z.2 (j:ℕ)‖} ⊆ ⋃ n ∈ I, bad n := by
    rintro z ⟨j,hj,hit⟩
    exact mem_iUnion₂.mpr ⟨max t j,Finset.mem_Icc.mpr ⟨le_max_left ..,max_le hN hj⟩,j,le_max_right ..,hit⟩
  apply ((measure_mono sub).trans ((measure_biUnion_finset_le I bad).trans (Finset.sum_le_sum each))).trans
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),← Finset.mul_sum]
  apply ENNReal.ofReal_le_ofReal
  have summ := (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).sum_le_tsum I (fun _ _ => by positivity)
  have tlog := Real.log_le_log tp (show (t:ℝ) ≤ 2*t by linarith)
  have absorb : C ≤ Real.exp ((Real.log (2*t))^2/4) := by
    have Clog := (le_max_right ..).trans (big.trans ((Real.le_log_iff_exp_le tp).mpr ht))
    nlinarith [Real.add_one_le_exp ((Real.log (2*t))^2/4),sq_nonneg (Real.log (2*t)-2)]
  calc
    _ ≤ 6*Real.exp (-(Real.log (2*t))^2/2)*∑' j : ℕ, ((j:ℝ)^2)⁻¹ := mul_le_mul_of_nonneg_left summ (by positivity)
    _ = Real.exp (-(Real.log (2*t))^2/2)*C := by dsimp [C]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left absorb (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Capacity.Paper62
