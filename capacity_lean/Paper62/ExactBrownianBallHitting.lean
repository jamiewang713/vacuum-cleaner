import Paper62.BrownianBallHitLower

/-! The page 15 eventual hitting formula, for both the open and closed
positive-radius ball and for all starting points. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped NNReal ENNReal Topology
namespace Capacity.Paper62

private theorem canonical_open_ball_lower {d : ℕ} {Q : Measure (BrownianTrajectory d)}
    (br : StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q) (hd : 3≤d)
    (z : Space d) {r : ℝ} (rp : 0<r) (outside : r≤‖z‖) :
    ENNReal.ofReal ((r/‖z‖)^(d-2))≤ Q {f | ∃ t : ℝ≥0, ‖z+f t‖<r} := by
  have cont : Continuous (fun a : ℝ => ENNReal.ofReal ((a/‖z‖)^(d-2))) :=
    ENNReal.continuous_ofReal.comp (show Continuous (fun a : ℝ => (a/‖z‖)^(d-2)) by fun_prop)
  apply le_of_tendsto (cont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio r)))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds rp)] with a lt pos
  apply (canonical_closed_ball_hit_lower br hd z pos ((mem_Iio.mp lt).trans_le outside)).trans
  apply measure_mono
  rintro f ⟨t,close⟩
  exact ⟨t,close.trans_lt lt⟩

theorem brownian_ball_hitting_probability {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → Space d} (bm : StandardBrownianMotion B P) (hd : 3≤d)
    (v x : Space d) {σ r : ℝ} (sp : 0<σ) (rp : 0<r) :
    let p := if dist v x<r then 1 else ENNReal.ofReal ((r/dist v x)^(d-2))
    P {w | ∃ t : ℝ≥0, dist (v+σ • B t w) x<r}=p ∧
      P {w | ∃ t : ℝ≥0, dist (v+σ • B t w) x≤r}=p := by
  let := bm.gaussian.isProbabilityMeasure
  intro p
  let opened := {w | ∃ t : ℝ≥0, dist (v+σ • B t w) x<r}
  let closed := {w | ∃ t : ℝ≥0, dist (v+σ • B t w) x≤r}
  have sub : P opened≤P closed := measure_mono (fun w ⟨t,ht⟩ => ⟨t,ht.le⟩ : opened ⊆ closed)
  suffices lower : p≤P opened by
    have upper : P closed≤p := by
      dsimp only [p]
      split_ifs with inside
      · exact prob_le_one
      · exact brownian_remote_ball_hit bm hd v x (rp.trans_le (le_of_not_gt inside)) sp rp
    exact ⟨le_antisymm (sub.trans upper) lower,le_antisymm upper (lower.trans sub)⟩
  by_cases inside : dist v x<r
  · rw [show p=1 from if_pos inside]
    have full : opened∈ae P := bm.zero_ae.mono fun w hw => ⟨0,by simpa only [hw,smul_zero,add_zero] using inside⟩
    exact (measure_congr (ae_eq_univ.mpr (mem_ae_iff.mp full))).trans measure_univ |>.ge
  · have out := le_of_not_gt inside
    rw [show p=_ from if_neg inside]
    obtain ⟨C,hC,cont,same⟩ := standardBrownian_continuous_version bm
    let F (w : Ω) : BrownianTrajectory d := ⟨_,cont w⟩
    let Q := P.map F
    have br : StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q := standardBrownian_trajectory_law hC cont
    let z := σ⁻¹ • (v-x)
    have zn : ‖z‖=dist v x/σ := by
      dsimp only [z]; rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr sp.le),inv_mul_eq_div,dist_eq_norm]
    have test := canonical_open_ball_lower br hd z (div_pos rp sp) (by rw [zn]; exact (div_le_div_iff_of_pos_right sp).mpr out)
    let A := {f : BrownianTrajectory d | ∃ t : ℝ≥0, ‖z+f t‖<r/σ}
    have mA : MeasurableSet A := by
      dsimp only [A]; simp only [ofPred_exists]
      exact (isOpen_iUnion fun t => isOpen_lt (continuous_const.add (continuous_eval_const t)).norm continuous_const).measurableSet
    have cost : (r/σ)/‖z‖=r/dist v x := by rw [zn]; field_simp
    rw [cost] at test
    apply test.trans
    change P.map F A≤P opened
    rw [Measure.map_apply (measurable_trajectory hC.measurable) mA]
    apply measure_mono_ae
    filter_upwards [same] with w agree
    rintro ⟨t,hit⟩
    refine ⟨t,?_⟩
    have eq : dist (v+σ • B t w) x=σ*‖z+F w t‖ := by
      calc
        _ = ‖σ • (z+F w t)‖ := by
          rw [dist_eq_norm,smul_add,smul_smul,mul_inv_cancel₀ sp.ne',one_smul]
          congr 1
          change v+σ • B t w-x=v-x+σ • C t w
          rw [agree t]; abel
        _ = _ := by rw [norm_smul,Real.norm_of_nonneg sp.le]
    rw [eq,mul_comm]
    exact (lt_div_iff₀ sp).mp hit

end Capacity.Paper62
