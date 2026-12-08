import Paper62.BrownianBallHitting
import Paper62.DyadicPathExtension
import Paper62.BrownianBallClock

/-! Passing the grid estimate to continuous time and to the physical
diffusion in the remote-return test of Proposition 4.1. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped Classical NNReal ENNReal Topology
namespace Capacity.Paper62
variable {d : ℕ}

private theorem open_ball_ever_hit {Q : Measure (BrownianTrajectory d)}
    (hQ : StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q) (hd : 3 ≤ d)
    (z : Space d) (hz : 0 < ‖z‖) {r : ℝ} (hr : 0 < r) :
    Q {f | ∃ t : ℝ≥0, ‖z+f t‖ < r} ≤ ENNReal.ofReal ((r/‖z‖)^(d-2)) := by
  let E (n H : ℕ) := {f : BrownianTrajectory d | ∃ j ≤ H, ‖z+f (dyadicTime n j)‖ ≤ r}
  let A (n : ℕ) := ⋃ H : ℕ, E n H
  have mon (n) : Monotone (E n) := fun _ _ h _ ⟨j,hj,hit⟩ => ⟨j,hj.trans h,hit⟩
  have grow : Monotone A := monotone_nat_of_le_succ (fun n f hf => by
    obtain ⟨H,j,hj,hit⟩ := mem_iUnion.mp hf
    exact mem_iUnion.mpr ⟨2*H,2*j,by omega,by rwa [dyadicTime_refine]⟩)
  have all : {f : BrownianTrajectory d | ∃ t : ℝ≥0, ‖z+f t‖ < r} ⊆ ⋃ n, A n := by
    rintro f ⟨t,ht⟩
    have approx : Tendsto (fun n => dyadicTime n (dyadicIndex n t)) atTop (𝓝 t) := by
      apply NNReal.tendsto_coe.mp
      have h := (tendsto_nat_floor_mul_div_atTop t.coe_nonneg).comp
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))
      simpa [dyadicTime,dyadicIndex,inv_pow,div_eq_mul_inv,Function.comp_def] using h
    have cont : Continuous (fun u => ‖z+f u‖) := (continuous_const.add f.continuous).norm
    obtain ⟨n,near⟩ := ((cont.continuousAt.tendsto.comp approx).eventually (gt_mem_nhds ht)).exists
    exact mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨dyadicIndex n t,dyadicIndex n t,le_rfl,near.le⟩⟩
  apply (measure_mono all).trans
  rw [grow.measure_iUnion]
  apply iSup_le; intro n
  change Q (⋃ H, E n H) ≤ _
  rw [(mon n).measure_iUnion]
  exact iSup_le fun H => brownian_grid_ball_hit hQ hd z hz hr (show 0 < (1/2:ℝ≥0)^n by positivity) H

/-- Ever entering the closed physical ball has probability at most
(radius / starting distance)^(d-2). Time runs over the full half-line.
The Brownian law may have paths continuous only almost surely. -/
theorem brownian_remote_ball_hit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → Space d} (hB : StandardBrownianMotion B P) (hd : 3 ≤ d)
    (v x : Space d) (hx : 0 < dist v x) {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) :
    P {w | ∃ t : ℝ≥0, dist (v+σ • B t w) x ≤ r} ≤ ENNReal.ofReal ((r/dist v x)^(d-2)) := by
  obtain ⟨C,hC,hc,eq⟩ := standardBrownian_continuous_version hB
  let F (w : Ω) : BrownianTrajectory d := ⟨_,hc w⟩
  let Q := P.map F
  have hQ : StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q := standardBrownian_trajectory_law hC hc
  have mF : Measurable F := measurable_trajectory hC.measurable
  let z := σ⁻¹ • (v-x)
  have normz : ‖z‖ = dist v x/σ := by
    dsimp [z]; rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hσ.le),inv_mul_eq_div,dist_eq_norm]
  have zp : 0 < ‖z‖ := normz.symm ▸ div_pos hx hσ
  have scale (u : Space d) : dist (v+σ • u) x = σ*‖z+u‖ := by
    calc
      _ = ‖σ • (z+u)‖ := by
        rw [dist_eq_norm,smul_add,smul_smul,mul_inv_cancel₀ hσ.ne',one_smul]
        congr 1; abel
      _ = _ := by rw [norm_smul,Real.norm_of_nonneg hσ.le]
  have limit : Tendsto (fun a : ℝ => ENNReal.ofReal ((a/dist v x)^(d-2))) (𝓝[>] r)
      (𝓝 (ENNReal.ofReal ((r/dist v x)^(d-2)))) :=
    ((ENNReal.continuous_ofReal.comp (show Continuous (fun a : ℝ => (a/dist v x)^(d-2)) by fun_prop)).tendsto r).mono_left nhdsWithin_le_nhds
  apply le_of_tendsto_of_tendsto tendsto_const_nhds limit
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ra : r < a := ha
  let A := {f : BrownianTrajectory d | ∃ t : ℝ≥0, ‖z+f t‖ < a/σ}
  have mA : MeasurableSet A := by
    change MeasurableSet {f : BrownianTrajectory d | ∃ t : ℝ≥0, ‖z+f t‖ < a/σ}
    simp only [ofPred_exists]
    exact (isOpen_iUnion fun t => isOpen_lt (continuous_const.add (continuous_eval_const t)).norm continuous_const).measurableSet
  have sub : {w | ∃ t : ℝ≥0, dist (v+σ • B t w) x ≤ r} ≤ᵐ[P] F ⁻¹' A := by
    filter_upwards [eq] with w hw
    rintro ⟨t,hit⟩
    refine ⟨t,(lt_div_iff₀ hσ).mpr ?_⟩
    change ‖z+C t w‖*σ < a
    rw [hw t,mul_comm,← scale]; exact hit.trans_lt ra
  apply (measure_mono_ae sub).trans
  rw [← Measure.map_apply mF mA]
  apply (open_ball_ever_hit hQ hd z zp (div_pos (hr.trans ra) hσ)).trans_eq
  rw [normz]; congr 2; field_simp

/-- The separation multiplier on page 15 can be fixed after the inward
tube exponent, before the upper monitor cutoff is chosen. -/
theorem remote_return_below_tube (L : ℝ) (hL : 0 ≤ L) :
    ∃ M : ℝ, 8 ≤ M ∧ ∀ {d : ℕ}, 4 ≤ d → ∀ {Ω : Type*} [MeasurableSpace Ω]
      {P : Measure Ω} {B : ℝ≥0 → Ω → Space d}, StandardBrownianMotion B P →
      ∀ (v x : Space d) {s σ : ℝ}, 0 < s → 0 < σ → M*s ≤ dist v x →
      P {w | ∃ t : ℝ≥0, dist (v+σ • B t w) x ≤ 4*s} ≤ ENNReal.ofReal (Real.exp (-L*d)/4) := by
  let M := 4*Real.exp (2*(L+1))
  have hp : 0 < M := by dsimp [M]; positivity
  have hM : 8 ≤ M := by dsimp [M]; linarith [Real.add_one_le_exp (2*(L+1))]
  refine ⟨M,hM,?_⟩
  intro d hd Ω _ P B hB v x s σ hs hσ sep
  have dx : 0 < dist v x := (mul_pos hp hs).trans_le sep
  apply (brownian_remote_ball_hit hB (by omega) v x dx hσ (by positivity : 0 < 4*s)).trans (ENNReal.ofReal_le_ofReal ?_)
  have ratio : 4*s/dist v x ≤ Real.exp (-(2*(L+1))) := by
    rw [Real.exp_neg,← one_div,div_le_div_iff₀ dx (Real.exp_pos _)]
    change 4*Real.exp (2*(L+1))*s ≤ dist v x at sep
    linarith
  apply (pow_le_pow_left₀ (by positivity) ratio (d-2)).trans
  rw [← Real.exp_nat_mul,Nat.cast_sub (by omega : 2 ≤ d)]
  have dr : (4:ℝ) ≤ d := by exact_mod_cast hd
  have four : (4:ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp 4]
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr
  apply (mul_le_mul_of_nonneg_left four (Real.exp_pos _).le).trans
  rw [← Real.exp_add,Real.exp_le_exp]; push_cast
  nlinarith only [dr,mul_le_mul_of_nonneg_right dr hL]

end Capacity.Paper62
