import Paper62.LargeRouteEntrance
import Paper62.LargeRouteTerminal

/-! The small s/R case of the large-monitor Brownian test on page 15.
The late return errors are paid conditionally at the remote endpoint. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped Classical NNReal ENNReal
namespace Capacity.Paper62
variable {d : ℕ}

def largeMonitorRoute (v x o : Space d) (σ R s : ℝ) (T m H : ℕ) : Set (BrownianTrajectory d) :=
  {f | (∀ j ≤ T, dist (v+σ • f (j:ℕ)) x ≤ 1.5*s) ∧
    (∀ j ≤ T+H, dist (v+σ • f (j:ℕ)) o ≤ 3*R) ∧
    (∀ j ∈ Ioc T (T+H), dist (v+σ • f (j:ℕ)) o ≤ 2.7003*R) ∧
    (∀ j ∈ Icc (H/2) (T+H), dist (v+σ • f (j:ℕ)) o ≤ 0.9*R) ∧
    ∀ j ∈ Icc m (T+H), 2*s+(j:ℝ)^(2/5:ℝ) < dist (v+σ • f (j:ℕ)) x}

theorem measurableSet_largeMonitorRoute (v x o : Space d) (σ R s : ℝ) (T m H : ℕ) :
    MeasurableSet (largeMonitorRoute v x o σ R s T m H) := by
  simp only [largeMonitorRoute,ofPred_and,ofPred_forall]
  have ev (j : ℕ) : Measurable (fun f : BrownianTrajectory d => v+σ • f (j:ℕ)) :=
    measurable_const.add ((measurable_trajectory_eval j).const_smul σ)
  repeat' apply MeasurableSet.inter
  all_goals apply MeasurableSet.iInter; intro j; apply MeasurableSet.iInter; intro _
  all_goals first | exact measurableSet_le ((ev j).dist measurable_const) measurable_const
                  | exact measurableSet_lt measurable_const ((ev j).dist measurable_const)

theorem large_route_separated_case :
    ∃ B M : ℝ, 0 < B ∧ 8 ≤ M ∧ ∀ h : ℝ, 0 < h → ∀ᶠ d : ℕ in atTop,
      ∀ {N T m H : ℕ} {R s : ℝ}, LargeRouteScales d N R s h T m H →
      ∀ {Q : Measure (BrownianTrajectory d)}, StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q →
      ∀ (v x o : Space d) {σ : ℝ}, σ ∈ Icc 0.1 0.4 → dist x o ≤ 2.7*R →
      dist v x ≤ s+3*unitVolumeRadius d+3 → Real.exp (h*d) ≤ s → (M+4)*s ≤ R/10000 →
      ENNReal.ofReal (Real.exp (-B*d)) ≤ Q (largeMonitorRoute v x o σ R s T m H) := by
  obtain ⟨L,M,Lp,hM,terminal⟩ := large_route_remote_continuation
  obtain ⟨K,Kp,entrance⟩ := large_route_remote_entrance hM
  refine ⟨L+K+1,M,by positivity,hM,?_⟩
  intro h hh
  filter_upwards [terminal h hh,eventually_ge_atTop 4] with d term hd
  intro N T m H R s sc Q hQ v x o σ band center near hlo small
  let := hQ.gaussian.isProbabilityMeasure
  let q := m/2
  let k := H/2-q
  let l := T+H-H/2
  let J := T+H-q
  have qm : q ≤ m := Nat.div_le_self .. 
  have mk := sc.avoid_lt_half
  have kS := sc.half_lt_end
  have kp : 0 < k := Nat.sub_pos_of_lt (qm.trans_lt mk)
  have lp : 0 < l := Nat.sub_pos_of_lt kS
  have sum : k+l = J := by dsimp [k,l,J]; omega
  let U (f : BrownianTrajectory d) := v+σ • f (q:ℕ)
  let E := remoteEntrance v x o σ R s M T q
  let A : Set (Space d × BrownianTrajectory d) := {p |
    (∀ j ≤ J, dist (p.1+σ • p.2 (j:ℕ)) o ≤ 2.7003*R) ∧
    (∀ j ∈ Icc k J, dist (p.1+σ • p.2 (j:ℕ)) o ≤ 0.9*R) ∧
    ∀ j ≤ J, 2*s+((q+j:ℕ):ℝ)^(2/5:ℝ) < dist (p.1+σ • p.2 (j:ℕ)) x}
  have mA : MeasurableSet A := by
    simp only [A,ofPred_and,ofPred_forall]
    have ev (j : ℕ) : Measurable (fun p : Space d × BrownianTrajectory d => p.1+σ • p.2 j) :=
      measurable_fst.add (((measurable_trajectory_eval j).comp measurable_snd).const_smul σ)
    repeat' apply MeasurableSet.inter
    all_goals apply MeasurableSet.iInter; intro j; apply MeasurableSet.iInter; intro _
    all_goals first | exact measurableSet_le ((ev j).dist measurable_const) measurable_const
                    | exact measurableSet_lt measurable_const ((ev j).dist measurable_const)
  have future (f : BrownianTrajectory d) (hf : f ∈ E) :
      ENNReal.ofReal (Real.exp (-L*d)/2) ≤ Q {g | (U f,g) ∈ A} := by
    have p := term hQ (U f) x o sc.radius band (hf.2.1 q le_rfl) hlo hf.2.2 q J sc.cut_cap
      k l (Nat.cast_pos.mpr kp) (Nat.cast_pos.mpr lp) sc.inward_lower sc.inward_upper sc.hold_upper
    apply ((ENNReal.ofReal_le_ofReal p).trans ENNReal.ofReal_toReal_le).trans (measure_mono ?_)
    intro g hg
    have castSum : (k:ℝ≥0)+(l:ℝ≥0) = J := by exact_mod_cast sum
    exact ⟨fun j hj => hg.1 j (by rw [castSum]; exact_mod_cast hj),
      fun j hj => hg.2.1 j ⟨Nat.cast_le.mpr hj.1,by rw [castSum]; exact_mod_cast hj.2⟩,hg.2.2⟩
  have mU : Measurable[euclideanBrownianPast (fun t (f : BrownianTrajectory d) => f t) q] U :=
    measurable_const.add ((euclideanBrownianPast_eval (V := fun t (f : BrownianTrajectory d) => f t) (le_refl (q:ℝ≥0))).const_smul σ)
  have both := brownian_route_restart_lower hQ q mU (remoteEntrance_past v x o σ R s M sc.cutoff_lt_cut.le) mA future
  have start := entrance sc hQ v x o band center near small
  have price : Real.exp (-(L+K+1)*d) ≤ (Real.exp (-L*d)/2)*Real.exp (-K*d) := by
    have id : (Real.exp (-L*d)/2)*Real.exp (-K*d) = Real.exp (-L*d-K*d)/2 := by
      rw [show -L*d-K*d = -L*d+ -K*d by ring,Real.exp_add]; ring
    rw [id,le_div_iff₀ (by norm_num : (0:ℝ)<2)]
    apply (mul_le_mul_of_nonneg_left (show 2 ≤ Real.exp (d:ℝ) by
      have : (4:ℝ) ≤ d := by exact_mod_cast hd
      linarith [Real.add_one_le_exp (d:ℝ)]) (Real.exp_pos _).le).trans
    rw [← Real.exp_add,Real.exp_le_exp]; linarith
  apply ((ENNReal.ofReal_le_ofReal price).trans_eq (ENNReal.ofReal_mul (by positivity))).trans
  apply ((mul_le_mul_right start _).trans both).trans (measure_mono ?_)
  rintro f ⟨pref,post⟩
  have shift (j : ℕ) (lo : q ≤ j) : v+σ • f (j:ℕ) = U f+σ • trajectoryAfter q f (j-q:ℕ) := by
    change _ = v+σ • f q+σ • (f ((q:ℝ≥0)+((j-q:ℕ):ℝ≥0))-f q)
    rw [show (q:ℝ≥0)+((j-q:ℕ):ℝ≥0) = j by exact_mod_cast Nat.add_sub_of_le lo,smul_sub]; abel
  have collar (j : ℕ) (hj : j ≤ T+H) : dist (v+σ • f (j:ℕ)) o ≤ 2.7003*R := by
    by_cases e : j ≤ q
    · linarith [pref.2.1 j e,sc.radius]
    · rw [shift j (le_of_not_ge e)]
      exact post.1 (j-q) (Nat.sub_le_sub_right hj q)
  refine ⟨pref.1,fun j hj => (collar j hj).trans (by linarith [sc.radius]),fun j hj => collar j hj.2,?_,?_⟩
  · intro j hj
    rw [shift j (qm.trans (mk.le.trans hj.1))]
    exact post.2.1 _ ⟨Nat.sub_le_sub_right hj.1 q,Nat.sub_le_sub_right hj.2 q⟩
  · intro j hj
    rw [shift j (qm.trans hj.1)]
    simpa only [Nat.add_sub_of_le (qm.trans hj.1)] using post.2.2 (j-q) (Nat.sub_le_sub_right hj.2 q)

end Capacity.Paper62
