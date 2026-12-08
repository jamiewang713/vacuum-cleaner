import Paper62.EntranceDepthGeometry
import Paper62.EntranceDoublingTube
import Paper62.FreshSuffixTest

/-! The one-step entrance probability for a continued Poisson walk, page 22. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric
open scoped NNReal ENNReal
namespace Capacity.Paper62

/-- Positions are relative to the point of the frozen history nearest the ball centre. -/
def entranceDepthAt {d : ℕ} (e : Space d) (s K a : ℝ) (n : ℕ) : Set (Path d) :=
  {Z | (∀ j : ℕ, 0 < j → j ≤ n → dist (Z j) (s • e) < s-6) ∧
    inner ℝ e (Z n) ∈ Icc a (1.1*a) ∧ ‖Z n-inner ℝ e (Z n) • e‖ ≤ K*Real.sqrt d*a}

theorem measurableSet_entranceDepthAt {d : ℕ} (e : Space d) (s K a : ℝ) (n : ℕ) :
    MeasurableSet (entranceDepthAt e s K a n) := by
  have innerM : Measurable (fun v : Space d => inner ℝ e v) := (continuous_const.inner continuous_id).measurable
  have h := innerM.comp (measurable_pi_apply (X:=fun _ : ℕ => Space d) n)
  unfold entranceDepthAt
  simp only [ofPred_and,ofPred_forall]
  exact (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    measurableSet_lt ((measurable_pi_apply j).dist measurable_const) measurable_const).inter
      ((measurableSet_Icc.preimage h).inter (measurableSet_le
        (((measurable_pi_apply n).sub (h.smul measurable_const)).norm) measurable_const))

private def entranceTrial {d : ℕ} (e : Space d) (σ K a : ℝ) (T : ℕ) : Set (BrownianTrajectory d) :=
  {B | (∀ j : ℕ, j ≤ T → inner ℝ e (σ • B j) ∈ Icc (-0.4*a) (1.7*a) ∧
    ‖σ • B j‖ ≤ K/2*Real.sqrt d*a) ∧ inner ℝ e (σ • B T) ∈ Icc (1.04*a) (1.06*a)}

private theorem trial_measurable {d : ℕ} (e : Space d) (σ K a : ℝ) (T : ℕ) :
    MeasurableSet (entranceTrial e σ K a T) := by
  have innerM : Measurable (fun v : Space d => inner ℝ e v) := (continuous_const.inner continuous_id).measurable
  have m (j : ℕ) := (measurable_trajectory_eval (d:=d) j).const_smul σ
  unfold entranceTrial
  simp only [ofPred_and,ofPred_forall]
  exact (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    (measurableSet_Icc.preimage (innerM.comp (m j))).inter (measurableSet_le (m j).norm measurable_const)).inter
    (measurableSet_Icc.preimage (innerM.comp (m T)))

/-- Bounds on the actual comparison error enter additively. The depth probability is taken
under the original Poisson proposal law on both sides of the inequality. -/
theorem entrance_doubling_step.{u} :
    ∃ K₀ q : ℝ, 1 ≤ K₀ ∧ 0 < q ∧ q ≤ 1 ∧ ∀ {K : ℝ}, K₀ ≤ K →
    ∀ {d : ℕ}, 0 < d → ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {cfg : Ω → Configuration d}, Measurable cfg → ∀ e z : Space d, ‖e‖=1 →
      ∀ (a : ℕ) (s : ℝ), 100 ≤ a → 100*(K*Real.sqrt d)^2*(a:ℝ) ≤ s →
      let n := 1+a^2
      let T := 3*a^2
      let P := Measure.infinitePi (fun _ : ℕ => μ)
      let Z := fun w j => z+intervalEndpoint cfg 0 j w
      ∀ {M : Measure ((ℕ → Ω) × BrownianTrajectory d)} [IsProbabilityMeasure M] {σ : ℝ}, σ ∈ Icc 0.1 0.4 →
        HasLaw Prod.fst P M → StandardBrownianMotion (fun t w => w.2 t) M →
        IndepFun (fun w => fun j : Fin n => w.1 j.val) Prod.snd M → ∀ err : ℝ,
        M.real {w | ∃ j ≤ T, (a:ℝ)/100 < dist (Z w.1 (n+j)-Z w.1 n) (σ • w.2 (j:ℕ))} ≤ err →
        q*P.real (Z ⁻¹' entranceDepthAt e s K a n)-err ≤ P.real (Z ⁻¹' entranceDepthAt e s K (2*a) (n+T)) := by
  obtain ⟨K₀,q,hK,hq,q1,tube⟩ := entrance_doubling_tube.{u}
  refine ⟨K₀,q,hK,hq,q1,?_⟩
  intro K larger d hd Ω _ μ _ cfg hc e z unit a s large room n T P Z M _ σ band stream br ind err tail
  have ar : (100:ℝ) ≤ a := by exact_mod_cast large
  have ap : 0 < (a:ℝ) := by linarith only [ar]
  have scale : 1 ≤ K*Real.sqrt d := one_le_mul_of_one_le_of_one_le (hK.trans larger)
    (Real.one_le_sqrt.mpr (by exact_mod_cast hd))
  have time : ((T:ℝ≥0):ℝ)=3*(a:ℝ)^2 := by dsimp only [T]; push_cast; ring
  let D := entranceDepthAt e s K a n
  let D' := entranceDepthAt e s K (2*a) (n+T)
  have mZ : Measurable Z := measurable_pi_lambda _ fun j =>
    measurable_const.add ((measurable_pi_apply j).comp (measurable_intervalPath hc 0))
  let pre := fun w : (ℕ → Ω) × BrownianTrajectory d => fun j : Fin n => w.1 j.val
  let default := Classical.choice (nonempty_of_isProbabilityMeasure μ)
  let fill (p : Fin n → Ω) (i : ℕ) := if h : i<n then p ⟨i,h⟩ else default
  have mf : Measurable fill := by
    apply measurable_pi_lambda; intro i
    by_cases hi : i<n
    · simpa only [fill,dif_pos hi] using (measurable_pi_apply (X:=fun _ : Fin n => Ω) ⟨i,hi⟩)
    · simpa only [fill,dif_neg hi] using (measurable_const : Measurable fun _ : Fin n → Ω => default)
  let A := (Z ∘ fill) ⁻¹' D
  let F := entranceTrial e σ K₀ a T
  have mA := (measurableSet_entranceDepthAt e s K a n).preimage (mZ.comp mf)
  have mF := trial_measurable e σ K₀ a T
  have prev : pre ⁻¹' A = Prod.fst ⁻¹' (Z ⁻¹' D) := by
    ext w
    have eq (j : ℕ) (hj : j ≤ n) : Z (fill (pre w)) j = Z w.1 j := by
      apply congrArg (z+·)
      apply intervalEndpoint_congr
      intro k hk
      simp only [zero_add,fill,dif_pos (hk.trans_le hj),pre]
    change (Z (fill (pre w)) ∈ entranceDepthAt e s K a n) ↔ Z w.1 ∈ entranceDepthAt e s K a n
    simp only [entranceDepthAt,mem_ofPred_eq,eq n le_rfl]
    apply and_congr_left; intro _
    apply forall_congr'; intro j; apply forall_congr'; intro _; apply forall_congr'; intro hj
    rw [eq j hj]
  have qF : q ≤ M.real (Prod.snd ⁻¹' F) := by
    apply (tube hd br (fun w => w.2.continuous) band e unit ap (T:ℝ≥0) (show _ ∈ Icc _ _ by rw [time]; exact ⟨by nlinarith only [sq_nonneg (a:ℝ)],le_rfl⟩)).trans
    apply measureReal_mono _ (measure_ne_top M _)
    rintro w ⟨all,finish⟩
    exact ⟨fun j hj => all j (Nat.cast_le.mpr hj),finish⟩
  have before : M.real (pre ⁻¹' A) = P.real (Z ⁻¹' D) := by
    rw [prev]
    exact congrArg ENNReal.toReal (stream.measure_eq ((measurableSet_entranceDepthAt e s K a n).preimage mZ))
  have joint : M.real ((pre ⁻¹' A) ∩ (Prod.snd ⁻¹' F)) = M.real (pre ⁻¹' A)*M.real (Prod.snd ⁻¹' F) := by
    exact (congrArg ENNReal.toReal (ind.measure_inter_preimage_eq_mul A F mA mF)).trans ENNReal.toReal_mul
  let bad := {w : (ℕ → Ω) × BrownianTrajectory d | ∃ j ≤ T, (a:ℝ)/100 < dist (Z w.1 (n+j)-Z w.1 n) (σ • w.2 (j:ℕ))}
  have incl : (pre ⁻¹' A) ∩ (Prod.snd ⁻¹' F) ⊆ (Prod.fst ⁻¹' (Z ⁻¹' D')) ∪ bad := by
    rintro w ⟨hprev,trial⟩
    by_cases failed : w ∈ bad
    · exact Or.inr failed
    apply Or.inl
    rw [prev] at hprev
    change Z w.1 ∈ entranceDepthAt e s K a n at hprev
    have land (j : ℕ) (hj : j ≤ T) := entrance_doubling_landing unit ap scale room hprev.2.1 hprev.2.2
      (b:=σ • w.2 j) (v:=Z w.1 (n+j)-Z w.1 n)
      (show _ ∈ Icc (0.6*(a:ℝ)) (2.8*a) by
        obtain ⟨lo,hi⟩ := (trial.1 j hj).1
        constructor <;> linarith only [lo,hi,hprev.2.1.1,hprev.2.1.2])
      ((trial.1 j hj).2.trans (by gcongr)) (le_of_not_gt fun far => failed ⟨j,hj,far⟩)
    have endpoint := (land T le_rfl).2 (by
      obtain ⟨lo,hi⟩ := trial.2
      constructor <;> linarith only [lo,hi,hprev.2.1.1,hprev.2.1.2])
    simp only [add_sub_cancel] at endpoint
    refine ⟨?_,endpoint⟩
    intro k hk kn
    by_cases early : k ≤ n
    · exact hprev.1 k hk early
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge early)
    have clear := (land j (by omega)).1
    simp only [add_sub_cancel] at clear
    linarith only [clear,ar]
  have after : M.real (Prod.fst ⁻¹' (Z ⁻¹' D')) = P.real (Z ⁻¹' D') := by
    exact congrArg ENNReal.toReal (stream.measure_eq ((measurableSet_entranceDepthAt e s K (2*a) (n+T)).preimage mZ))
  have price := (measureReal_mono (μ:=M) incl (measure_ne_top M _)).trans (measureReal_union_le _ _)
  rw [joint,before,after] at price
  linarith only [price,tail,mul_le_mul_of_nonneg_left qF (measureReal_nonneg (μ:=P) (s:=Z ⁻¹' D))]

end Capacity.Paper62

