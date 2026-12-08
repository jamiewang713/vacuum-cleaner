import Capacity.BrownianEuclideanMaximal
import Capacity.BrownianMotionData

/-! The Brownian exit clock in Section 2.3. In standard Brownian coordinates
the sphere for normalized radius r has squared radius d r². -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace Capacity.Paper62

variable {d : ℕ} {Ω : Type*}

/-- First exit for Brownian motion normalized to covariance t I / d.
The argument B is in standard Brownian coordinates. -/
def brownianBallExit (B : ℝ≥0 → Ω → Space d) (r : ℝ) : Ω → ℝ≥0∞ :=
  hittingAfter (fun t w => ‖B t w‖^2) (Ici (d*r^2)) 0

private def cappedBallExit (B : ℝ≥0 → Ω → Space d) (r : ℝ) (T : ℝ≥0) : Ω → ℝ≥0 :=
  hittingBtwn (fun t w => ‖B t w‖^2) (Ici (d*r^2)) 0 T

private theorem cap_eq_min_exit (B : ℝ≥0 → Ω → Space d) (r : ℝ) (T : ℝ≥0) (w : Ω) :
    (cappedBallExit B r T w : ℝ≥0∞) = min (brownianBallExit B r w) T := by
  apply eq_of_forall_gt_iff
  intro z
  induction z using ENNReal.recTopCoe with
  | top => exact iff_of_true ENNReal.coe_lt_top ((min_le_right _ _).trans_lt ENNReal.coe_lt_top)
  | coe z =>
    by_cases hz : z ≤ T
    · simp only [min_lt_iff,ENNReal.coe_lt_coe,not_lt.mpr hz,or_false]
      exact (hittingBtwn_lt_iff z hz).trans hittingAfter_lt_iff.symm
    · have hT := lt_of_not_ge hz
      exact iff_of_true (WithTop.coe_lt_coe.mpr ((hittingBtwn_le w).trans_lt hT))
        ((min_le_right _ _).trans_lt (WithTop.coe_lt_coe.mpr hT))

private theorem capped_as_interval (B : ℝ≥0 → Ω → Space d) (r : ℝ) (T : ℝ≥0) (w : Ω) :
    cappedBallExit B r T w = brownianIntervalExit (fun t w => ‖B t w‖^2) (d*r^2) (2*(d*r^2)) T w := by
  let b : ℝ := d*r^2
  have he (t : ℝ≥0) : (b+‖B t w‖^2 ∉ Ioo 0 (2*b)) ↔ b ≤ ‖B t w‖^2 := by
    have hb : 0 ≤ b := by dsimp [b]; positivity
    have hsq := sq_nonneg ‖B t w‖
    change (¬(0 < b+‖B t w‖^2 ∧ b+‖B t w‖^2 < 2*b)) ↔ _
    constructor
    · intro h
      by_contra! hlt
      exact h ⟨by linarith,by linarith⟩
    · intro h hh
      linarith [hh.2]
  change hittingBtwn (fun t w => ‖B t w‖^2) (Ici b) 0 T w =
    brownianIntervalExit (fun t w => ‖B t w‖^2) b (2*b) T w
  have he' : (∃ j ∈ Icc 0 T, b+‖B j w‖^2 ∈ (Ioo 0 (2*b))ᶜ) ↔
      (∃ j ∈ Icc 0 T, ‖B j w‖^2 ∈ Ici b) := exists_congr fun j => and_congr_right fun _ => he j
  classical
  by_cases hex : ∃ j ∈ Icc 0 T, ‖B j w‖^2 ∈ Ici b
  · simp only [brownianIntervalExit,hittingBtwn,mem_Ici,mem_compl_iff,he]
  · simp only [brownianIntervalExit,hittingBtwn,if_neg hex,if_neg (fun H => hex (he'.mp H))]

variable [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → Space d}

private theorem capped_measurable (hm : ∀ t, Measurable (B t))
    (hc : ∀ w, Continuous (fun t => B t w)) (r : ℝ) (T : ℝ≥0) :
    Measurable (cappedBallExit B r T) := by
  have he := funext (capped_as_interval B r T)
  rw [he]
  exact brownianIntervalExit_measurable (fun t => (hm t).norm.pow_const 2)
    (fun w => (hc w).norm.pow 2) _ _ _

omit [MeasurableSpace Ω] in
private theorem exit_eq_sup_capped (B : ℝ≥0 → Ω → Space d) (r : ℝ) (w : Ω) :
    brownianBallExit B r w = ⨆ n : ℕ, (cappedBallExit B r n w : ℝ≥0∞) := by
  simp_rw [cap_eq_min_exit]
  simp only [ENNReal.coe_natCast]
  rw [← inf_iSup_eq,ENNReal.iSup_natCast,inf_top_eq]

/-- Measurability of the actual hitting time on a continuous version. -/
theorem brownianBallExit_measurable (hm : ∀ t, Measurable (B t))
    (hc : ∀ w, Continuous (fun t => B t w)) (r : ℝ) : Measurable (brownianBallExit B r) := by
  simp_rw [funext (exit_eq_sup_capped B r)]
  exact Measurable.iSup (fun n : ℕ => ENNReal.continuous_coe.measurable.comp (capped_measurable hm hc r n))

omit [MeasurableSpace Ω] in
private theorem capped_ball_exit_stopping (hc : ∀ w, Continuous (fun t => B t w))
    (r : ℝ) (T t : ℝ≥0) :
    MeasurableSet[brownianFamilyPast (fun i s w => B s w i) t] {w | cappedBallExit B r T w ≤ t} := by
  let S (s : ℝ≥0) (w : Ω) := ‖B s w‖^2
  let V (i : Fin d) (s : ℝ≥0) (w : Ω) := B s w i
  have hpast : brownianPast S t ≤ brownianFamilyPast V t := by
    let : MeasurableSpace Ω := brownianFamilyPast V t
    have hm : Measurable (fun w (s : Iic t) => S s w) := by
      apply measurable_pi_lambda
      intro s
      simp only [S,EuclideanSpace.real_norm_sq_eq]
      exact Finset.measurable_sum _ (fun i _ => (brownianFamilyPast_eval (B := V) s.2 i).pow_const 2)
    exact hm.comap_le
  have hSc (w : Ω) : Continuous (fun s => S s w) := (hc w).norm.pow 2
  simpa only [capped_as_interval] using hpast _
    (brownianIntervalExit_stopping hSc (d*r^2) (2*(d*r^2)) T t)

omit [MeasurableSpace Ω] in
/-- At each time the natural vector past decides whether the first exit has
occurred. This also covers continuous paths that never exit. -/
theorem brownianBallExit_stopping (hc : ∀ w, Continuous (fun t => B t w)) (r : ℝ) (t : ℝ≥0) :
    MeasurableSet[brownianFamilyPast (fun i s w => B s w i) t] {w | brownianBallExit B r w ≤ t} := by
  have he (w : Ω) : cappedBallExit B r (t+1) w ≤ t ↔ brownianBallExit B r w ≤ t := by
    rw [← ENNReal.coe_le_coe,cap_eq_min_exit,min_le_iff,ENNReal.coe_le_coe,
      or_iff_left (by simp : ¬t+1 ≤ t)]
  simpa only [he] using capped_ball_exit_stopping hc r (t+1) t

private theorem capped_ball_moments (hB : StandardBrownianMotion B P)
    (hc : ∀ w, Continuous (fun t => B t w)) {r : ℝ} (hpos : 0 < (d : ℝ)*r^2) (T : ℝ≥0) :
    let τ := cappedBallExit B r T
    Integrable (fun w => (τ w : ℝ)) P ∧ Integrable (fun w => ‖B (τ w) w‖^2) P ∧
    (∫ w, ‖B (τ w) w‖^2 ∂P) = d*∫ w, (τ w : ℝ) ∂P ∧
    (∀ᵐ w ∂P, ‖B (τ w) w‖^2 ≤ d*r^2 ∧ (τ w < T → ‖B (τ w) w‖^2 = d*r^2)) := by
  let : IsProbabilityMeasure P := hB.gaussian.isProbabilityMeasure
  let b : ℝ := d*r^2
  let τ := cappedBallExit B r T
  let S (t : ℝ≥0) (w : Ω) := ‖B t w‖^2
  let V (i : Fin d) (t : ℝ≥0) (w : Ω) := B t w i
  have hV : IsBrownianFamily V P := brownian_family_of_euclidean hB.gaussian hB.mean hB.covariance hB.continuous_paths
  have hVm (i : Fin d) (t : ℝ≥0) : Measurable (V i t) := (EuclideanSpace.proj i).continuous.measurable.comp (hB.measurable t)
  have hSc (w : Ω) : Continuous (fun t => S t w) := (hc w).norm.pow 2
  have ht : IsStoppingTime (brownianFamilyFiltration hVm) (fun w => (τ w : WithTop ℝ≥0)) := by
    intro t
    change MeasurableSet[brownianFamilyPast V t] {w | (τ w : WithTop ℝ≥0) ≤ t}
    simpa only [WithTop.coe_le_coe] using capped_ball_exit_stopping hc r T t
  have hτm := capped_measurable hB.measurable hc r T
  have hi : Integrable (fun w => (τ w : ℝ)) P := Integrable.of_bound
    (NNReal.continuous_coe.measurable.comp hτm).aestronglyMeasurable (T : ℝ) (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (τ w).coe_nonneg]
      exact_mod_cast (hittingBtwn_le w : τ w ≤ T))
  have hsq : Martingale (fun t w => S t w-d*(t : ℝ)) (brownianFamilyFiltration hVm) P := by
    simpa only [S,EuclideanSpace.real_norm_sq_eq,Fintype.card_fin] using brownian_family_square_norm_martingale hV hVm
  obtain ⟨hMi,hmean⟩ := continuous_martingale_bounded_optional hsq
    (ae_of_all _ fun w => (hSc w).sub (continuous_const.mul NNReal.continuous_coe)) τ ht ⌈T⌉₊
    (fun w => (hittingBtwn_le w : τ w ≤ T).trans (Nat.le_ceil T))
  have hSi : Integrable (fun w => S (τ w) w) P := by
    have H := hMi.add (hi.const_mul d)
    change Integrable (fun w => (S (τ w) w-d*(τ w : ℝ))+d*(τ w : ℝ)) P at H
    simpa only [sub_add_cancel] using H
  have hz : ∀ᵐ w ∂P, S 0 w = 0 := by
    have Hz : ∀ᵐ w ∂P, ∀ i, V i 0 w = 0 := ae_all_iff.mpr (fun i => (hV.coordinate i).toIsPreBrownianReal.eval_zero_ae_eq_zero)
    filter_upwards [Hz] with w hw
    change ‖B 0 w‖^2 = 0
    simp only [EuclideanSpace.real_norm_sq_eq,← show ∀ i, V i 0 w = B 0 w i from fun _ => rfl,hw,zero_pow (by decide : 2≠0),Finset.sum_const_zero]
  have he₀ : (∫ w, S 0 w-d*((0 : ℝ≥0) : ℝ) ∂P) = 0 := integral_eq_zero_of_ae
    (hz.mono fun w hw => by simp [hw])
  change (∫ w, S (τ w) w-d*(τ w : ℝ) ∂P) = _ at hmean
  rw [he₀,integral_sub hSi (hi.const_mul d),integral_const_mul] at hmean
  refine ⟨hi,hSi,sub_eq_zero.mp hmean,?_⟩
  filter_upwards [hz] with w hw
  have hstart : b+S 0 w ∈ Ioo 0 (2*b) := by rw [hw,add_zero]; exact ⟨hpos,by linarith only [hpos]⟩
  have hτ : τ w = brownianIntervalExit S b (2*b) T w := capped_as_interval _ _ _ _
  have hle := (brownianIntervalExit_terminal_mem_Icc hSc b (2*b) T w hstart).2
  rw [← hτ] at hle
  change S (τ w) w ≤ b ∧ (τ w < T → S (τ w) w = b)
  constructor
  · linarith only [hle]
  · intro hlt
    have H := brownianIntervalExit_terminal_boundary hSc b (2*b) T w hstart (hτ ▸ hlt)
    rw [← hτ] at H
    rcases H with H | H
    · have hn : 0 ≤ S (τ w) w := sq_nonneg _
      linarith only [H,hn,show 0<b from hpos]
    · linarith only [H]

private theorem clock_of_continuous (hB : StandardBrownianMotion B P) (hd : 0 < d)
    (hc : ∀ w, Continuous (fun t => B t w)) {r : ℝ} (hr : 0 < r) :
    let σ := brownianBallExit B r
    Integrable (fun w => (σ w).toReal) P ∧ (∫ w, (σ w).toReal ∂P) = r^2 ∧
      ∀ᵐ w ∂P, σ w < ∞ ∧ ‖B (σ w).toNNReal w‖^2 = d*r^2 := by
  let : IsProbabilityMeasure P := hB.gaussian.isProbabilityMeasure
  let σ := brownianBallExit B r
  let τ (n : ℕ) := cappedBallExit B r n
  let S (n : ℕ) (w : Ω) := ‖B (τ n w) w‖^2
  have hd₀ : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hpos : 0 < (d : ℝ)*r^2 := by positivity
  have H (n : ℕ) := capped_ball_moments hB hc hpos (n : ℝ≥0)
  have hσ : Measurable σ := brownianBallExit_measurable hB.measurable hc r
  have hτ (n : ℕ) : Measurable (fun w => (τ n w : ℝ≥0∞)) :=
    ENNReal.continuous_coe.measurable.comp (capped_measurable hB.measurable hc r n)
  have hmono : Monotone (fun n w => (τ n w : ℝ≥0∞)) := by
    intro n m hnm w
    dsimp only [τ]
    rw [cap_eq_min_exit,cap_eq_min_exit]
    exact min_le_min_left _ (by exact_mod_cast hnm)
  have hbounded : (∫⁻ w, σ w ∂P) ≤ .ofReal (r^2) := by
    change (∫⁻ w, brownianBallExit B r w ∂P) ≤ _
    simp_rw [exit_eq_sup_capped B r]
    rw [lintegral_iSup hτ hmono]
    apply iSup_le
    intro n
    rw [lintegral_coe_eq_integral (τ n) (H n).1]
    apply ENNReal.ofReal_le_ofReal
    apply le_of_mul_le_mul_left _ hd₀
    rw [← (H n).2.2.1]
    have h := integral_mono_ae (H n).2.1 (integrable_const (d*r^2 : ℝ)) ((H n).2.2.2.mono fun _ h => h.1)
    simpa using h
  have hfin := hbounded.trans_lt ENNReal.ofReal_lt_top
  have hae := ae_lt_top hσ hfin.ne
  have hInt := integrable_toReal_of_lintegral_ne_top hσ.aemeasurable hfin.ne
  have hsettle (w : Ω) (hw : σ w < ∞) :
      ∀ᶠ n : ℕ in atTop, τ n w = (σ w).toNNReal ∧ τ n w < (n : ℝ≥0) := by
    obtain ⟨n,hn⟩ := exists_nat_gt (σ w).toNNReal
    filter_upwards [eventually_ge_atTop n] with m hm
    have hlt : (σ w).toNNReal < (m : ℝ≥0) := hn.trans_le (by exact_mod_cast hm)
    have hENN := ENNReal.coe_lt_coe.mpr hlt
    rw [ENNReal.coe_toNNReal hw.ne] at hENN
    have he := cap_eq_min_exit B r (m : ℝ≥0) w
    change (τ m w : ℝ≥0∞) = min (σ w) _ at he
    rw [min_eq_left hENN.le,← ENNReal.coe_toNNReal hw.ne] at he
    exact ⟨ENNReal.coe_inj.mp he,(ENNReal.coe_inj.mp he).trans_lt hlt⟩
  have hall := ae_all_iff.mpr (fun n => (H n).2.2.2)
  have hhit : ∀ᵐ w ∂P, ‖B (σ w).toNNReal w‖^2 = d*r^2 := by
    filter_upwards [hae,hall] with w hw h
    obtain ⟨n,he,hl⟩ := (hsettle w hw).exists
    exact he ▸ (h n).2 hl
  have hst : Tendsto (fun n => ∫ w, S n w ∂P) atTop (𝓝 (d*r^2 : ℝ)) := by
    have hh := tendsto_integral_of_dominated_convergence (fun _ : Ω => (d*r^2 : ℝ))
      (fun n => (H n).2.1.aestronglyMeasurable) (integrable_const _)
      (fun n => (H n).2.2.2.mono fun w h => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact h.1)
      (f := fun _ => (d*r^2 : ℝ)) (by
        filter_upwards [hae,hhit] with w hw h
        apply tendsto_const_nhds.congr'
        filter_upwards [hsettle w hw] with n he
        change _ = ‖B (τ n w) w‖^2
        rw [he.1,h])
    simpa only [integral_const,probReal_univ,one_smul,S,τ] using hh
  have htime := tendsto_integral_of_dominated_convergence (fun w => (σ w).toReal)
    (fun n => (H n).1.aestronglyMeasurable) hInt (fun n => by
      filter_upwards [hae] with w hw
      rw [Real.norm_of_nonneg (τ n w).coe_nonneg]
      have h := ENNReal.toReal_mono hw.ne (show (τ n w : ℝ≥0∞) ≤ σ w by
        rw [show (τ n w : ℝ≥0∞) = min (σ w) (n : ℝ≥0) from cap_eq_min_exit _ _ _ _]; exact min_le_left ..)
      exact h)
    (f := fun w => (σ w).toReal) (by
      filter_upwards [hae] with w hw
      apply tendsto_const_nhds.congr'
      filter_upwards [hsettle w hw] with n he
      change _ = (τ n w : ℝ)
      rw [he.1,ENNReal.coe_toNNReal_eq_toReal])
  have he : (d : ℝ)*(∫ w, (σ w).toReal ∂P) = d*r^2 := by
    apply tendsto_nhds_unique (tendsto_const_nhds.mul htime)
    apply hst.congr'
    exact .of_forall fun n => (H n).2.2.1
  exact ⟨hInt,mul_left_cancel₀ hd₀.ne' he,hae.and hhit⟩

theorem standardBrownian_continuous_version (hB : StandardBrownianMotion B P) :
    ∃ C : ℝ≥0 → Ω → Space d, StandardBrownianMotion C P ∧ (∀ w, Continuous (fun t => C t w)) ∧
      ∀ᵐ w ∂P, ∀ t, C t w = B t w := by
  classical
  obtain ⟨N,hsub,hNm,hN⟩ := exists_measurable_superset_of_null (ae_iff.mp hB.continuous_paths)
  let C (t : ℝ≥0) (w : Ω) := if w ∈ N then (0 : Space d) else B t w
  have hm (t : ℝ≥0) : Measurable (C t) := Measurable.ite hNm measurable_const (hB.measurable t)
  have hc (w : Ω) : Continuous (fun t => C t w) := by
    by_cases hw : w ∈ N
    · simpa only [C,if_pos hw] using (continuous_const : Continuous (fun _ : ℝ≥0 => (0 : Space d)))
    · have hgood : Continuous (fun t => B t w) := by by_contra h; exact hw (hsub h)
      simpa only [C,if_neg hw] using hgood
  have he : ∀ᵐ w ∂P, ∀ t, C t w = B t w := by
    filter_upwards [compl_mem_ae_iff.mpr hN] with w hw t
    exact if_neg hw
  have heval (t : ℝ≥0) : C t =ᵐ[P] B t := he.mono fun w h => h t
  refine ⟨C,⟨hm,hB.gaussian.congr fun t => (heval t).symm,
    fun t => (integral_congr_ae (heval t)).trans (hB.mean t),?_,.of_forall hc⟩,hc,he⟩
  intro i j s t
  rw [← hB.covariance i j s t]
  have hcoord (i : Fin d) (t : ℝ≥0) : (fun w => C t w i) =ᵐ[P] (fun w => B t w i) :=
    (heval t).mono fun w h => congrArg (fun x : Space d => x i) h
  simp only [covariance,integral_congr_ae (hcoord i s),integral_congr_ae (hcoord j t)]
  apply integral_congr_ae
  filter_upwards [he] with w h using by simp only [h]

omit [MeasurableSpace Ω] in
theorem brownianBallExit_congr {B C : ℝ≥0 → Ω → Space d} (r : ℝ) (w : Ω)
    (h : ∀ t, B t w = C t w) : brownianBallExit B r w = brownianBallExit C r w := by
  let T (f : ℝ≥0 → Space d) := brownianBallExit (fun t (_ : Unit) => f t) r ()
  exact congrArg T (funext h)

/-- The first exit is almost surely finite, lands on the specified sphere,
and has mean r². This also covers zero-radius blocks. -/
theorem brownian_ball_exit_clock (hB : StandardBrownianMotion B P) (hd : 0 < d)
    {r : ℝ} (hr : 0 ≤ r) :
    let σ := brownianBallExit B r
    AEMeasurable σ P ∧ Integrable (fun w => (σ w).toReal) P ∧
      (∫ w, (σ w).toReal ∂P) = r^2 ∧
      ∀ᵐ w ∂P, σ w < ∞ ∧ ‖B (σ w).toNNReal w‖^2 = d*r^2 := by
  intro σ
  rcases hr.eq_or_lt with rfl | hpos
  · have hzero (w : Ω) : σ w = 0 := by
      apply le_antisymm _ (bot_le)
      exact hittingAfter_le_of_mem (i := (0 : ℝ≥0)) le_rfl (by simp : ‖B 0 w‖^2 ∈ Ici ((d : ℝ)*0^2))
    have hV := brownian_family_of_euclidean hB.gaussian hB.mean hB.covariance hB.continuous_paths
    have hz := ae_all_iff.mpr fun i => (hV.coordinate i).toIsPreBrownianReal.eval_zero_ae_eq_zero
    rw [show σ = fun _ => 0 from funext hzero]
    refine ⟨aemeasurable_const,by simp,by simp,?_⟩
    filter_upwards [hz] with w hw
    simp [EuclideanSpace.real_norm_sq_eq,hw]
  obtain ⟨C,hC,hc,he⟩ := standardBrownian_continuous_version hB
  let τ := brownianBallExit C r
  have hτ : τ =ᵐ[P] σ := he.mono fun w h => brownianBallExit_congr r w h
  obtain ⟨hInt,hmean,hhit⟩ := clock_of_continuous hC hd hc hpos
  have hreal : (fun w => (τ w).toReal) =ᵐ[P] fun w => (σ w).toReal :=
    hτ.mono fun _ h => congrArg ENNReal.toReal h
  refine ⟨(brownianBallExit_measurable hC.measurable hc r).aemeasurable.congr hτ,hInt.congr hreal,
    (integral_congr_ae hreal.symm).trans hmean,?_⟩
  filter_upwards [hhit,hτ,he] with w hw ht he
  change τ w < ∞ ∧ ‖C (τ w).toNNReal w‖^2 = _ at hw
  simpa only [ht,he] using hw

end Capacity.Paper62
