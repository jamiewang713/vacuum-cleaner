import Paper62.BrownianBallClock
import Paper62.GeometricMoment
import Capacity.BrownianFamilyShift

/-! Dimension-independent tail and moments of the Brownian ball exit clock. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace Capacity.Paper62

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → Space d}

theorem standardBrownian_shift (hB : StandardBrownianMotion B P) (u : ℝ≥0) :
    StandardBrownianMotion (fun t w => B (u+t) w-B u w) P := by
  have hf := brownian_family_of_euclidean hB.gaussian hB.mean hB.covariance hB.continuous_paths
  refine ⟨fun t => (hB.measurable _).sub (hB.measurable _),?_,?_,(hf.shift u).covariance,?_⟩
  · apply hB.gaussian.of_isGaussianProcess
    intro t
    let I : Finset ℝ≥0 := {u+t,u}
    let L : (I → Space d) →L[ℝ] Space d :=
      { toFun z := z ⟨u+t,by simp [I]⟩ - z ⟨u,by simp [I]⟩
        map_add' x y := by simp; abel
        map_smul' c x := by simp [smul_sub] }
    exact ⟨I,L,fun _ => rfl⟩
  · intro t
    rw [integral_sub (hB.gaussian.hasGaussianLaw_eval _).integrable (hB.gaussian.hasGaussianLaw_eval _).integrable,
      hB.mean,hB.mean,sub_zero]
  · exact hB.continuous_paths.mono fun _ h => (h.comp (continuous_const.add continuous_id)).sub continuous_const

private def ballSurvival (B : ℝ≥0 → Ω → Space d) (t : ℝ≥0) (r : ℝ) : Set Ω :=
  (brownianFamilySquareMaxEvent (fun i t w => B t w i) t (d*r^2))ᶜ

omit mΩ in
private theorem mem_ballSurvival (t : ℝ≥0) (r : ℝ) (w : Ω) :
    w ∈ ballSurvival B t r ↔ ∀ s ≤ t, ‖B s w‖^2 < d*r^2 := by
  simp [ballSurvival,brownianFamilySquareMaxEvent,EuclideanSpace.real_norm_sq_eq]

private theorem survival_one (hB : StandardBrownianMotion B P) (hd : 0 < d)
    {r : ℝ} (hr : 0 < r) {T : ℝ≥0} (hT : (T : ℝ) = 2*r^2) :
    P.real (ballSurvival B T r) ≤ 1/2 := by
  let : IsProbabilityMeasure P := hB.gaussian.isProbabilityMeasure
  let σ := brownianBallExit B r
  obtain ⟨_,hi,hm,hf⟩ := brownian_ball_exit_clock hB hd hr.le
  have hsub : ballSurvival B T r ≤ᵐ[P] {w | (T : ℝ) ≤ (σ w).toReal} := by
    filter_upwards [hf] with w hw
    intro h
    apply le_of_not_gt
    intro hlt
    have htime : (σ w).toNNReal ≤ T := by exact_mod_cast hlt.le
    exact ((mem_ballSurvival _ _ _).mp h _ htime).ne hw.2
  have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun w => ENNReal.toReal_nonneg (a := σ w)) hi (T : ℝ)
  rw [hm] at hmark
  have hle : P.real (ballSurvival B T r) ≤ P.real {w | (T : ℝ) ≤ (σ w).toReal} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  have hh := mul_le_mul_of_nonneg_left hle T.coe_nonneg
  rw [hT] at hh hmark
  have H := hh.trans hmark
  apply le_of_mul_le_mul_left (a := 2*r^2) _ (by positivity)
  nlinarith only [H]

private theorem ball_tail_continuous (hB : StandardBrownianMotion B P) (hd : 0 < d)
    (hc : ∀ w, Continuous (fun t => B t w)) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    P {w | 8*r^2*k < (brownianBallExit B r w).toReal} ≤ (1/2 : ℝ≥0∞)^k := by
  let : IsProbabilityMeasure P := hB.gaussian.isProbabilityMeasure
  let Δ : ℝ≥0 := ⟨8*r^2,by positivity⟩
  let t (i : ℕ) := (i : ℝ≥0)*Δ
  let V (i : Fin d) (t : ℝ≥0) (w : Ω) := B t w i
  have hV := brownian_family_of_euclidean hB.gaussian hB.mean hB.covariance hB.continuous_paths
  have hVc (i : Fin d) (w : Ω) : Continuous (fun t => V i t w) := (EuclideanSpace.proj i).continuous.comp (hc w)
  have hstep (i : ℕ) : t (i+1) = t i+Δ := by simp [t,add_mul]
  have H (i : ℕ) : P.real (ballSurvival B (t i) r) ≤ (1/2 : ℝ)^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      let C (s : ℝ≥0) (w : Ω) := B (t i+s) w-B (t i) w
      let E := ballSurvival C Δ (2*r)
      let A := ballSurvival B (t i) r
      have hE : P.real E ≤ 1/2 := survival_one (standardBrownian_shift hB _) hd (by positivity)
        (by change 8*r^2 = 2*(2*r)^2; ring)
      let mf := MeasurableSpace.comap (fun w (q : Fin d × ℝ≥0) => V q.1 (t i+q.2) w - V q.1 (t i) w) inferInstance
      have hEm : MeasurableSet[mf] E := by
        apply MeasurableSet.compl
        apply brownianFamilySquareMaxEvent_measurable
        · exact fun j w => ((hVc j w).comp (continuous_const.add continuous_id)).sub continuous_const
        · intro j s _
          exact (measurable_pi_apply (j,s)).comp (comap_measurable
            (fun w (q : Fin d × ℝ≥0) => V q.1 (t i+q.2) w - V q.1 (t i) w))
      have hAm : MeasurableSet[brownianFamilyPast V (t i)] A :=
        (brownianFamilySquareMaxEvent_measurable (mΩ := brownianFamilyPast V (t i)) hVc (t i)
          (fun j _ hs => brownianFamilyPast_eval (B := V) hs j) _).compl
      have hind := (hV.indep_future_past (mΩ := mΩ) (t i)).meas_inter hEm hAm
      have hsub : ballSurvival B (t (i+1)) r ⊆ E ∩ A := by
        intro w hw
        have hw' := (mem_ballSurvival _ _ _).mp hw
        have htime : t i ≤ t (i+1) := by rw [hstep]; exact le_add_of_nonneg_right zero_le
        refine ⟨(mem_ballSurvival _ _ _).mpr ?_,(mem_ballSurvival _ _ _).mpr (fun s hs => hw' s (hs.trans htime))⟩
        intro s hs
        have h₁ := hw' (t i+s) (by rw [hstep]; exact add_le_add le_rfl hs)
        have h₂ := hw' (t i) htime
        have hnorm := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (B (t i+s) w) (B (t i) w)) 2
        change ‖B (t i+s) w - B (t i) w‖^2 < _
        nlinarith only [h₁,h₂,hnorm,sq_nonneg (‖B (t i+s) w‖-‖B (t i) w‖)]
      apply (measureReal_mono hsub).trans
      change (P (E ∩ A)).toReal ≤ _
      rw [hind,ENNReal.toReal_mul,pow_succ,mul_comm (P E).toReal]
      exact mul_le_mul ih hE measureReal_nonneg (by positivity)
  have hsub : {w | 8*r^2*k < (brownianBallExit B r w).toReal} ⊆ ballSurvival B (t k) r := by
    intro w hw
    apply (mem_ballSurvival _ _ _).mpr
    intro s hs
    by_contra! hbad
    have h : brownianBallExit B r w ≤ (s : ℝ≥0∞) := hittingAfter_le_of_mem zero_le hbad
    have hle := ENNReal.toReal_mono ENNReal.coe_ne_top h
    have hkt : (s : ℝ) ≤ k*(8*r^2) := by exact_mod_cast hs
    change 8*r^2*k < _ at hw
    rw [ENNReal.coe_toReal] at hle
    linarith only [hle,hkt,hw]
  apply (measure_mono hsub).trans
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (by finiteness)).mp
  simpa [Measure.real,ENNReal.toReal_pow] using H k

/-- The normalized Brownian exit clock at any deterministic radius has a
geometric tail and a uniform moment bound for every real order at least two. -/
theorem brownian_ball_exit_tail_Lp (hB : StandardBrownianMotion B P) (hd : 0 < d)
    {r : ℝ} (hr : 0 ≤ r) :
    let F (w : Ω) := (brownianBallExit B r w).toReal
    (∀ k : ℕ, P {w | 8*r^2*k < F w} ≤ (1/2 : ℝ≥0∞)^k) ∧
    ∀ p : ℝ, 2 ≤ p → eLpNorm F (.ofReal p) P ≤ .ofReal (128*r^2*p) := by
  let : IsProbabilityMeasure P := hB.gaussian.isProbabilityMeasure
  intro F
  rcases hr.eq_or_lt with rfl | hr
  · have he (w : Ω) : brownianBallExit B 0 w = 0 := le_antisymm
      (hittingAfter_le_of_mem (i := (0 : ℝ≥0)) le_rfl (by simp : ‖B 0 w‖^2 ∈ Ici ((d : ℝ)*0^2))) bot_le
    simp [F,he]
  obtain ⟨C,hC,hc,he⟩ := standardBrownian_continuous_version hB
  let G (w : Ω) := (brownianBallExit C r w).toReal
  have hG : Measurable G := ENNReal.measurable_toReal.comp (brownianBallExit_measurable hC.measurable hc r)
  have heq : F =ᵐ[P] G := he.mono fun w hw => congrArg ENNReal.toReal (brownianBallExit_congr r w hw).symm
  have H (k : ℕ) := ball_tail_continuous hC hd hc hr k
  constructor
  · intro k
    apply (measure_mono_ae ?_).trans (H k)
    filter_upwards [heq] with w h
    change 8*r^2*k < F w → 8*r^2*k < G w
    exact fun hw => h ▸ hw
  · intro p hp
    rw [eLpNorm_congr_ae heq]
    have h := geometric_tail_Lp P G hG (fun _ => ENNReal.toReal_nonneg) (r := 8*r^2) (by positivity) hp
      (fun k => (H k).trans (by exact le_mul_of_one_le_left' (by norm_num)))
    exact h.trans_eq (congrArg ENNReal.ofReal (by ring))

end Capacity.Paper62
