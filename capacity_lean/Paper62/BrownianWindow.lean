import Paper62.BrownianMarkedExit
import Paper62.FiniteMaximumMoment
import Capacity.BrownianIntegerOscillation
import Capacity.BrownianVarianceReplacement
import Capacity.ShortExcursionConcentration
import Mathlib.Topology.ContinuousMap.Compact

/-! Continuous-time Brownian fluctuations in the deterministic windows on page 7. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal RealInnerProductSpace

namespace Capacity.Paper62

variable {d : ℕ} {Q : Measure (BrownianTrajectory d)}

/-- Maximum Euclidean distance from the spatial origin up to time T. -/
def trajectoryMaximum (T : ℝ≥0) (f : BrownianTrajectory d) : ℝ :=
  ‖f.restrict (Icc 0 T)‖

theorem continuous_trajectoryMaximum (T : ℝ≥0) : Continuous (trajectoryMaximum (d := d) T) := by
  let e : C(Icc 0 T,ℝ≥0) := ⟨Subtype.val,continuous_subtype_val⟩
  exact continuous_norm.comp (ContinuousMap.continuous_precomp e)

theorem trajectoryMaximum_le {T : ℝ≥0} {f : BrownianTrajectory d} {r : ℝ} (hr : 0 ≤ r) :
    trajectoryMaximum T f ≤ r ↔ ∀ t ≤ T, ‖f t‖ ≤ r := by
  rw [trajectoryMaximum,ContinuousMap.norm_le _ hr]
  exact ⟨fun h t ht => h ⟨t,zero_le,ht⟩,fun h t => h t t.property.2⟩

private theorem terminal_norm_tail
    (hQ : StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q)
    (T : ℝ≥0) {r : ℝ} (hr : 0 < r) :
    Q.real {f | r ≤ ‖f T‖} ≤ (5 : ℝ)^d*Real.exp (-r^2/(8*T)) := by
  let : IsProbabilityMeasure Q := hQ.gaussian.isProbabilityMeasure
  apply subgaussian_norm_tail Q (fun f => f T) _ hr
  intro e he
  let L := innerSL ℝ e
  let X (f : BrownianTrajectory d) := L (f T)
  have hg : HasGaussianLaw X Q := (hQ.gaussian.hasGaussianLaw_eval T).map L
  have hm : (∫ f, X f ∂Q) = 0 := by
    rw [show (∫ f, X f ∂Q) = L (∫ f, f T ∂Q) from
      L.integral_comp_comm (hQ.gaussian.hasGaussianLaw_eval T).integrable,hQ.mean,map_zero]
  have hvar : Var[X; Q] = T := by
    have h := brownian_inner_covariance hQ.gaussian hQ.covariance e e T T
    change cov[X,X;Q] = _ at h
    rw [covariance_self hg.aemeasurable] at h
    simpa only [min_self,real_inner_self_eq_norm_sq,he,one_pow,mul_one] using h
  have hmap : HasSubgaussianMGF id T (Q.map X) := by
    rw [hg.map_eq_gaussianReal,hm,hvar,Real.toNNReal_coe]
    exact gaussianReal_subgaussian _
  exact HasSubgaussianMGF.of_map (Y := X) (X := id) hg.aemeasurable hmap

/-- The first exit and the independent remaining trajectory compare a
continuous maximum with the terminal Gaussian norm. The dimension enters
the cutoff only through the usual normalization by sqrt(d). -/
theorem brownian_maximum_tail_compare
    (hQ : StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q)
    (hd : 0 < d) (T : ℝ≥0) {r : ℝ} (hr : 0 < r) (hscale : 8*T ≤ r^2) :
    let R := Real.sqrt d*r
    Q.real {f | R < trajectoryMaximum T f} ≤
      2*((5 : ℝ)^d*Real.exp (-(R/2)^2/(8*T))) := by
  intro R
  let : IsProbabilityMeasure Q := hQ.gaussian.isProbabilityMeasure
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hR : 0 < R := mul_pos (Real.sqrt_pos.mpr hd') hr
  have hR2 : R^2 = d*r^2 := by simp [R,mul_pow,Real.sq_sqrt]
  let τ := sphereExitTime (d := d) r
  let F := {x : SphereExitRecord d | x.2.1 ≤ T}
  let C := {f : BrownianTrajectory d | trajectoryMaximum T f ≤ R/2}
  let A := sphereExitRecord (d := d) r ⁻¹' F
  let G := sphereExitStep (d := d) r ⁻¹' (F ×ˢ C)
  have mF : MeasurableSet F := measurableSet_le (measurable_fst.comp measurable_snd) measurable_const
  have mC : MeasurableSet C := measurableSet_le (continuous_trajectoryMaximum T).measurable measurable_const
  have ms : Measurable (sphereExitStep (d := d) r) :=
    measurable_sphereExitStep.comp (measurable_const.prodMk measurable_id)
  have hprod : Q.real G = Q.real A * Q.real C := by
    have h := congrArg (fun μ : Measure (SphereExitRecord d × BrownianTrajectory d) => μ (F ×ˢ C))
      (fixed_radius_exit_restart hQ hd hr.le)
    have mr : Measurable (sphereExitRecord (d := d) r) := ms.fst
    rw [Measure.map_apply ms (mF.prod mC),Measure.prod_prod,Measure.map_apply mr mF] at h
    exact (congrArg ENNReal.toReal h).trans ENNReal.toReal_mul
  have hsmall : 1/2 ≤ Q.real C := by
    have hb := euclidean_brownian_maximal_bound hQ.gaussian hQ.mean hQ.covariance hQ.continuous_paths
      hQ.measurable T (half_pos hR)
    have hsub : Cᶜ ⊆ {f : BrownianTrajectory d | ∃ s ∈ Icc 0 T, R/2 ≤ ‖f s‖} := by
      intro f hf
      change ¬ trajectoryMaximum T f ≤ R/2 at hf
      rw [trajectoryMaximum_le (half_pos hR).le] at hf
      push Not at hf
      obtain ⟨s,hs,hu⟩ := hf
      exact ⟨s,⟨zero_le,hs⟩,hu.le⟩
    have h := (measureReal_mono (μ := Q) hsub).trans hb
    rw [probReal_compl_eq_one_sub mC,Fintype.card_fin] at h
    have hnum := mul_le_mul_of_nonneg_left hscale hd'.le
    have he : (d : ℝ)*T/(R/2)^2 ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by nlinarith only [hnum,hR2])
    linarith only [h,he]
  have hhit := (brownian_ball_exit_clock hQ hd hr.le).2.2.2
  have hlarge : Q.real G ≤ Q.real {f : BrownianTrajectory d | R/2 ≤ ‖f T‖} := by
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hhit] with f h
    intro hf
    have ht : τ f ≤ T := hf.1
    have hw := (trajectoryMaximum_le (half_pos hR).le).mp hf.2 (T-τ f) (tsub_le_self)
    change ‖f (τ f+(T-τ f))-f (τ f)‖ ≤ R/2 at hw
    rw [add_tsub_cancel_of_le ht] at hw
    have heq : ‖f (τ f)‖^2 = R^2 := h.2.trans hR2.symm
    have hn : ‖f (τ f)‖ = R := (sq_eq_sq₀ (norm_nonneg _) hR.le).mp heq
    have ht' := norm_sub_le (f T) (f T-f (τ f))
    rw [sub_sub_cancel] at ht'
    change R/2 ≤ ‖f T‖
    linarith only [ht',hw,hn]
  have hsub : {f : BrownianTrajectory d | R < trajectoryMaximum T f} ⊆ A := by
    intro f hf
    have h : ¬ trajectoryMaximum T f ≤ R := not_le.mpr hf
    rw [trajectoryMaximum_le hR.le] at h
    push Not at h
    obtain ⟨s,hs,hu⟩ := h
    have hle : brownianBallExit (fun t (f : BrownianTrajectory d) => f t) r f ≤ (s : ℝ≥0∞) :=
      hittingAfter_le_of_mem zero_le (show d*r^2 ≤ ‖f s‖^2 from hR2 ▸ pow_le_pow_left₀ hR.le hu.le 2)
    exact ((ENNReal.toNNReal_mono ENNReal.coe_ne_top hle).trans hs)
  have hhalf := mul_le_mul_of_nonneg_left hsmall (measureReal_nonneg (μ := Q) (s := A))
  have hterminal := terminal_norm_tail hQ T (half_pos hR)
  have hmax := measureReal_mono (μ := Q) hsub
  linarith only [hmax,hhalf,hprod,hlarge,hterminal]

/-- Maximum in the paper's normalization, whose covariance is tI/d. -/
def normalizedTrajectoryMaximum (T : ℝ≥0) (f : BrownianTrajectory d) :=
  trajectoryMaximum T f / Real.sqrt d

private theorem maximum_sq_tail (hQ : StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q)
    (hd : 0 < d) {T : ℝ≥0} (hT : 0 < T) (k : ℕ) :
    Q {f | 256*(T : ℝ)*k < normalizedTrajectoryMaximum T f^2} ≤ 5*(1/2 : ℝ≥0∞)^k := by
  let : IsProbabilityMeasure Q := hQ.gaussian.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · grw [prob_le_one]
    norm_num
  have ht : 0 < (T : ℝ) := hT
  have hd' : 1 ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hk' : 1 ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  let r := 16*Real.sqrt ((T : ℝ)*k)
  have hr : 0 < r := by dsimp [r]; positivity
  have hr2 : r^2 = 256*T*k := by
    dsimp only [r]
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    ring
  have hscale : 8*(T : ℝ) ≤ r^2 := by
    rw [hr2]
    nlinarith only [mul_le_mul_of_nonneg_left hk' ht.le,ht]
  have h := brownian_maximum_tail_compare hQ hd T hr hscale
  let R := Real.sqrt d*r
  have hR2 : R^2 = d*r^2 := by simp [R,mul_pow,Real.sq_sqrt]
  change Q.real {f | R < trajectoryMaximum T f} ≤ 2*((5 : ℝ)^d*Real.exp (-(R/2)^2/(8*T))) at h
  have hsub : {f : BrownianTrajectory d | 256*(T : ℝ)*k < normalizedTrajectoryMaximum T f^2} ⊆
      {f | R < trajectoryMaximum T f} := by
    intro f hf
    have hf' : r^2 < normalizedTrajectoryMaximum T f^2 := hr2 ▸ hf
    have hnorm : 0 ≤ normalizedTrajectoryMaximum T f := div_nonneg (norm_nonneg _) hs.le
    have hg := (sq_lt_sq₀ hr.le hnorm).mp hf'
    change Real.sqrt d*r < trajectoryMaximum T f
    rw [mul_comm]
    exact (lt_div_iff₀ hs).mp hg
  have hex : -(R/2)^2/(8*(T : ℝ)) = -8*d*k := by
    rw [div_pow,hR2,hr2]
    field_simp
    ring
  have h5 : (5 : ℝ)^d ≤ Real.exp ((d : ℝ)*4) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp 4]) _
  have hdk : (d : ℝ) ≤ d*k := by simpa using mul_le_mul_of_nonneg_left hk' (Nat.cast_nonneg d)
  have hkd : (k : ℝ) ≤ d*k := by simpa using mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg k)
  have hnum : (5 : ℝ)^d * Real.exp (-(R/2)^2/(8*T)) ≤ (1/2 : ℝ)^k := by
    rw [hex]
    calc
      _ ≤ Real.exp ((d : ℝ)*4)*Real.exp (-8*d*k) := by gcongr
      _ = Real.exp ((d : ℝ)*4-8*d*k) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp ((k : ℝ)*(-1)) := Real.exp_le_exp.mpr (by linarith only [hdk,hkd])
      _ ≤ _ := by
        rw [Real.exp_nat_mul,Real.exp_neg,one_div]
        exact pow_le_pow_left₀ (by positivity) ((inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr
          (by linarith only [Real.add_one_le_exp 1])) _
  have H := ((measureReal_mono (μ := Q) hsub).trans h).trans (mul_le_mul_of_nonneg_left hnum (by norm_num))
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (by finiteness)).mp
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_ofNat]
  exact H.trans (by gcongr; norm_num)

/-- The normalized maximum over the whole continuous interval has an
absolute Lp bound of 64 sqrt(T p), including the zero-length interval. -/
theorem brownian_forward_maximum_Lp
    (hQ : StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q)
    (hd : 0 < d) (T : ℝ≥0) {p : ℝ} (hp : 2 ≤ p) :
    eLpNorm (normalizedTrajectoryMaximum T) (.ofReal p) Q ≤ .ofReal (64*Real.sqrt (T*p)) := by
  let : IsProbabilityMeasure Q := hQ.gaussian.isProbabilityMeasure
  let F := normalizedTrajectoryMaximum (d := d) T
  have hm : Measurable F := (continuous_trajectoryMaximum T).measurable.div_const _
  have hpos (f : BrownianTrajectory d) : 0 ≤ F f := div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have hp₀ : 0 < p := by linarith
  rcases eq_or_lt_of_le (zero_le : 0 ≤ T) with hT | hT
  · subst T
    have he : F =ᵐ[Q] 0 := by
      filter_upwards [hQ.zero_ae] with f hf
      have hm0 : trajectoryMaximum 0 f ≤ 0 := (trajectoryMaximum_le le_rfl).mpr
        (fun t ht => by rw [le_antisymm ht zero_le,hf,norm_zero])
      simp [F,normalizedTrajectoryMaximum,le_antisymm hm0 (norm_nonneg _)]
    change eLpNorm F _ Q ≤ _
    rw [eLpNorm_congr_ae he,eLpNorm_zero]
    exact zero_le
  have ht : 0 < (T : ℝ) := hT
  have hs := geometric_tail_Lp Q (fun f => F f^2) (hm.pow_const 2) (fun _ => sq_nonneg _)
    (by positivity : 0 < 256*(T : ℝ)) hp (maximum_sq_tail hQ hd hT)
  have he (f : BrownianTrajectory d) : F f^2 = ‖F f‖^(2 : ℝ) := by
    rw [Real.rpow_two,Real.norm_of_nonneg (hpos f)]
  simp_rw [he] at hs
  rw [eLpNorm_norm_rpow F (by norm_num : (0 : ℝ) < 2),ENNReal.rpow_two] at hs
  have hscale : (ENNReal.ofReal (64*Real.sqrt ((T : ℝ)*p)))^2 = .ofReal (16*(256*T)*p) := by
    rw [← ENNReal.ofReal_pow (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
    congr 1
    ring
  rw [← hscale] at hs
  have hq : ENNReal.ofReal p ≤ ENNReal.ofReal p * ENNReal.ofReal 2 :=
    le_mul_of_one_le_right' (by norm_num)
  apply (eLpNorm_le_eLpNorm_of_exponent_le hq hm.aestronglyMeasurable).trans
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
  simpa only [ENNReal.rpow_two] using hs

/-- The window is intersected with nonnegative time. Its center is the
deterministic time u and its spatial displacement is measured from f(u). -/
def trajectoryWindowMaximum (u H : ℝ≥0) (f : BrownianTrajectory d) : ℝ :=
  ‖(⟨fun t => f t-f u,(f.continuous.comp continuous_subtype_val).sub continuous_const⟩ :
    C(Icc (u-H) (u+H),Space d))‖ / Real.sqrt d

theorem continuous_trajectoryWindowMaximum (u H : ℝ≥0) :
    Continuous (trajectoryWindowMaximum (d := d) u H) := by
  apply Continuous.div_const _ (Real.sqrt d)
  apply continuous_norm.comp
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (continuous_eval.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).sub
    (continuous_eval.comp (continuous_fst.prodMk continuous_const))

theorem trajectoryWindowMaximum_bound (u H : ℝ≥0) (f : BrownianTrajectory d) :
    trajectoryWindowMaximum u H f ≤ 2*normalizedTrajectoryMaximum (2*H) (trajectoryAfter (u-H) f) := by
  let L := u-H
  let M := trajectoryMaximum (2*H) (trajectoryAfter L f)
  have hM : 0 ≤ M := norm_nonneg _
  have htime : u+H ≤ L+2*H := by
    have h₁ : u ≤ L+H := le_tsub_add
    simpa only [two_mul,add_assoc,add_comm,add_left_comm] using add_le_add_right h₁ H
  have hnorm (s : ℝ≥0) (hs : s ∈ Icc L (u+H)) : ‖f s-f L‖ ≤ M := by
    have ht : s-L ≤ 2*H := (tsub_le_iff_right).mpr (by simpa only [add_comm L] using hs.2.trans htime)
    have h := (trajectoryMaximum_le hM).mp le_rfl (s-L) ht
    change ‖f (L+(s-L))-f L‖ ≤ M at h
    rwa [add_tsub_cancel_of_le hs.1] at h
  have hu := hnorm u ⟨tsub_le_self,le_add_of_nonneg_right zero_le⟩
  let W : C(Icc (u-H) (u+H),Space d) :=
    ⟨fun t => f t-f u,(f.continuous.comp continuous_subtype_val).sub continuous_const⟩
  have hW : ‖W‖ ≤ 2*M := (ContinuousMap.norm_le _ (by positivity)).mpr fun s => by
    have h := norm_sub_le (f s-f L) (f u-f L)
    rw [sub_sub_sub_cancel_right] at h
    change ‖f s-f u‖ ≤ 2*M
    linarith only [h,hnorm s s.2,hu]
  change ‖W‖/Real.sqrt d ≤ 2*(M/Real.sqrt d)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hW (Real.sqrt_nonneg _)

theorem brownian_window_Lp
    (hQ : StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q)
    (hd : 0 < d) (u H : ℝ≥0) {p : ℝ} (hp : 2 ≤ p) :
    eLpNorm (trajectoryWindowMaximum u H) (.ofReal p) Q ≤ .ofReal (256*Real.sqrt (H*p)) := by
  let F := normalizedTrajectoryMaximum (d := d) (2*H)
  let U := F ∘ trajectoryAfter (u-H)
  have hpos (f) : 0 ≤ U f := div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have hW (f : BrownianTrajectory d) : 0 ≤ trajectoryWindowMaximum u H f :=
    div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have hm : Measurable F := (continuous_trajectoryMaximum (2*H)).measurable.div_const _
  have ma : Measurable (trajectoryAfter (d := d) (u-H)) :=
    continuous_trajectoryAfter.measurable.comp (measurable_const.prodMk measurable_id)
  have mp : MeasurePreserving (trajectoryAfter (d := d) (u-H)) Q Q := ⟨ma,(trajectoryAfter_law hQ _).map_eq⟩
  have he : eLpNorm U (.ofReal p) Q = eLpNorm F (.ofReal p) Q :=
    eLpNorm_comp_measurePreserving hm.aestronglyMeasurable mp
  have h := brownian_forward_maximum_Lp hQ hd (2*H) hp
  apply (eLpNorm_mono (g := (2 : ℝ) • U) (p := .ofReal p) (μ := Q) (fun f => ?_)).trans
  · rw [eLpNorm_const_smul,he]
    have htwo : ‖(2 : ℝ)‖ₑ = ENNReal.ofReal 2 := Real.enorm_eq_ofReal (by norm_num)
    rw [htwo]
    apply (mul_le_mul_of_nonneg_left h zero_le).trans
    rw [← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    have hp₀ : 0 < p := by linarith
    simp only [NNReal.coe_mul,NNReal.coe_ofNat,mul_assoc,Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h₂ : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    nlinarith only [mul_le_mul_of_nonneg_right h₂ (Real.sqrt_nonneg ((H : ℝ)*p))]
  · change ‖trajectoryWindowMaximum u H f‖ ≤ ‖2*U f‖
    rw [Real.norm_of_nonneg (hW f),Real.norm_of_nonneg (mul_nonneg (by norm_num) (hpos f))]
    exact trajectoryWindowMaximum_bound u H f

/-- The maximum over all the deterministic clock windows in a slab,
without any independence assumption on the windows or the exit times. -/
theorem brownian_grid_windows_Lp
    (hQ : StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q)
    (hd : 0 < d) {k m : ℕ} (hm : 1 ≤ m) (hk : k ≤ m) (u : ℕ → ℝ≥0) (H : ℝ≥0)
    {p : ℝ} (hp : 2 ≤ p) (hlog : 2*Real.log (2*m) ≤ p) :
    eLpNorm (fun f => (Finset.range (k+1)).sup' Finset.nonempty_range_add_one
      (fun i => trajectoryWindowMaximum (u i) H f)) (.ofReal p) Q ≤ .ofReal (512*Real.sqrt (H*p)) := by
  have hp₀ : 0 < p := by linarith
  have hs (i : ℕ) (f : BrownianTrajectory d) : 0 ≤ trajectoryWindowMaximum (u i) H f :=
    div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have h := finite_maximum_Lp (Finset.range (k+1)) Finset.nonempty_range_add_one
    (fun i => trajectoryWindowMaximum (u i) H) (fun i _ => (continuous_trajectoryWindowMaximum _ _).measurable)
    (by positivity : 0 ≤ 256*Real.sqrt (H*p)) hp₀ (fun i _ => brownian_window_Lp hQ hd _ _ hp)
  simp only [Real.norm_of_nonneg (hs _ _),Finset.card_range] at h
  apply h.trans
  apply ENNReal.ofReal_le_ofReal
  have hc := finite_maximum_factor hm (by omega : k+1 ≤ 2*m) hp₀ hlog
  linarith only [mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 256*Real.sqrt (H*p))]

end Capacity.Paper62
