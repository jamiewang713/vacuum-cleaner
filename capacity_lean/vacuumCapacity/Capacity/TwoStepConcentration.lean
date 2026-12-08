import Capacity.PoissonEndpointBound
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Group.Prod

/-! A concentration bound for two independent nearest-Poisson increments.
The domination and radius tail used below are derived for the original
first-jump law, rather than postulated as model assumptions. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace Capacity

theorem separated_equal_ball_overlap {d : ℕ} (u c : Space d) {ρ : ℝ}
    (hρ : 0 < ρ) (hsep : ρ / 2 ≤ dist u c) :
    volume (ball u ρ ∩ ball c ρ) ≤
      ENNReal.ofReal (Real.sqrt 15 / 4) ^ d * volume (ball (0 : Space d) ρ) := by
  have hsub : ball u ρ ∩ ball c ρ ⊆
      ball ((1 / 2 : ℝ) • (u + c)) ((Real.sqrt 15 / 4) * ρ) := by
    intro x hx
    have hxu : dist x u < ρ := hx.1
    have hxc : dist x c < ρ := hx.2
    have hpar := parallelogram_law_with_norm ℝ (x - u) (x - c)
    have hsum : x - u + (x - c) =
        (2 : ℝ) • (x - (1 / 2 : ℝ) • (u + c)) := by module
    have hdiff : x - u - (x - c) = c - u := by abel
    rw [hsum, hdiff, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), norm_sub_rev c u] at hpar
    have hxu2 : dist x u ^ 2 < ρ ^ 2 := by nlinarith [dist_nonneg (x := x) (y := u)]
    have hxc2 : dist x c ^ 2 < ρ ^ 2 := by nlinarith [dist_nonneg (x := x) (y := c)]
    have hsep2 := pow_le_pow_left₀ (by positivity : 0 ≤ ρ / 2) hsep 2
    simp only [dist_eq_norm] at hxu2 hxc2 hsep2
    have hsqrt := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15)
    have hrad : 0 < Real.sqrt 15 / 4 * ρ := by positivity
    change ‖x - (1 / 2 : ℝ) • (u + c)‖ < Real.sqrt 15 / 4 * ρ
    nlinarith [sq_nonneg (‖x - (1 / 2 : ℝ) • (u + c)‖ - Real.sqrt 15 / 4 * ρ)]
  have h := measure_mono (μ := volume) hsub
  rw [Measure.addHaar_ball_mul_of_pos volume _ (by positivity : 0 < Real.sqrt 15 / 4),
    finrank_euclideanSpace] at h
  simpa only [Fintype.card_fin,
    ENNReal.ofReal_pow (by positivity : 0 ≤ Real.sqrt 15 / 4)] using h

theorem convolution_le_volume {d : ℕ} (ν η : Measure (Space d))
    [IsProbabilityMeasure ν] [IsProbabilityMeasure η] (hν : ν ≤ volume) :
    ν ∗ η ≤ volume := by
  apply Measure.le_iff.mpr
  intro F hF
  rw [Measure.conv, Measure.map_apply (by fun_prop) hF,
    Measure.prod_apply_symm (hF.preimage (by fun_prop))]
  calc
    _ ≤ ∫⁻ _y, volume F ∂η := by
      apply lintegral_mono
      intro y
      exact (Measure.le_iff'.mp hν ((fun x => x + y) ⁻¹' F)).trans_eq
        (measure_preimage_add_right volume y F)
    _ = _ := by simp

theorem volume_small_jump_sum_far {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {F : Set (Space d)} (hF : MeasurableSet F) :
    ((volume : Measure (Space d)).prod volume)
      {p : Space d × Space d | p.1 + p.2 ∈ F ∧ ρ / 2 ≤ dist (p.1 + p.2) 0 ∧
        p.1 ∈ ball 0 ρ ∧ p.2 ∈ ball 0 ρ} ≤
      (ENNReal.ofReal (Real.sqrt 15 / 4) ^ d * volume (ball (0 : Space d) ρ)) * volume F := by
  let D : Set (Space d × Space d) :=
    {p | p.1 ∈ F ∧ ρ / 2 ≤ dist p.1 0 ∧ p.2 ∈ ball 0 ρ ∧ p.2 ∈ ball p.1 ρ}
  have hD : MeasurableSet D :=
    (hF.preimage measurable_fst).inter
      ((measurableSet_le measurable_const (measurable_fst.dist measurable_const)).inter
        ((isOpen_ball.measurableSet.preimage measurable_snd).inter
          (measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const)))
  have heq : {p : Space d × Space d | p.1 + p.2 ∈ F ∧ ρ / 2 ≤ dist (p.1 + p.2) 0 ∧
        p.1 ∈ ball 0 ρ ∧ p.2 ∈ ball 0 ρ} =
      (fun p : Space d × Space d => (p.1 + p.2, p.2)) ⁻¹' D := by
    ext p
    have hid : p.2 - (p.1 + p.2) = -p.1 := by abel
    simp only [D, Set.mem_preimage, Set.mem_ofPred_eq, mem_ball, dist_eq_norm, sub_zero,
      hid, norm_neg]
    tauto
  calc
    _ = ((volume : Measure (Space d)).prod volume) D := by
      rw [heq, ← Measure.map_apply (by fun_prop) hD,
        (measurePreserving_add_prod (volume : Measure (Space d)) volume).map_eq]
    _ = ∫⁻ z, volume ((fun y => (z, y)) ⁻¹' D) := Measure.prod_apply hD
    _ ≤ ∫⁻ z, F.indicator (fun _ =>
        ENNReal.ofReal (Real.sqrt 15 / 4) ^ d * volume (ball (0 : Space d) ρ)) z := by
      apply lintegral_mono
      intro z
      dsimp only
      by_cases hzF : z ∈ F
      · rw [indicator_of_mem hzF]
        by_cases hzR : ρ / 2 ≤ dist z 0
        · have hfiber : (fun y => (z, y)) ⁻¹' D = ball 0 ρ ∩ ball z ρ := by
            ext y
            simp only [D, Set.mem_preimage, Set.mem_ofPred_eq, hzF, hzR, true_and,
              mem_inter_iff]
          rw [hfiber]
          exact separated_equal_ball_overlap 0 z hρ (by simpa only [dist_comm] using hzR)
        · simp only [D, Set.preimage, Set.mem_ofPred_eq, hzR, false_and, and_false,
            Set.ofPred_false, measure_empty, zero_le]
      · simp only [D, Set.preimage, Set.mem_ofPred_eq, hzF, false_and,
          Set.ofPred_false, measure_empty, zero_le]
    _ ≤ _ := lintegral_indicator_const_le _ _

theorem two_step_concentration {d : ℕ} (ν : Measure (Space d))
    [IsProbabilityMeasure ν] (hν : ν ≤ volume) {ρ : ℝ} (hρ : 0 < ρ)
    {F : Set (Space d)} (hF : MeasurableSet F) :
    (ν ∗ ν) F ≤ volume (ball (0 : Space d) (ρ / 2)) +
      (ENNReal.ofReal (Real.sqrt 15 / 4) ^ d * volume (ball (0 : Space d) ρ)) * volume F +
        2 * ν (ball (0 : Space d) ρ)ᶜ := by
  let small : Set (Space d × Space d) := {p | p.1 + p.2 ∈ ball 0 (ρ / 2)}
  let far : Set (Space d × Space d) :=
    {p | p.1 + p.2 ∈ F ∧ ρ / 2 ≤ dist (p.1 + p.2) 0 ∧
      p.1 ∈ ball 0 ρ ∧ p.2 ∈ ball 0 ρ}
  let leftLong : Set (Space d × Space d) := {p | p.1 ∉ ball 0 ρ}
  let rightLong : Set (Space d × Space d) := {p | p.2 ∉ ball 0 ρ}
  have hsub : {p : Space d × Space d | p.1 + p.2 ∈ F} ⊆
      small ∪ (far ∪ (leftLong ∪ rightLong)) := by
    intro p hp
    by_cases hs : p ∈ small
    · exact Or.inl hs
    · right
      by_cases hl : p.1 ∈ ball 0 ρ
      · by_cases hr : p.2 ∈ ball 0 ρ
        · left
          exact ⟨hp, by
            change ¬ dist (p.1 + p.2) 0 < ρ / 2 at hs
            exact le_of_not_gt hs, hl, hr⟩
        · exact Or.inr (Or.inr hr)
      · exact Or.inr (Or.inl hl)
  have hsmall : (ν.prod ν) small ≤ volume (ball (0 : Space d) (ρ / 2)) := by
    have h := Measure.le_iff'.mp (convolution_le_volume ν ν hν) (ball 0 (ρ / 2))
    rw [Measure.conv, Measure.map_apply (by fun_prop) isOpen_ball.measurableSet] at h
    exact h
  have hfar : (ν.prod ν) far ≤
      (ENNReal.ofReal (Real.sqrt 15 / 4) ^ d * volume (ball (0 : Space d) ρ)) * volume F :=
    (Measure.le_iff'.mp (Measure.prod_mono hν hν) far).trans
      (volume_small_jump_sum_far hρ hF)
  have hleft : (ν.prod ν) leftLong = ν (ball (0 : Space d) ρ)ᶜ := by
    have he : leftLong = (ball 0 ρ)ᶜ ×ˢ univ := by ext p; simp [leftLong]
    rw [he]
    simp
  have hright : (ν.prod ν) rightLong = ν (ball (0 : Space d) ρ)ᶜ := by
    have he : rightLong = univ ×ˢ (ball 0 ρ)ᶜ := by ext p; simp [rightLong]
    rw [he]
    simp
  rw [Measure.conv, Measure.map_apply (by fun_prop) hF]
  calc
    _ ≤ (ν.prod ν) small + ((ν.prod ν) far +
        ((ν.prod ν) leftLong + (ν.prod ν) rightLong)) :=
      (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl
        ((measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _)))))
    _ ≤ volume (ball (0 : Space d) (ρ / 2)) +
        ((ENNReal.ofReal (Real.sqrt 15 / 4) ^ d * volume (ball (0 : Space d) ρ)) * volume F +
          (ν (ball (0 : Space d) ρ)ᶜ + ν (ball (0 : Space d) ρ)ᶜ)) := by
      rw [hleft, hright]
      exact add_le_add hsmall (add_le_add hfar le_rfl)
    _ = _ := by ring

theorem convolution_preserves_volume_bound {d : ℕ} (ν η : Measure (Space d))
    [IsProbabilityMeasure ν] [IsProbabilityMeasure η] {A B : ℝ≥0∞}
    (hν : ∀ E : Set (Space d), MeasurableSet E → ν E ≤ A * volume E + B)
    {F : Set (Space d)} (hF : MeasurableSet F) :
    (ν ∗ η) F ≤ A * volume F + B := by
  rw [Measure.conv, Measure.map_apply (by fun_prop) hF,
    Measure.prod_apply_symm (hF.preimage (by fun_prop))]
  calc
    _ ≤ ∫⁻ _y, A * volume F + B ∂η := by
      apply lintegral_mono
      intro y
      have h := hν ((fun x => x + y) ⁻¹' F) (hF.preimage (by fun_prop))
      rwa [measure_preimage_add_right volume y F] at h
    _ = _ := by simp

/-- The convolution law of a sum of independent increments with law ν. -/
def iidSumLaw {d : ℕ} (ν : Measure (Space d)) : ℕ → Measure (Space d)
  | 0 => Measure.dirac 0
  | n + 1 => ν ∗ iidSumLaw ν n

theorem iidSumLaw_probability {d : ℕ} (ν : Measure (Space d))
    [IsProbabilityMeasure ν] (n : ℕ) : IsProbabilityMeasure (iidSumLaw ν n) := by
  induction n with
  | zero => change IsProbabilityMeasure (Measure.dirac (0 : Space d)); infer_instance
  | succ n ih =>
      have := ih
      change IsProbabilityMeasure (ν ∗ iidSumLaw ν n)
      infer_instance

theorem iid_sum_concentration {d : ℕ} (ν : Measure (Space d))
    [IsProbabilityMeasure ν] (hν : ν ≤ volume) (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    {F : Set (Space d)} (hF : MeasurableSet F) :
    iidSumLaw ν (n + 2) F ≤ volume (ball (0 : Space d) (ρ / 2)) +
      (ENNReal.ofReal (Real.sqrt 15 / 4) ^ d * volume (ball (0 : Space d) ρ)) * volume F +
        2 * ν (ball (0 : Space d) ρ)ᶜ := by
  have := iidSumLaw_probability ν n
  have hid : iidSumLaw ν (n + 2) = (ν ∗ ν) ∗ iidSumLaw ν n := by
    change ν ∗ (ν ∗ iidSumLaw ν n) = _
    exact (Measure.conv_assoc ν ν (iidSumLaw ν n)).symm
  rw [hid]
  have h := convolution_preserves_volume_bound (ν ∗ ν) (iidSumLaw ν n)
    (A := ENNReal.ofReal (Real.sqrt 15 / 4) ^ d * volume (ball (0 : Space d) ρ))
    (B := volume (ball (0 : Space d) (ρ / 2)) + 2 * ν (ball (0 : Space d) ρ)ᶜ)
    (fun E hE => by
      have hb := two_step_concentration ν hν hρ hE
      convert hb using 1; ac_rfl) hF
  convert h using 1; ac_rfl

/-- For every sum of at least two independent original Poisson nearest-point
increments, every small-volume target has the same quantitative bound.
The density domination and tail are discharged from the original model. -/
theorem UnitPoissonCountLaw.iid_sum_small_set_bound {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d) (n : ℕ)
    {ρ : ℝ} (hρ : 0 < ρ) {F : Set (Space d)} (hF : MeasurableSet F)
    (hv : volume F ≤ (1 / 4 : ℝ≥0∞)) :
    iidSumLaw (poissonFirstJumpLaw μ config) (n + 2) F ≤
      (1 / 2 : ℝ≥0∞) ^ d * volume (ball (0 : Space d) ρ) +
      (ENNReal.ofReal (Real.sqrt 15 / 4) ^ d * volume (ball (0 : Space d) ρ)) / 4 +
        2 * ENNReal.ofReal (Real.exp (-(volume (ball (0 : Space d) ρ)).toReal)) := by
  have := hProcess.firstJumpLaw_probability
  have h := iid_sum_concentration (poissonFirstJumpLaw μ config)
    (hProcess.firstJumpLaw_le_volume hd) n hρ hF
  rw [hProcess.firstJumpLaw_tail hd ρ] at h
  have hhalf : volume (ball (0 : Space d) (ρ / 2)) =
      (1 / 2 : ℝ≥0∞) ^ d * volume (ball (0 : Space d) ρ) := by
    rw [show ρ / 2 = (1 / 2 : ℝ) * ρ by ring,
      Measure.addHaar_ball_mul_of_pos volume 0 (by norm_num : (0 : ℝ) < 1 / 2),
      finrank_euclideanSpace, Fintype.card_fin, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [hhalf] at h
  exact h.trans (add_le_add (add_le_add le_rfl (by
    simpa only [div_eq_mul_inv, one_mul] using
      (mul_le_mul' (le_refl (ENNReal.ofReal (Real.sqrt 15 / 4) ^ d *
        volume (ball (0 : Space d) ρ))) hv))) le_rfl)

end Capacity
