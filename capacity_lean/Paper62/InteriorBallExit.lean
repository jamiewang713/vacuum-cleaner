import Paper62.ShiftedBrownianMartingale
import Paper62.InteriorExitLimit
import Capacity.BrownianVarianceReplacement

/-! The mean first exit from the unit ball, for each interior starting
point and normalized Brownian covariance t I / d, as on page 7. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
namespace Capacity.Paper62

def normalizedUnitBallExit {d : ℕ} {Ω : Type*} (B : ℝ≥0 → Ω → Space d) (x : Space d) : Ω → ℝ≥0∞ :=
  hittingAfter (fun t w => ‖x+(Real.sqrt d)⁻¹ • B t w‖^2) (Ici 1) 0

private theorem interior_clock_continuous {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → Space d} (bm : StandardBrownianMotion B P) (cont : ∀ w, Continuous (fun t => B t w))
    (hd : 0<d) (x : Space d) (inside : ‖x‖<1) :
    let τ := normalizedUnitBallExit B x
    AEMeasurable τ P ∧ Integrable (fun w => (τ w).toReal) P ∧
      (∫ w, (τ w).toReal ∂P)=1-‖x‖^2 ∧ ∀ᵐ w ∂P, τ w<∞ := by
  let := bm.gaussian.isProbabilityMeasure
  let S (t : ℝ≥0) (w : Ω) := ‖x+(Real.sqrt d)⁻¹ • B t w‖^2
  let V (i : Fin d) (t : ℝ≥0) (w : Ω) := B t w i
  let mV (i : Fin d) (t : ℝ≥0) : Measurable (V i t) :=
    (EuclideanSpace.proj i).continuous.measurable.comp (bm.measurable t)
  let F := brownianFamilyFiltration mV
  have mart : Martingale (fun t w => S t w-(t:ℝ)) F P := shifted_brownian_square_martingale bm hd x
  have mS (t) : Measurable (S t) := ((measurable_const.add ((bm.measurable t).const_smul ((Real.sqrt d)⁻¹:ℝ))).norm).pow_const 2
  have cS (w) : Continuous (fun t => S t w) := (continuous_const.add ((cont w).const_smul ((Real.sqrt d)⁻¹:ℝ))).norm.pow 2
  have beginAt : ∀ᵐ w ∂P, S 0 w=‖x‖^2 := bm.zero_ae.mono fun w hw => by simp only [S,hw,smul_zero,add_zero]
  apply interior_exit_mean_of_capped_identities S (fun _ _ => sq_nonneg _) mS cS (sq_nonneg _)
    (by nlinarith only [mul_pos (sub_pos.mpr inside) (show 0<1+‖x‖ by positivity)]) beginAt
  intro n τ
  have past (t : ℝ≥0) : brownianPast S t ≤ F t := by
    let : MeasurableSpace Ω := F t
    have m (s : Iic t) : Measurable (S s) := by
      have av : @Measurable Ω ℝ (F s) _ (S s) := by
        have mc : @Measurable Ω ℝ (F s) _ (fun _ => ((s:ℝ≥0):ℝ)) := measurable_const
        have h := (mart.stronglyMeasurable s).measurable.add mc
        simpa only [Pi.add_def,sub_add_cancel] using h
      exact av.mono (F.mono s.property) le_rfl
    exact (measurable_pi_lambda _ m).comap_le
  have stop : IsStoppingTime F (fun w => (τ w:WithTop ℝ≥0)) := by
    intro t
    simpa only [WithTop.coe_le_coe] using past t _ (brownianIntervalExit_stopping cS 1 2 n t)
  have time : Integrable (fun w => (τ w:ℝ)) P := Integrable.of_bound
    (NNReal.continuous_coe.measurable.comp (brownianIntervalExit_measurable mS cS 1 2 n)).aestronglyMeasurable n
    (ae_of_all _ fun w => by rw [Real.norm_of_nonneg (τ w).coe_nonneg]; exact_mod_cast brownianIntervalExit_le (B:=S) 1 2 n w)
  obtain ⟨int,mean⟩ := continuous_martingale_bounded_optional mart
    (ae_of_all _ fun w => (cS w).sub NNReal.continuous_coe) τ stop n (brownianIntervalExit_le 1 2 n)
  have terminal : Integrable (fun w => S (τ w) w) P := by
    have add := int.add time
    change Integrable (fun w => (S (τ w) w-(τ w:ℝ))+(τ w:ℝ)) P at add
    simpa only [sub_add_cancel] using add
  change (∫ w, S (τ w) w-(τ w:ℝ) ∂P)=∫ w, S 0 w-((0:ℝ≥0):ℝ) ∂P at mean
  rw [integral_sub terminal time] at mean
  simp only [NNReal.coe_zero,sub_zero,integral_congr_ae beginAt,integral_const,probReal_univ,one_smul] at mean
  exact ⟨time,terminal,by linarith only [mean]⟩

theorem normalized_unit_ball_exit_mean {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → Space d} (bm : StandardBrownianMotion B P) (hd : 0<d) (x : Space d) (inside : ‖x‖<1) :
    let τ := normalizedUnitBallExit B x
    AEMeasurable τ P ∧ Integrable (fun w => (τ w).toReal) P ∧
      (∫ w, (τ w).toReal ∂P)=1-‖x‖^2 ∧ ∀ᵐ w ∂P, τ w<∞ := by
  obtain ⟨C,hC,cont,same⟩ := standardBrownian_continuous_version bm
  have eq : normalizedUnitBallExit C x =ᵐ[P] normalizedUnitBallExit B x := by
    filter_upwards [same] with w hw
    let stop (f : ℝ≥0 → Space d) := normalizedUnitBallExit (fun t (_ : Unit) => f t) x ()
    exact congrArg stop (funext hw)
  have realEq := eq.fun_comp ENNReal.toReal
  obtain ⟨meas,int,mean,finite⟩ := interior_clock_continuous hC cont hd x inside
  exact ⟨meas.congr eq,int.congr realEq,(integral_congr_ae realEq.symm).trans mean,
    (finite.and eq).mono fun w ⟨hw,e⟩ => e ▸ hw⟩

end Capacity.Paper62
