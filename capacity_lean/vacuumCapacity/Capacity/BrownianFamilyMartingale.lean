import Capacity.BrownianFamily

/-! The squared Euclidean radius minus dimension times time is a
martingale for the full vector Brownian past. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace Capacity

variable {ι Ω : Type*} [DecidableEq ι] [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} {B : ι → ℝ≥0 → Ω → ℝ}

private theorem family_condExp_increment (hB : IsBrownianFamily B P)
    (hBm : ∀ i t, Measurable (B i t)) (i : ι)
    (s u : ℝ≥0) (f : ℝ → ℝ) (hf : Measurable f) :
    P[fun ω ↦ f (B i (s + u) ω - B i s ω) | brownianFamilyPast B s] =ᵐ[P]
      fun _ ↦ ∫ ω, f (B i u ω) ∂P := by
  have : IsProbabilityMeasure P := hB.gaussian.isProbabilityMeasure
  have hi := (hB.indep_future_past s).comp (measurable_pi_apply (i, u)) measurable_id
  have hi' := (IndepFun_iff_Indep _ _ _).mp hi
  have hc := condExp_indep_eq ((hBm i (s + u)).sub (hBm i s)).comap_le
    (brownianFamilyPast_le hBm s)
    (hf.comp (comap_measurable (fun ω ↦ B i (s + u) ω - B i s ω))).stronglyMeasurable hi'
  have hbi := (hB.coordinate i).toIsPreBrownianReal
  have heq : (∫ ω, f (B i (s + u) ω - B i s ω) ∂P) = ∫ ω, f (B i u ω) ∂P :=
    (((hbi.shift s).hasLaw_eval u).integral_comp hf.aestronglyMeasurable).trans
      ((hbi.hasLaw_eval u).integral_comp hf.aestronglyMeasurable).symm
  dsimp only [Function.comp_def] at hc
  rw [heq] at hc
  exact hc

/-- Each centered square is a martingale even when all coordinates of
the prefix have been observed. -/
theorem brownian_family_coordinate_square_martingale
    (hB : IsBrownianFamily B P) (hBm : ∀ i t, Measurable (B i t)) (i : ι) :
    Martingale (fun t ω ↦ (B i t ω) ^ 2 - (t : ℝ)) (brownianFamilyFiltration hBm) P := by
  have : IsProbabilityMeasure P := hB.gaussian.isProbabilityMeasure
  have hbi := (hB.coordinate i).toIsPreBrownianReal
  have hLp t := (hbi.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hmeas t : @Measurable Ω ℝ (brownianFamilyPast B t) _ (B i t) :=
    brownianFamilyPast_eval le_rfl i
  refine ⟨fun t ↦ ((hmeas t).pow_const 2 |>.sub measurable_const).stronglyMeasurable, ?_⟩
  intro s t hst
  let D := B i t - B i s
  let S : Ω → ℝ := fun ω ↦ (B i s ω) ^ 2
  let X := B i s * D
  let Q : Ω → ℝ := fun ω ↦ (D ω) ^ 2
  have hDi : Integrable D P := (hbi.integrable_eval t).sub (hbi.integrable_eval s)
  have hSi : Integrable S P := (hLp s).integrable_sq
  have hXi : Integrable X P := (hLp s).integrable_mul ((hLp t).sub (hLp s))
  have hQi : Integrable Q P := ((hLp t).sub (hLp s)).integrable_sq
  have hcd : P[D | brownianFamilyPast B s] =ᵐ[P] fun _ ↦ 0 := by
    change P[fun ω ↦ B i t ω - B i s ω | brownianFamilyPast B s] =ᵐ[P] fun _ ↦ 0
    simpa only [id_eq, add_tsub_cancel_of_le hst, hbi.integral_eval]
      using family_condExp_increment hB hBm i s (t - s) id measurable_id
  have hcq : P[Q | brownianFamilyPast B s] =ᵐ[P] fun _ ↦ ((t - s : ℝ≥0) : ℝ) := by
    have hc := family_condExp_increment hB hBm i s (t - s) (fun x ↦ x ^ 2) (by fun_prop)
    change P[fun ω ↦ (B i (s + (t - s)) ω - B i s ω) ^ 2 | brownianFamilyPast B s] =ᵐ[P]
      fun _ ↦ ∫ ω, (B i (t - s) ω) ^ 2 ∂P at hc
    rw [brownian_integral_sq hbi] at hc
    simpa only [Q, D, Pi.sub_apply, add_tsub_cancel_of_le hst] using hc
  have hcx : P[X | brownianFamilyPast B s] =ᵐ[P] fun _ ↦ 0 := by
    have hx := condExp_mul_of_stronglyMeasurable_left (hmeas s).stronglyMeasurable hXi hDi
    filter_upwards [hx, hcd] with ω hω hd
    change P[X | brownianFamilyPast B s] ω = B i s ω * P[D | brownianFamilyPast B s] ω at hω
    rw [hd, mul_zero] at hω
    exact hω
  have hcs : P[S | brownianFamilyPast B s] = S := condExp_of_stronglyMeasurable
    (brownianFamilyPast_le hBm s) ((hmeas s).pow_const 2).stronglyMeasurable hSi
  have hsum1 := condExp_add hSi hXi (brownianFamilyPast B s)
  have hsum2 := condExp_add (hSi.add hXi) hXi (brownianFamilyPast B s)
  have hsum3 := condExp_add ((hSi.add hXi).add hXi) hQi (brownianFamilyPast B s)
  have heq : S + X + X + Q = (fun ω ↦ (B i t ω) ^ 2) := by
    funext ω
    dsimp [S, X, Q, D]
    ring
  rw [heq] at hsum3
  have hcsub := condExp_sub (hLp t).integrable_sq (integrable_const (t : ℝ))
    (brownianFamilyPast B s)
  rw [condExp_const (brownianFamilyPast_le hBm s)] at hcsub
  filter_upwards [hsum1, hsum2, hsum3, hcx, hcq, hcsub] with ω h1 h2 h3 hx hq hsub
  change P[fun ω ↦ (B i t ω) ^ 2 - (t : ℝ) | brownianFamilyPast B s] ω =
    (B i s ω) ^ 2 - (s : ℝ)
  change P[fun ω ↦ (B i t ω) ^ 2 - (t : ℝ) | brownianFamilyPast B s] ω =
    P[fun ω ↦ (B i t ω) ^ 2 | brownianFamilyPast B s] ω - (t : ℝ) at hsub
  dsimp only [Pi.add_apply] at h1 h2 h3
  rw [hcs, hx, add_zero] at h1
  rw [h1, hx, add_zero] at h2
  rw [h2, hq] at h3
  rw [h3, NNReal.coe_sub hst] at hsub
  dsimp only [S] at hsub
  linarith

/-- Summing the coordinate martingales gives the squared radius with
exact dimension factor, rather than a coordinate union bound. -/
theorem brownian_family_square_norm_martingale [Fintype ι]
    (hB : IsBrownianFamily B P) (hBm : ∀ i t, Measurable (B i t)) :
    Martingale (fun t ω ↦ (∑ i, (B i t ω) ^ 2) - Fintype.card ι * (t : ℝ))
      (brownianFamilyFiltration hBm) P := by
  have hsum (J : Finset ι) : Martingale
      (∑ i ∈ J, fun t ω ↦ (B i t ω) ^ 2 - (t : ℝ)) (brownianFamilyFiltration hBm) P := by
    induction J using Finset.induction_on with
    | empty => simpa using martingale_zero ℝ (brownianFamilyFiltration hBm) P
    | @insert i J hi ih =>
      rw [Finset.sum_insert hi]
      exact (brownian_family_coordinate_square_martingale hB hBm i).add ih
  convert hsum Finset.univ using 1
  ext t ω
  simp [Finset.sum_apply, Finset.sum_sub_distrib]

end Capacity
