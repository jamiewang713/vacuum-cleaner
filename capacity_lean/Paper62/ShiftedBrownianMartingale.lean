import Paper62.BrownianBallClock

/-! The square-norm martingale for normalized Brownian motion started
at an arbitrary deterministic spatial point (page 7). -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
namespace Capacity.Paper62

private theorem coordinate_martingale {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : Fin d → ℝ≥0 → Ω → ℝ} (family : IsBrownianFamily V P) (mV : ∀ i t, Measurable (V i t))
    (i : Fin d) : Martingale (V i) (brownianFamilyFiltration mV) P := by
  let := family.gaussian.isProbabilityMeasure
  let realBM := (family.coordinate i).toIsPreBrownianReal
  have adapt (s : ℝ≥0) : @Measurable Ω ℝ (brownianFamilyPast V s) _ (V i s) := brownianFamilyPast_eval le_rfl i
  refine ⟨fun s => (adapt s).stronglyMeasurable,?_⟩
  intro s t st
  let D (w : Ω) := V i t w-V i s w
  have indep := (family.indep_future_past s).comp (measurable_pi_apply (i,t-s)) measurable_id
  have hi : IndepFun D (fun w (j : Fin d × Iic s) => V j.1 j.2 w) P := by
    simpa only [D,Pi.sub_apply,Function.comp_def,add_tsub_cancel_of_le st,id_eq] using indep
  have cond := condExp_indep_eq ((mV i t).sub (mV i s)).comap_le (brownianFamilyPast_le mV s)
    (comap_measurable D).stronglyMeasurable ((IndepFun_iff_Indep _ _ _).mp hi)
  have mean : (∫ w, D w ∂P)=0 := by
    change (∫ w, V i t w-V i s w ∂P)=0
    rw [integral_sub (realBM.integrable_eval t) (realBM.integrable_eval s),
      realBM.integral_eval,realBM.integral_eval,sub_self]
  rw [mean] at cond
  have sub := condExp_sub (realBM.integrable_eval t) (realBM.integrable_eval s) (brownianFamilyPast V s)
  have same := condExp_of_stronglyMeasurable (brownianFamilyPast_le mV s) (adapt s).stronglyMeasurable (realBM.integrable_eval s)
  filter_upwards [cond,sub] with w zero eq
  change P[D | brownianFamilyPast V s] w = 0 at zero
  change P[D | brownianFamilyPast V s] w = P[V i t | brownianFamilyPast V s] w-P[V i s | brownianFamilyPast V s] w at eq
  rw [same,zero] at eq
  exact sub_eq_zero.mp eq.symm

theorem shifted_brownian_square_martingale {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → Space d} (bm : StandardBrownianMotion B P) (hd : 0<d) (x : Space d) :
    let V (i : Fin d) (t : ℝ≥0) (w : Ω) := B t w i
    let mV (i : Fin d) (t : ℝ≥0) : Measurable (V i t) := (EuclideanSpace.proj i).continuous.measurable.comp (bm.measurable t)
    Martingale (fun t w => ‖x+(Real.sqrt d)⁻¹ • B t w‖^2-(t:ℝ)) (brownianFamilyFiltration mV) P := by
  intro V mV
  have family := brownian_family_of_euclidean bm.gaussian bm.mean bm.covariance bm.continuous_paths
  let := bm.gaussian.isProbabilityMeasure
  let r := (Real.sqrt d)⁻¹
  let q (i : Fin d) (t : ℝ≥0) (w : Ω) := (x i+r*V i t w)^2-r^2*(t:ℝ)
  have each (i : Fin d) : Martingale (q i) (brownianFamilyFiltration mV) P := by
    have sum := ((martingale_const (brownianFamilyFiltration mV) P ((x i)^2)).add
      ((coordinate_martingale family mV i).smul (2*x i*r))).add
      ((brownian_family_coordinate_square_martingale family mV i).smul (r^2))
    convert sum using 1
    funext t w
    change (x i+r*V i t w)^2-r^2*(t:ℝ)=(x i)^2+(2*x i*r)*(V i t w)+r^2*((V i t w)^2-(t:ℝ))
    ring
  have sums (J : Finset (Fin d)) : Martingale (∑ i ∈ J, q i) (brownianFamilyFiltration mV) P := by
    induction J using Finset.induction_on with
    | empty => simpa using martingale_zero ℝ (brownianFamilyFiltration mV) P
    | @insert i J hi ih => rw [Finset.sum_insert hi]; exact (each i).add ih
  have dim : (d:ℝ)*r^2=1 := by
    dsimp only [r]; rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg d),mul_inv_cancel₀ (Nat.cast_pos.mpr hd).ne']
  convert sums Finset.univ using 1
  funext t w
  simp only [EuclideanSpace.real_norm_sq_eq,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Finset.sum_apply,q,
    Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,dim,one_mul,r,V]

end Capacity.Paper62
