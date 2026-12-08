import Paper62.EntranceNormalTube
import Paper62.RouteFluctuations

/-! The dimension-uniform inward Brownian trial on page 24. Its spatial
and late-time clearances hold throughout the continuous time interval. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical NNReal ENNReal
namespace Capacity.Paper62

theorem parent_brownian_inward.{u} :
    ∃ p : ℝ, 0<p ∧ p≤1 ∧ ∀ᶠ d : ℕ in atTop,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → Space d},
      StandardBrownianMotion B P → (∀ w, Continuous (fun t => B t w)) →
      ∀ {σ R : ℝ}, σ∈Icc 0.1 0.4 → 0<R → ∀ (z : Space d), ‖z‖≤R+2*(R/d) →
      ∀ T : ℝ≥0, (T:ℝ)∈Icc ((R/d)^2) (4*(R/d)^2) →
      p≤P.real {w | (∀ t≤T, ‖σ • B t w‖≤R/4) ∧
        ∀ t≤T, 0.4*(T:ℝ)≤t → ‖z+σ • B t w‖≤R-R/d} := by
  obtain ⟨q,qp,tube⟩ := entrance_normal_tube.{u} (κ:=1) (M:=10000) (by norm_num) (by norm_num)
  let p := min (q/2) 1
  have pp : 0<p := lt_min (by positivity) zero_lt_one
  let E := |Real.log p|
  have Ep : 0≤E := abs_nonneg _
  have pay : Real.exp (-E)≤p := (Real.le_log_iff_exp_le pp).mp (neg_abs_le _)
  refine ⟨p,pp,min_le_right ..,?_⟩
  filter_upwards [eventually_ge_atTop 100000,tendsto_natCast_atTop_atTop.eventually_ge_atTop E] with d hd dim
  intro Ω _ P B hB cont σ R band Rp z start T time
  let := hB.gaussian.isProbabilityMeasure
  have dr : (100000:ℝ)≤d := by exact_mod_cast hd
  have dp : 0<(d:ℝ) := by linarith only [dr]
  let x := R/d
  have xp : 0<x := div_pos Rp dp
  have dx : (d:ℝ)*x=R := by dsimp only [x]; field_simp
  have Tp : 0<T := (sq_pos_of_pos xp).trans_le time.1
  have roots : x≤Real.sqrt T ∧ Real.sqrt T≤2*x := by
    exact ⟨(Real.le_sqrt xp.le T.coe_nonneg).mpr time.1,(Real.sqrt_le_iff).mpr ⟨by positivity,by nlinarith only [time.2]⟩⟩
  obtain ⟨e,unit,axis⟩ : ∃ e : Space d, ‖e‖=1 ∧ z=‖z‖ • e := by
    by_cases zero : z=0
    · exact ⟨EuclideanSpace.single ⟨0,by omega⟩ 1,by simp,by simp [zero]⟩
    · exact ⟨‖z‖⁻¹ • z,norm_smul_inv_norm zero,by rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr zero),one_smul]⟩
  let X (t : ℝ≥0) (w : Ω) := inner ℝ e (B t w)
  have mX t : Measurable (X t) := (continuous_const.inner continuous_id : Continuous (fun v : Space d => inner ℝ e v)).measurable.comp (hB.measurable t)
  have cX w : Continuous fun t => X t w := continuous_const.inner (cont w)
  have gain := tube (entrance_normal_brownian (by omega) hB unit) mX cX T Tp band (-10000*x)
    (by rw [abs_of_nonpos (by linarith only [xp] : -10000*x≤0)]; linarith only [roots.1])
  let cap := 32*Real.sqrt d*x
  have cp : 0<cap := by dsimp only [cap]; positivity
  have sq : cap^2=1024*(d:ℝ)*x^2 := by dsimp only [cap]; rw [mul_pow,mul_pow,Real.sq_sqrt dp.le]; ring
  have budget : 32*(T:ℝ)*(E+4*d)≤cap^2 := by
    rw [sq]
    nlinarith only [mul_le_mul time.2 (show E+4*(d:ℝ)≤5*d by linarith only [dim]) (by positivity) (by positivity),
      mul_nonneg dp.le (sq_nonneg x)]
  have root := (Real.le_sqrt (by norm_num : (0:ℝ)≤128) dp.le).mpr (by linarith only [dr])
  have small : cap≤R/4 := by
    have bound := mul_le_mul_of_nonneg_right root (Real.sqrt_nonneg (d:ℝ))
    rw [← pow_two,Real.sq_sqrt dp.le] at bound
    change 32*Real.sqrt (d:ℝ)*x≤R/4
    nlinarith only [dx,mul_le_mul_of_nonneg_right bound xp.le]
  have xr : x≤R/4 := by nlinarith only [dx,mul_le_mul_of_nonneg_right dr xp.le,xp]
  let F := {w | ∃ t≤T, cap<‖σ • B t w‖}
  let A := {w | (∀ t≤T, ‖σ • B t w‖≤R/4) ∧ ∀ t≤T, 0.4*(T:ℝ)≤t → ‖z+σ • B t w‖≤R-x}
  have bad : P.real F≤p := by
    apply (ENNReal.toReal_mono ENNReal.ofReal_ne_top (route_scaled_maximum_bound (by omega) hB cont Tp cp Ep
      (σ:=σ) ⟨by linarith only [band.1],by linarith only [band.2]⟩ budget)).trans
    rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have inc : {w | ∀ t≤T, |σ*X t w-((t:ℝ)/T)*(-10000*x)|<1*Real.sqrt T}⊆A ∪ F := by
    intro w line
    by_cases far : w∈F
    · exact Or.inr far
    have motion t (ht : t≤T) : ‖σ • B t w‖≤cap := le_of_not_gt fun h => far ⟨t,ht,h⟩
    refine Or.inl ⟨fun t ht => (motion t ht).trans small,?_⟩
    intro t ht late
    let y := σ • B t w
    have short : ‖y‖≤R/4 := (motion t ht).trans small
    by_cases deep : ‖z‖≤R/2
    · exact (norm_add_le z y).trans (by linarith only [deep,short,xr])
    have frac : 0.4≤(t:ℝ)/T := (le_div_iff₀ (show 0<(T:ℝ) from Tp)).mpr late
    have inward : inner ℝ e y≤ -3000*x := by
      rw [show inner ℝ e y=σ*X t w from real_inner_smul_right ..]
      nlinarith only [(abs_lt.mp (line t ht)).2,roots.2,mul_le_mul_of_nonneg_right frac xp.le,xp]
    have dot : inner ℝ z y=‖z‖*inner ℝ e y := by conv_lhs => rw [axis,real_inner_smul_left]
    have yy := pow_le_pow_left₀ (norm_nonneg y) (motion t ht) 2
    rw [sq] at yy
    change ‖z‖≤R+2*x at start
    apply (sq_le_sq₀ (norm_nonneg _) (by linarith only [xr,Rp] : 0≤R-x)).mp
    rw [norm_add_sq_real,dot]
    nlinarith only [pow_le_pow_left₀ (norm_nonneg z) start 2,yy,
      mul_le_mul_of_nonneg_left inward (norm_nonneg z),
      mul_le_mul_of_nonneg_right (le_of_not_ge deep) xp.le,
      mul_le_mul_of_nonneg_right xr xp.le,congrArg (fun v : ℝ => v*x) dx,mul_nonneg Rp.le xp.le]
  have total := gain.trans ((measureReal_mono (μ:=P) inc (measure_ne_top P _)).trans (measureReal_union_le A F))
  change p≤P.real A
  linarith only [total,bad,(min_le_left (q/2) 1 : p≤q/2)]

end Capacity.Paper62

