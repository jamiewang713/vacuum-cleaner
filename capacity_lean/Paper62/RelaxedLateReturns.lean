import Paper62.RelaxedFarHit
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Summing the later-lag failures in the restart argument on page 17. -/
noncomputable section
open MeasureTheory Metric Set Filter
open scoped ENNReal Classical
namespace Capacity.Paper62

private theorem relaxed_angular_cost {d j : ℕ} (hd : 100 ≤ d) (hj : d^100 ≤ j)
    {h : ℝ} (hh : h ≤ 1) :
    (Real.sqrt d)^d*(4*Real.exp (h*d))^6*2^(d-1)/(j:ℝ)^(((d:ℝ)-7)/4) ≤ ((j:ℝ)^4)⁻¹ := by
  have dr : (100:ℝ) ≤ d := by exact_mod_cast hd
  have dp : (0:ℝ) < d := by linarith
  have range : (d:ℝ)^100 ≤ j := by exact_mod_cast hj
  have jp := (pow_pos dp 100).trans_le range
  have logs := Real.log_le_log (pow_pos dp 100) range
  rw [Real.log_pow] at logs
  have ld : 1 ≤ Real.log (d:ℝ) := (Real.le_log_iff_exp_le dp).mpr (by linarith [Real.exp_one_lt_d9])
  have l4 : Real.log 4 ≤ 4 := (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)).trans (by norm_num)
  have l2 := Real.log_two_lt_d9.le
  have q : 0 ≤ ((d:ℝ)-23)/4 := by linarith
  have logd := mul_nonneg (show 0 ≤ (d:ℝ)-100 by linarith) (show 0 ≤ Real.log (d:ℝ)-1 by linarith)
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow,Real.log_sqrt dp.le,
    Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp,Real.log_rpow jp,Real.log_inv,Real.log_pow]
  push_cast [Nat.cast_sub (by omega : 1 ≤ d)]
  nlinarith only [mul_le_mul_of_nonneg_left logs q,ld,dr,l4,logd,
    mul_le_mul_of_nonneg_right hh dp.le,mul_le_mul_of_nonneg_left l2 (show 0 ≤ (d:ℝ)-1 by linarith)]

/-- For every prescribed error allowance, the total later-lag probability is below
that allowance in sufficiently high dimension, uniformly over the horizon. -/
theorem covered_late_returns.{u} {η : ℝ} (hη : 0 < η) : ∀ᶠ d : ℕ in atTop,
    ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d},
    UnitPoissonCountLaw μ cfg → ∀ (F : Set (Space d)), MeasurableSet F → ∀ (w : Space d) {h : ℝ}, 0 ≤ h → h ≤ 1 →
    (∀ u : ℝ, 1≤u → ∃ S : Finset (Space d), F ∩ ball w u ⊆ ⋃ z∈S, ball z 1 ∧
      (S.card:ℝ)≤(Real.sqrt d)^d*(max (Real.exp (h*d)) (u+2))^6) →
    ∀ M : ℕ, (∀ j ∈ Finset.Ioc (d^100) M, poissonGreedyLaw μ cfg 0 {Y | ‖Y j‖ ≤ (j:ℝ)^(1/4:ℝ)} ≤
      ENNReal.ofReal (((j:ℝ)^10)⁻¹)) →
    poissonGreedyLaw μ cfg w {Y | ∃ j ∈ Finset.Ioc (d^100) M, Y j ∈ F} ≤
      ENNReal.ofReal η := by
  let T := ∑' j : ℕ, ((j:ℝ)^2)⁻¹
  have lim : Tendsto (fun d : ℕ => (2*T)*((d:ℝ)^2)⁻¹) atTop (nhds 0) := by
    simpa using (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ)))).const_mul (2*T)
  filter_upwards [lim.eventually_lt_const hη,eventually_ge_atTop 100] with d tail hd
  intro Ω _ μ cfg hp F mF w h hpos hmax cover M h₁
  let J := Finset.Ioc (d^100) M
  let cost (j : ℕ) := (2*((d:ℝ)^2)⁻¹)*((j:ℝ)^2)⁻¹
  have each (j : ℕ) (hj : j ∈ J) : poissonGreedyLaw μ cfg w {Y | Y j ∈ F} ≤ ENNReal.ofReal (cost j) := by
    have cut := (Finset.mem_Ioc.mp hj).1.le
    have d1 : 1 ≤ d := by omega
    have dj : d ≤ j := (by simpa only [pow_one] using (pow_le_pow_right₀ d1 (by norm_num : 1 ≤ 100)) : d ≤ d^100).trans cut
    have dpos : (0:ℝ) < d := by exact_mod_cast d1
    have jp : 1 ≤ (j:ℝ) := by exact_mod_cast d1.trans dj
    have bnd := covered_late_hit_of_h1 (by omega : 7 ≤ d) hp F mF w
      (Real.one_le_exp (mul_nonneg hpos dpos.le)) cover (d1.trans dj) (h₁ j hj)
    rw [transitionLaw_apply _ _ _ mF] at bnd
    apply bnd.trans (ENNReal.ofReal_le_ofReal ?_)
    have near := inv_anti₀ (by positivity : 0 < (j:ℝ)^4) (pow_le_pow_right₀ jp (by norm_num : 4 ≤ 10))
    have far := relaxed_angular_cost hd cut hmax
    have inv := inv_anti₀ (sq_pos_of_pos dpos) (pow_le_pow_left₀ dpos.le (Nat.cast_le.mpr dj) 2)
    have prod := mul_le_mul_of_nonneg_right inv (by positivity : 0 ≤ ((j:ℝ)^2)⁻¹)
    rw [← mul_inv,← pow_add] at prod
    dsimp [cost]
    linarith only [near,far,prod]
  have sum : (∑ j ∈ J, cost j) ≤ η := by
    simp only [cost,← Finset.mul_sum]
    have bnd := (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).sum_le_tsum J (fun _ _ => by positivity)
    exact (mul_le_mul_of_nonneg_left bnd (by positivity : 0 ≤ 2*((d:ℝ)^2)⁻¹)).trans
      (by change 2*((d:ℝ)^2)⁻¹*T ≤ η; linarith only [tail])
  have sub : {Y : Path d | ∃ j ∈ J, Y j ∈ F} ⊆ ⋃ j ∈ J, {Y | Y j ∈ F} := by
    rintro Y ⟨j,hj,hit⟩
    exact mem_iUnion₂.mpr ⟨j,hj,hit⟩
  apply (measure_mono sub).trans ((measure_biUnion_finset_le ..).trans ((Finset.sum_le_sum each).trans ?_))
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => by dsimp [cost]; positivity)]
  exact ENNReal.ofReal_le_ofReal sum

theorem relaxed_late_returns.{u} {η : ℝ} (hη : 0 < η) : ∀ᶠ d : ℕ in atTop,
    ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d},
    UnitPoissonCountLaw μ cfg → ∀ (W : Path d) (n : ℕ) (w : Space d) {h : ℝ}, 0 ≤ h → h ≤ 1 →
    (∀ s, Real.exp (h*d) ≤ s → protectedMass univ (freeQuery W) n (ball w s) ≤ ENNReal.ofReal (s^6)) →
    ∀ M : ℕ, (∀ j ∈ Finset.Ioc (d^100) M, poissonGreedyLaw μ cfg 0 {Y | ‖Y j‖ ≤ (j:ℝ)^(1/4:ℝ)} ≤
      ENNReal.ofReal (((j:ℝ)^10)⁻¹)) →
    poissonGreedyLaw μ cfg w {Y | ∃ j ∈ Finset.Ioc (d^100) M, Y j ∈ protectedHistory univ (freeQuery W) n} ≤
      ENNReal.ofReal η := by
  filter_upwards [covered_late_returns.{u} hη,eventually_ge_atTop 1] with d run hd
  intro Ω _ μ cfg hp W n w h hpos hmax relaxed M prior
  have mF : MeasurableSet (protectedHistory univ (freeQuery W) n) := by
    rw [← completedSweep_eq_protectedHistory]; exact (isClosed_completedSweep ..).measurableSet
  exact run hp _ mF w hpos hmax (fun u _ => relaxed_history_unit_cover hd W n w relaxed u) M prior

end Capacity.Paper62
