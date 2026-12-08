import Paper62.SlabDiffusion
import Paper62.FreshLeafSum
import Paper62.RouteComparison

/-! Uniform control of the one true initial prefix used on p. 19. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace Capacity.Paper62

private theorem test_prefix_budget {d n : ℕ} (hd : 0 < d) (np : 0 < n) (size : (d:ℝ) ≤ Real.log n) :
    let x := Real.log n
    let q := 2*⌈(n:ℝ)^(0.1:ℝ)⌉₊
    0 < q ∧ 2*(n:ℝ)^(0.1:ℝ) ≤ q ∧
      2*unitVolumeRadius d*(q:ℝ)^2+Real.sqrt d*(Real.exp 1*(64*Real.sqrt (q*(4*x^2)))) ≤ 10^8*(n:ℝ)^(0.46:ℝ) ∧
      Real.exp (-((1-Real.log 2)*q)) ≤ Real.exp (-x^2/3200000) := by
  intro x q
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have x1 : 1 ≤ x := d1.trans size
  have xp : 0 ≤ x := by linarith
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast np
  let f (c : ℝ) := (n:ℝ)^c
  have mul (v w : ℝ) : f v*f w = f (v+w) := (Real.rpow_add (Nat.cast_pos.mpr np) _ _).symm
  have inc {c c' : ℝ} (h : c ≤ c') : f c ≤ f c' := Real.rpow_le_rpow_of_exponent_le n1 h
  have fpos (c) : 0 ≤ f c := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have f1 : 1 ≤ f 0.1 := Real.one_le_rpow n1 (by norm_num)
  have repr : f 0.1 = Real.exp (0.1*x) := by dsimp [f,x]; rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr np),mul_comm]
  have qlo : 2*f 0.1 ≤ q := by dsimp [q]; push_cast; exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num)
  have qhi : (q:ℝ) ≤ 4*f 0.1 := by
    change ((2*⌈f 0.1⌉₊:ℕ):ℝ) ≤ _
    push_cast; linarith only [Nat.ceil_lt_add_one (fpos 0.1),f1]
  have qp : 0 < q := by exact_mod_cast (show (0:ℝ) < q by linarith only [qlo,f1])
  have ad := normalized_ball_radius_upper hd (unitVolumeRadius_pos d) (volume_ball_unitVolumeRadius hd 0)
  have rad : unitVolumeRadius d ≤ x := by
    nlinarith only [ad,size,d1,Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) d),sq_nonneg (Real.sqrt d-1)]
  have dx : Real.sqrt d ≤ x := (Real.sqrt_le_self_iff.mpr (Or.inr d1)).trans size
  have qr : Real.sqrt q ≤ q := Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast qp))
  have root : Real.sqrt (q*(4*x^2)) ≤ 4*f 0.1*(2*x) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg q),show 4*x^2=(2*x)^2 by ring,Real.sqrt_sq (by positivity)]
    exact mul_le_mul_of_nonneg_right (qr.trans qhi) (by positivity)
  have series := Real.pow_div_factorial_le_exp (0.1*x) (by positivity) 2
  norm_num at series
  rw [show (1/10:ℝ)=0.1 by norm_num,← repr] at series
  have ex : x ≤ 200*f 0.1 := by nlinarith only [series,x1,sq_nonneg (x-1)]
  have ex₂ : x^2 ≤ 200*f 0.1 := by nlinarith only [series]
  have qsq := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) q) qhi 2
  have fprod : f 0.1*(f 0.1)^2 ≤ f 0.46 := by rw [sq,mul,mul]; apply inc; norm_num
  have fprod' : f 0.1*f 0.1 ≤ f 0.46 := by rw [mul]; apply inc; norm_num
  refine ⟨qp,qlo,?_,?_⟩
  · have one := mul_le_mul (mul_le_mul_of_nonneg_left rad (by norm_num : (0:ℝ)≤2)) qsq (sq_nonneg _) (by positivity)
    have two := mul_le_mul dx (mul_le_mul (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3)
      (mul_le_mul_of_nonneg_left root (by norm_num : (0:ℝ)≤64)) (by positivity) (by norm_num)) (by positivity) xp
    change _ ≤ 10^8*f 0.46
    nlinarith only [one,two,mul_le_mul_of_nonneg_right ex (sq_nonneg (f 0.1)),mul_le_mul_of_nonneg_right ex₂ (fpos 0.1),
      fprod,fprod',fpos 0.46]
  · apply Real.exp_le_exp.mpr
    nlinarith only [qlo,series,mul_le_mul_of_nonneg_right (show Real.log 2 ≤ 0.9 by linarith [Real.log_two_lt_d9]) (Nat.cast_nonneg (α:=ℝ) q)]

theorem capacity_test_early_prefix {d n : ℕ} (hd : 0 < d) (np : 0 < n) (size : (d:ℝ) ≤ Real.log n)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {cfg : Ω → Configuration d}
    (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg) {Q : Measure ((ℕ → Ω) × BrownianTrajectory d)}
    (walk : HasLaw Prod.fst (Measure.infinitePi (fun _ : ℕ => μ)) Q)
    (br : StandardBrownianMotion (fun t w => w.2 t) Q) {σ : ℝ} (range : σ ∈ Icc 0.1 0.4) :
    let q := 2*⌈(n:ℝ)^(0.1:ℝ)⌉₊
    Q {w | ∃ j ≤ q, 10^8*(n:ℝ)^(0.46:ℝ) < ‖intervalEndpoint cfg 0 j w.1-σ • w.2 j‖} ≤
      ENNReal.ofReal (2*Real.exp (-(Real.log n)^2/3200000)) := by
  intro q
  let x := Real.log n
  have x1 : 1 ≤ x := (show (1:ℝ) ≤ d by exact_mod_cast hd).trans size
  have dp := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd : 0 < (d:ℝ))
  obtain ⟨qp,_,budget,rare⟩ := test_prefix_budget hd np size
  let W := {w | ∃ j ≤ q, 2*unitVolumeRadius d*(q:ℝ)^2 < ‖intervalEndpoint cfg 0 j w‖}
  have first : Q (Prod.fst ⁻¹' W) ≤ ENNReal.ofReal (Real.exp (-((1-Real.log 2)*q))) :=
    (Measure.le_map_apply walk.aemeasurable _).trans (by rw [walk.map_eq]; exact fresh_leaf_excursion hp hc hd 0 q qp)
  have second := brownian_slab_max_tail (F:=Prod.snd) br hd qp (p:=4*x^2) (by nlinarith only [x1,sq_nonneg (x-1)])
  apply (measure_mono ?_).trans ((measure_union_le ..).trans ((add_le_add first second).trans ?_))
  · rintro w ⟨j,hj,bad⟩
    by_contra miss
    have h₁ : ‖intervalEndpoint cfg 0 j w.1‖ ≤ 2*unitVolumeRadius d*(q:ℝ)^2 := le_of_not_gt fun h => miss (Or.inl ⟨j,hj,h⟩)
    have h₂ : ‖(Real.sqrt d)⁻¹ • w.2 j‖ ≤ Real.exp 1*(64*Real.sqrt (q*(4*x^2))) := le_of_not_gt fun h => miss (Or.inr ⟨j,hj,h⟩)
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr dp.le),mul_comm,← div_eq_mul_inv,div_le_iff₀ dp] at h₂
    have s : ‖σ • w.2 j‖ ≤ ‖w.2 j‖ := by
      rw [norm_smul,Real.norm_of_nonneg (by linarith only [range.1])]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith only [range.2])
    have sum := norm_sub_le (intervalEndpoint cfg 0 j w.1) (σ • w.2 j)
    change 2*unitVolumeRadius d*(q:ℝ)^2 + Real.sqrt d*(Real.exp 1*(64*Real.sqrt (q*(4*x^2)))) ≤ _ at budget
    linarith only [bad,budget,h₁,h₂,s,sum]
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have e := Real.exp_le_exp.mpr (show -(4*x^2) ≤ -x^2/3200000 by nlinarith only [sq_nonneg x])
    change Real.exp (-((1-Real.log 2)*q))+_ ≤ 2*Real.exp (-x^2/3200000)
    change Real.exp (-((1-Real.log 2)*q)) ≤ Real.exp (-x^2/3200000) at rare
    linarith only [rare,e]

end Capacity.Paper62
