import Paper62.BaseWindow

/-! Proposition 4.1, with relaxation at every landing of each eligible window. -/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Classical NNReal ENNReal
namespace Capacity.Paper62

private theorem base_window_length {A h : ℝ} (hA : 1 ≤ A) (hh : 0 < h) (hu : h ≤ 1/4) :
    ∀ᶠ d : ℕ in atTop, ∀ {R ε : ℝ}, Real.exp (2*A*d) ≤ R → ε ≤ 1/2 →
      (d:ℝ)^2 ≤ Real.exp (h*d) ∧ 4*Real.exp (h*d)*(⌈R^ε⌉₊:ℝ) ≤ R/d := by
  have dom := (isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) 1 (Real.one_lt_exp_iff.mpr (by norm_num : (0:ℝ)<1/2))).bound
    (by norm_num : (0:ℝ)<1/8)
  have square := (isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) 2 (Real.one_lt_exp_iff.mpr hh)).bound
    (by norm_num : (0:ℝ)<1)
  filter_upwards [dom,square,eventually_ge_atTop 1] with d dom square hd
  intro R ε hr hε
  have dp : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have Ap : 0 < A := by linarith
  have rp := (Real.exp_pos _).trans_le hr
  have r1 : 1 ≤ R := (Real.one_le_exp (by positivity)).trans hr
  have root1 : 1 ≤ Real.sqrt R := (Real.le_sqrt (by norm_num) rp.le).mpr (by simpa using r1)
  have pow : R^ε ≤ Real.sqrt R := by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le r1 hε
  have ceil : (⌈R^ε⌉₊:ℝ) ≤ 2*Real.sqrt R := by linarith [Nat.ceil_lt_add_one (Real.rpow_nonneg rp.le ε)]
  have sq : (d:ℝ)^2 ≤ Real.exp (h*d) := by
    rw [mul_comm h,Real.exp_nat_mul]
    simpa only [one_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (d:ℝ)^2),Real.norm_of_nonneg (by positivity : 0 ≤ Real.exp h^d)] using square
  have growth : 8*(d:ℝ) ≤ Real.exp ((1/2)*(d:ℝ)) := by
    rw [mul_comm (1/2:ℝ) (d:ℝ),Real.exp_nat_mul]
    simp only [pow_one,Real.norm_of_nonneg (Nat.cast_nonneg (α:=ℝ) d),Real.norm_of_nonneg (by positivity : 0 ≤ Real.exp (1/2)^d)] at dom
    linarith
  have root : Real.exp (A*d) ≤ Real.sqrt R := (Real.le_sqrt (Real.exp_pos _).le rp.le).mpr (by
    rw [← Real.exp_nat_mul]; convert hr using 2; push_cast; ring)
  have enough : 8*d*Real.exp (h*d) ≤ Real.sqrt R := calc
    _ ≤ Real.exp ((1/2)*d)*Real.exp (h*d) := mul_le_mul_of_nonneg_right growth (Real.exp_pos _).le
    _ ≤ Real.exp (A*d) := by rw [← Real.exp_add,Real.exp_le_exp]; nlinarith only [mul_le_mul_of_nonneg_right (show 1/2+h ≤ A by linarith) dp.le]
    _ ≤ _ := root
  refine ⟨sq,(le_div_iff₀ dp).mpr ?_⟩
  have a := mul_le_mul_of_nonneg_left ceil (show 0 ≤ 4*Real.exp (h*d)*(d:ℝ) by positivity)
  have b := mul_le_mul_of_nonneg_right enough (Real.sqrt_nonneg R)
  nlinarith only [a,b,Real.sq_sqrt rp.le]

/-- The stronger, all-landings form of base H2. A budget condition at every
prefix strictly before the window end includes a window ending at the spend
time and all finite windows when the spend time is infinite. -/
theorem relaxation_base.{u,v} :
    ∃ A₀ h₀ : ℝ, 1 ≤ A₀ ∧ 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ h α : ℝ, 0 < h → h ≤ 1/4 → 0 < α → 20*α < h₁ → 6*α < h/4 → ∀ᶠ d : ℕ in atTop,
      ∀ (o : Space d) {R : ℝ}, Real.exp (2*A₀*d) ≤ R → 100*R^2 ≤ baseHorizon α d →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → Measurable cfg → ∀ {E : Type v} [MeasurableSpace E]
      (π : ProtectedPolicy d (ball o (4*R)) E) (ν : Measure E) [IsProbabilityMeasure ν],
      (ν.prod μ) {z | ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/2 ∧ ∃ u : ℕ,
        let L := ⌈R^ε⌉₊
        let tr := π.queryTrace z.1 (cfg z.2)
        (tr u).center ∈ ball o R ∧
        (∀ k < u+L, protectedCount tr k (ball o R) < ⌈R^2*(Real.log R)^3⌉₊) ∧
        ¬ relaxedBaseWindow o R (Real.exp (h*d)) tr u L} ≤ ENNReal.ofReal (Real.exp (-(Real.log R)^2)) := by
  let C₀ := Real.log (108001*729)
  have pos : 0 ≤ C₀ := Real.log_nonneg (by norm_num)
  obtain ⟨A,h₀,hA,hp,cross⟩ := ProtectedPolicy.base_monitor_crossing_tail.{u,v} pos
  refine ⟨A,h₀,hA,hp,?_⟩
  intro h₁ hp₁ h₁max h α hh hu hα hαle agap
  filter_upwards [cross h₁ hp₁ h₁max h α hh (by linarith) hα hαle agap,base_window_length hA hh hu,
    eventually_ge_atTop 25] with d grids size hd
  intro o R hr hN
  obtain ⟨F,S,safe⟩ := grids o hr hN
  intro Ω _ μ cfg hp hc E _ π ν _
  have tail := safe hp hc π ν
  apply (measure_mono ?_).trans (tail.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith only [sq_nonneg (Real.log R)]))))
  rintro z ⟨ε,_,hε,u,start,budget,bad⟩
  by_contra good
  obtain ⟨slo,length⟩ := size hr hε
  let sb := Real.exp (A*d)
  have order : Real.exp (h*d) ≤ sb := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith : h ≤ A) (Nat.cast_nonneg d))
  have top := (F.range _ F.last).1
  apply bad (π.relaxed_window_of_monitor_bounds hd z.1 (cfg z.2) F S slo order top le_rfl u ⌈R^ε⌉₊ start length ?_)
  intro j hj p htest
  apply le_of_not_gt
  intro exceed
  exact good ⟨u+j,(π.queryTrace z.1 (cfg z.2) (u+j)).radius,(budget (u+j) (Nat.add_lt_add_left hj u)).le,
    ⟨(π.queryTrace z.1 (cfg z.2) (u+j)).radius.coe_nonneg,le_rfl⟩,p,htest,exceed.le⟩

end Capacity.Paper62
