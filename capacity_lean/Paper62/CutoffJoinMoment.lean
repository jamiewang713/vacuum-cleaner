import Paper62.CutoffJoinTail

/-! Summing the tail in (2.1) through the deterministic step cap gives an
absolute second moment in units of the unit-volume radius. -/

noncomputable section
open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal Classical Topology

namespace Capacity.Paper62

private theorem sum_odd_weights (m : ℕ) :
    ∑ j ∈ Finset.range m, (2*(j : ℝ)+1) = (m : ℝ)^2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ,ih,Nat.cast_succ]; ring

private theorem geometric_weighted_sum (m : ℕ) :
    ∑ j ∈ Finset.range m, (2*(j : ℝ)+1)*(1/2 : ℝ)^j ≤ 6 := by
  have he (n : ℕ) : ∑ j ∈ Finset.range n, (2*(j : ℝ)+1)*(1/2 : ℝ)^j +
      (4*(n : ℝ)+6)*(1/2 : ℝ)^n = 6 := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [Finset.sum_range_succ,Nat.cast_succ,pow_succ]; linarith only [ih]
  linarith only [he m,show 0 ≤ (4*(m : ℝ)+6)*(1/2 : ℝ)^m by positivity]

/-- A bounded variable with a geometric tail and a common exceptional
probability has a uniform L² norm when the cap squared times that exception
is at most one. The thresholds use strict inequalities, including at zero. -/
theorem capped_geometric_L2 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} {f : Ω → Space d} (hf : Measurable f) {r ε : ℝ} (hr : 0 < r) (m : ℕ)
    (hcap : ∀ w, ‖f w‖ ≤ r*m) (htail : ∀ j : ℕ, μ.real {w | r*j < ‖f w‖} ≤ (1/2 : ℝ)^j+2*ε)
    (hε : ε*(m : ℝ)^2 ≤ 1) : eLpNorm f 2 μ ≤ ENNReal.ofReal (3*r) := by
  let T (j : ℕ) := {w | r*j < ‖f w‖}
  let v (j : ℕ) := (T j).indicator (fun _ => 2*(j : ℝ)+1)
  have hT (j : ℕ) : MeasurableSet (T j) := measurableSet_lt measurable_const hf.norm
  have hv (j : ℕ) : Integrable (v j) μ := (integrable_const _).indicator (hT j)
  have hpos (j : ℕ) (w : Ω) : 0 ≤ v j w := indicator_nonneg (fun _ _ => by positivity) _
  have hpoint (w : Ω) : ‖f w‖^2 ≤ r^2 * ∑ j ∈ Finset.range m, v j w := by
    let l := ⌈‖f w‖ / r⌉₊
    have hlm : l ≤ m := Nat.ceil_le.mpr ((div_le_iff₀ hr).mpr (by simpa only [mul_comm] using hcap w))
    have hl : ‖f w‖ ≤ r*l := by
      have h := (div_le_iff₀ hr).mp (Nat.le_ceil (‖f w‖/r))
      simpa only [mul_comm] using h
    have he (j : ℕ) (hj : j ∈ Finset.range l) : v j w = 2*(j : ℝ)+1 := by
      apply indicator_of_mem
      have h := (lt_div_iff₀ hr).mp (Nat.lt_ceil.mp (Finset.mem_range.mp hj : j < l))
      simpa only [T,mem_ofPred_eq,mul_comm] using h
    have hsum : (l : ℝ)^2 ≤ ∑ j ∈ Finset.range m, v j w := by
      rw [← sum_odd_weights]
      apply (Finset.sum_congr rfl (fun j hj => (he j hj).symm)).le.trans
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hlm) (fun j _ _ => hpos j w)
    exact (pow_le_pow_left₀ (norm_nonneg _) hl 2).trans (by rw [mul_pow]; gcongr)
  have hLp : MemLp f 2 μ := MemLp.of_bound hf.aestronglyMeasurable _ (ae_of_all _ hcap)
  have hInt : Integrable (fun w => ‖f w‖^2) μ := by
    simpa using hLp.integrable_norm_rpow (by norm_num) (by norm_num)
  have hsum : ∑ j ∈ Finset.range m, (∫ w, v j w ∂μ) ≤ 8 := by
    calc
      _ ≤ ∑ j ∈ Finset.range m, (2*(j : ℝ)+1)*((1/2 : ℝ)^j+2*ε) := by
        apply Finset.sum_le_sum
        intro j _
        simp only [v, integral_indicator_const _ (hT j),smul_eq_mul]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (htail j) (by positivity)
      _ = (∑ j ∈ Finset.range m, (2*(j : ℝ)+1)*(1/2 : ℝ)^j) + (m : ℝ)^2*(2*ε) := by
        simp_rw [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,sum_odd_weights]
      _ ≤ 8 := by linarith only [geometric_weighted_sum m,hε]
  have hms := integral_mono hInt ((integrable_finsetSum _ (fun j _ => hv j)).const_mul (r^2)) hpoint
  rw [integral_const_mul,integral_finsetSum _ (fun j _ => hv j)] at hms
  rw [hLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  norm_num only [ENNReal.toReal_ofNat,Real.rpow_two,← one_div,← Real.sqrt_eq_rpow]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  have := mul_le_mul_of_nonneg_left hsum (show 0 ≤ r^2 by positivity)
  linarith only [hms,this,sq_nonneg r]

private theorem occupation_error_times_length_sq {m N : ℕ} (hm : m ≤ N) (hN : 1 ≤ N) :
    Real.exp (-2*Real.log (4*N)^8) * (m : ℝ)^2 ≤ 1 := by
  have hN₀ : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hL : 1 ≤ Real.log (4*N) := (Real.le_log_iff_exp_le (by positivity)).mpr
    (by
      have h : (1 : ℝ) ≤ N := by exact_mod_cast hN
      linarith only [Real.exp_one_lt_three,h])
  have hl : Real.log (N : ℝ) ≤ Real.log (4*N)^8 := by
    apply (Real.log_le_log hN₀ (show (N : ℝ) ≤ 4*N by linarith)).trans
    simpa only [pow_one] using pow_le_pow_right₀ hL (by decide : 1 ≤ 8)
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg m) (Nat.cast_le.mpr hm) 2)
    (Real.exp_pos _).le).trans
  rw [show (N : ℝ)^2 = Real.exp (2*Real.log (N : ℝ)) by
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log hN₀],← Real.exp_add,← Real.exp_zero]
  apply Real.exp_le_exp.mpr
  linarith

/-- Equation (2.1). The normalized cutoff join has L² norm at most seven,
together with the geometric tail on the same innovation coupling. -/
theorem cutoff_join_estimate.{u} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α : ℝ, 0 < α → 20*α < h₁ → ∀ᶠ d : ℕ in atTop, ∀ hd : 0 < d,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {config : Ω → Configuration d}, UnitPoissonCountLaw μ config → Measurable config →
      ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ 2*Real.exp (Real.exp (α*d)) → ∀ n ≤ N,
      let a := unitVolumeRadius d
      let Y := sampledCutoffRun a config
      let π := cutoffInnovationLaw hd μ
      (∀ j, d^100 ≤ j → j < n → π {w | ‖(Y (0,∅) w j).1‖ ≤ a*(j : ℝ)^(1/4 : ℝ)} ≤
        ENNReal.ofReal (((j : ℝ)^10)⁻¹)) →
      ∀ start b l : ℕ, b+l ≤ n →
      (∀ k : ℕ, π {w | 2*(1.05*a)*k < ‖cutoffJoin a config start b l w‖} ≤
        (1/2 : ℝ≥0∞)^k + 2*ENNReal.ofReal (Real.exp (-2*(Real.log (4*N))^8))) ∧
      eLpNorm (cutoffJoin a config start b l) 2 π ≤ ENNReal.ofReal (7*a) := by
  obtain ⟨h₀,hpos,htails⟩ := cutoff_join_tail.{u}
  refine ⟨h₀,hpos,?_⟩
  intro h₁ hpos₁ hh α hα hαh
  filter_upwards [htails h₁ hpos₁ hh α hα hαh] with d htail
  intro hd Ω _ μ _ config hp hc N hN hmax n hn a Y π hret start b l hlen
  have h := htail hd hp hc N hN hmax n hn hret start b l hlen
  refine ⟨h,?_⟩
  let ε := Real.exp (-2*(Real.log (4*N))^8)
  have ha : 0 < a := unitVolumeRadius_pos d
  let := uniformDirection_probability hd
  let : IsProbabilityMeasure π := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi
    (fun _ : ℕ => μ.prod (uniformDirection d))))
  have hreal (j : ℕ) : π.real {w | 2*(1.05*a)*j < ‖cutoffJoin a config start b l w‖} ≤
      (1/2 : ℝ)^j+2*ε := by
    have hh := ENNReal.toReal_mono (show (1/2 : ℝ≥0∞)^j + 2*ENNReal.ofReal ε ≠ ∞ by finiteness) (h j)
    rw [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_pow,ENNReal.toReal_div,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le] at hh
    simpa only [Measure.real,ENNReal.toReal_one,ENNReal.toReal_ofNat] using hh
  exact (capped_geometric_L2 (cutoffJoin_measurable a hc start b l) (by positivity) (b+l)
    (cutoffJoin_le_length ha.le config start b l) hreal (occupation_error_times_length_sq (hlen.trans hn) hN)).trans
      (ENNReal.ofReal_le_ofReal (by linarith))

end Capacity.Paper62
