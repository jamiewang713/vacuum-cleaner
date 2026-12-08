import Paper62.CutoffPartition
import Paper62.BalancedBlocks

/-! Small balls for the cutoff walk through the dyadic base horizon. -/

noncomputable section
open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal Classical Topology Function

namespace Capacity.Paper62

/-- Equation (2.5) under the strictly shorter-time return hypothesis. Space
is scaled by the unit-volume radius. Both numerical prefactors are absolute. -/
theorem cutoff_smallBall.{u} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α : ℝ, 0 < α → 20*α < h₁ → ∀ᶠ d : ℕ in atTop, ∀ hd : 0 < d,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {config : Ω → Configuration d}, UnitPoissonCountLaw μ config → Measurable config →
      ∀ n : ℕ, 1 ≤ n → n ≤ baseHorizon α d →
      let a := unitVolumeRadius d
      let Y := sampledCutoffRun a config
      let π := cutoffInnovationLaw hd μ
      (∀ j, d^100 ≤ j → j < n → π {w | ‖(Y (0,∅) w j).1‖ ≤ a*(j : ℝ)^(1/4 : ℝ)} ≤
        ENNReal.ofReal (((j : ℝ)^10)⁻¹)) →
      let k := ⌈32768*(d : ℝ)*Real.log (2*n)⌉₊
      2*k ≤ n → ∀ s : ℝ, 0 ≤ s → ∀ x : Space d,
      π {w | (Y (0,∅) w n).1 ∈ ball x (a*s)} ≤
        ENNReal.ofReal (2*((2*(n : ℝ))^(2*d))⁻¹ +
          (96*Real.sqrt k*(s+k^2)/Real.sqrt n)^d) := by
  obtain ⟨h₀,hpos,hpartition⟩ := cutoff_partition_smallBall.{u}
  refine ⟨h₀,hpos,?_⟩
  intro h₁ hpos₁ hsmall α hα hαh
  have hb := Real.one_lt_exp_iff.mpr hα
  filter_upwards [hpartition h₁ hpos₁ hsmall α hα hαh, eventually_ge_atTop 4,
    (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 1 hb).bound (by norm_num : (0 : ℝ) < 1)]
    with d hpartition hd₄ hdexp
  intro hd Ω _ μ _ config hp hc n hn hnN a Y π hret k hkn s hs x
  let N := baseHorizon α d
  have hN := baseHorizon_spec α d
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd₄
  have hL : 0 < Real.log (2*n) := Real.log_pos (by linarith)
  have hk₀ : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have hk := Nat.le_ceil (32768*(d : ℝ)*Real.log (2*n))
  have hwidth : 1 ≤ n/k := (Nat.le_div_iff_mul_le hk₀).mpr (by omega)
  obtain ⟨t,ht,hzero,hend,hgap⟩ := exists_balanced_cuts (n := n) hk₀
  obtain ⟨G,hG,hcard⟩ := exists_four_block_groups k
  have ha : 0 < a := unitVolumeRadius_pos d
  have H := hpartition hd hp hc N (hn.trans hnN) hN.2 n hnN hret k (n/k) hwidth t ht hzero hend
    (fun i _ => (hgap i).1) G hG (a*s) (mul_nonneg ha.le hs) x
  simp only [hcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at H
  have hH : (d : ℝ) ≤ Real.log (4*N) := by
    have hlarge : (d : ℝ) ≤ Real.exp (α*d) := by
      rw [mul_comm, Real.exp_nat_mul]
      simpa [Real.norm_of_nonneg, Real.exp_pos α |>.le] using hdexp
    apply hlarge.trans
    rw [Real.le_log_iff_exp_le (by have : 1 ≤ N := hn.trans hnN; positivity)]
    have hh : Real.exp (Real.exp (α*d)) < N := hN.1.1.2
    linarith
  have hfail := balanced_block_failures hd₄ hn hnN (by omega : k ≤ n) hk hH
  have hrad := pow_le_pow_left₀ (by positivity)
    (balanced_block_radius hk₀ hkn ha hs) d
  apply H.trans
  apply (ENNReal.toReal_le_toReal (by finiteness) ENNReal.ofReal_ne_top).mp
  simp (disch := first | positivity | finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_ofReal]
  exact add_le_add hfail hrad

end Capacity.Paper62
