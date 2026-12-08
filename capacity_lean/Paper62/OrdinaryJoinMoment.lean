import Paper62.OrdinaryJoinTail
import Paper62.GeometricMoment

/-! The split-moment clause of Proposition 2.1(2). -/

noncomputable section
open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal Classical Topology

namespace Capacity.Paper62

theorem intervalEndpoint_Lp {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {config : Ω → Configuration d} (hp : UnitPoissonCountLaw μ config)
    (hc : Measurable config) (hd : 0 < d) (s n N : ℕ) (hn : n ≤ N) {q : ℝ} (hq : 2 ≤ q) :
    eLpNorm (intervalEndpoint config s n) (ENNReal.ofReal q) (Measure.infinitePi (fun _ : ℕ => μ)) ≤
      ENNReal.ofReal (8*N*unitVolumeRadius d*((N : ℝ)+q)^((d : ℝ)⁻¹)) := by
  let ν := poissonGreedyLaw μ config 0
  have hW := measurable_intervalPath hc s
  have hmap := intervalPath_law hp hc hd s
  have he : eLpNorm (intervalEndpoint config s n) (ENNReal.ofReal q) (Measure.infinitePi (fun _ : ℕ => μ)) =
      eLpNorm (fun v : Path d => v n) (ENNReal.ofReal q) ν := by
    change eLpNorm ((fun v : Path d => v n) ∘ (intervalPath config s)) _ _ = _
    rw [← eLpNorm_map_measure (measurable_pi_apply n).aestronglyMeasurable hW.aemeasurable,hmap]
  rw [he]
  apply (eLpNorm_mono_ae_real ?_).trans (maximal_displacement_Lp hp hd 0 N hq)
  filter_upwards [hp.greedyLaw_starts_ae (0 : Space d)] with v hv
  have h := Finset.le_sup' (fun k => dist (v k) (v 0)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  change ‖v n‖ ≤ (Finset.range (N+1)).sup' _ _
  simpa only [hv,dist_zero_right] using h

/-- For every deterministic split through the base horizon, the ordinary
join has Lᵖ norm at most `36 a_d p` for every real order in the paper's range. -/
theorem ordinary_join_Lp_through_base.{u} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α : ℝ, 0 < α → 20*α < h₁ → ∀ᶠ d : ℕ in atTop,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {config : Ω → Configuration d}, UnitPoissonCountLaw μ config → Measurable config →
      let a := unitVolumeRadius d
      let N := baseHorizon α d
      ∀ start b l : ℕ, b+l ≤ N → ∀ p : ℝ, 2 ≤ p → p ≤ 100*Real.log (4*N)^2 →
      eLpNorm (intervalJoin config start b l) (ENNReal.ofReal p)
        (Measure.infinitePi (fun _ : ℕ => μ)) ≤ ENNReal.ofReal (36*a*p) := by
  obtain ⟨h₀,hpos,htail⟩ := ordinary_join_tail_through_base.{u}
  refine ⟨h₀,hpos,?_⟩
  intro h₁ hp₁ hh α hα hhα
  filter_upwards [htail h₁ hp₁ hh α hα hhα,eventually_ge_atTop 100,
    (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 1 (Real.one_lt_exp_iff.mpr hα)).bound
      (by norm_num : (0 : ℝ) < 1)] with d htail hdim hexp
  intro Ω _ μ _ config hp hc a N start b l hlen p hpl hpu
  have hd : 0 < d := by omega
  have ha : 0 < a := unitVolumeRadius_pos d
  let H := Real.log (4*N)
  let r := 2*(1.05*a)
  let π := Measure.infinitePi (fun _ : ℕ => μ)
  have hm (s n : ℕ) : Measurable (intervalEndpoint config s n) :=
    (measurable_pi_apply n).comp (measurable_intervalPath hc s)
  have hN := (baseHorizon_spec α d).1.1.2
  have hN₀ : 0 < (N : ℝ) := (Real.exp_pos _).trans hN
  have hlarge : (d : ℝ) ≤ Real.exp (α*d) := by
    rw [mul_comm,Real.exp_nat_mul]
    simpa [Real.norm_of_nonneg,(Real.exp_pos α).le] using hexp
  have hH : 100 ≤ H := by
    apply (show (100 : ℝ) ≤ d by exact_mod_cast hdim).trans (hlarge.trans ?_)
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    linarith only [hN,hN₀]
  have hJ : Measurable (intervalJoin config start b l) :=
    ((hm start (b+l)).sub (hm start b)).sub (hm (start+b) l)
  apply (join_Lp_of_geometric_tail (r := r) π _ hJ hH (by dsimp [r]; positivity) hpl hpu
    (htail hp hc start b l hlen) ?_).trans (ENNReal.ofReal_le_ofReal (by
      dsimp [r]; nlinarith only [mul_nonneg ha.le (show 0 ≤ p by linarith)]))
  let q := ENNReal.ofReal (2*p)
  have hq : 1 ≤ q := ENNReal.one_le_ofReal.mpr (by linarith)
  have he (s n : ℕ) (hn : n ≤ N) := intervalEndpoint_Lp hp hc hd s n N hn (q := 2*p) (by linarith)
  apply (eLpNorm_sub_le ((hm start (b+l)).sub (hm start b)).aestronglyMeasurable
    (hm (start+b) l).aestronglyMeasurable hq).trans
  apply (add_le_add ((eLpNorm_sub_le (hm start (b+l)).aestronglyMeasurable
    (hm start b).aestronglyMeasurable hq).trans (add_le_add (he _ _ hlen) (he _ _ (by omega))))
    (he _ _ (by omega))).trans
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hH₀ : 0 ≤ H := by linarith
  have hNexp : Real.exp H = 4*N := Real.exp_log (by positivity)
  have hN₁ : (1 : ℝ) ≤ N := (Real.one_le_exp (Real.exp_pos (α*d)).le).trans hN.le
  have hpow : 200*H^2 ≤ Real.exp H := by
    have h := Real.pow_div_factorial_le_exp H hH₀ 4
    norm_num at h
    have hh := mul_le_mul_of_nonneg_right (show (4800 : ℝ) ≤ H^2 by nlinarith) (sq_nonneg H)
    nlinarith only [hh,h]
  have hbase : (1 : ℝ) ≤ N+2*p := by linarith only [hpl,hN₁]
  have hrad : ((N : ℝ)+2*p)^((d : ℝ)⁻¹) ≤ (N : ℝ)+2*p := by
    have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hbase (inv_le_one_of_one_le₀ hd₁)
  have hNS : (N : ℝ)+2*p ≤ 2*Real.exp H := by linarith only [hNexp,hpu,hpow,hN₀]
  have hprod := mul_le_mul (show (N : ℝ) ≤ Real.exp H by linarith only [hNexp,hN₀])
    (hrad.trans hNS) (Real.rpow_nonneg (zero_le_one.trans hbase) _) (Real.exp_pos _).le
  have hex := Real.add_one_le_exp H
  have hsq : 48 ≤ (Real.exp H)^2 := by nlinarith only [hH,hex,sq_nonneg (Real.exp H-1)]
  have hh := mul_le_mul_of_nonneg_right hsq (sq_nonneg (Real.exp H))
  have he4 : Real.exp (4*H) = Real.exp H ^ 4 := by
    simpa using Real.exp_nat_mul H 4
  rw [he4]
  change _ ≤ 2*(1.05*a) * Real.exp H ^ 4
  have hfinish : 24*(N : ℝ)*((N : ℝ)+2*p)^((d : ℝ)⁻¹) ≤ Real.exp H ^ 4 := by
    nlinarith only [hprod,hh]
  nlinarith only [mul_le_mul_of_nonneg_right hfinish ha.le,
    mul_nonneg ha.le (pow_nonneg (Real.exp_pos H).le 4)]

end Capacity.Paper62
