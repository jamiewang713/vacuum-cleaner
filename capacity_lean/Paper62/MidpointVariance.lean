import Paper62.SplitVariance

/-! The midpoint and dyadic variance comparisons in Section 2.3. -/

noncomputable section
open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal Classical Topology

namespace Capacity.Paper62

private theorem midpoint_rms {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {config : Ω → Configuration d} (hp : UnitPoissonCountLaw μ config)
    (hc : Measurable config) (hd : 0 < d) (m : ℕ) (hm : 1 ≤ m) :
    let P := Measure.infinitePi (fun _ : ℕ => μ)
    let law := poissonGreedyLaw μ config 0
    let β (i : ℕ) := Real.sqrt ((∫ v, ‖v i‖^2 ∂law)/i)
    |β (2*m)-β m| ≤ (eLpNorm (intervalJoin config 0 m m) 2 P).toReal/Real.sqrt (2*m) := by
  intro P law β
  let V (i : ℕ) := ∫ v, ‖v i‖^2 ∂law
  have pos (i : ℕ) : 0 ≤ V i := integral_nonneg fun _ => sq_nonneg _
  have h := ordinary_split_rms hp hc hd 0 m m
  change |Real.sqrt (V (m+m))-Real.sqrt (V m+V m)| ≤ _ at h
  rw [← two_mul,← two_mul (V m),Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] at h
  have mp : 0 < Real.sqrt (m:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have rt : 0 < Real.sqrt (2:ℝ) := by positivity
  have div : Real.sqrt (V m)/Real.sqrt m =
      Real.sqrt 2 * Real.sqrt (V m) / Real.sqrt (2*(m:ℝ)) := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    field_simp
  change |Real.sqrt (V (2*m)/((2*m:ℕ):ℝ))-Real.sqrt (V m/m)| ≤ _
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.sqrt_div (pos _),Real.sqrt_div (pos _),div,
    ← sub_div,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right h (Real.sqrt_nonneg _)

private theorem dyadic_sum_of_midpoints {β : ℕ → ℝ} {N : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (hstep : ∀ m : ℕ, 1 ≤ m → 2*m ≤ N → |β (2*m)-β m| ≤ r/Real.sqrt (2*m))
    {b : ℕ} (hb : 1 ≤ b) (k : ℕ) (hk : 2^k*b ≤ N) :
    |β (2^k*b)-β b| ≤ 4*r/Real.sqrt b := by
  have hroot : (1 : ℝ) ≤ Real.sqrt 2 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 2)
  have hbase : (Real.sqrt 2)⁻¹ ≤ 3/4 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_nonneg (Real.sqrt 2-4/3),hroot]
  have hscale (i : ℕ) : r/Real.sqrt ((2^i*b : ℕ) : ℝ) ≤ r/Real.sqrt b*(3/4 : ℝ)^i := by
    have hpow (k : ℕ) : Real.sqrt ((2 : ℝ)^k) = (Real.sqrt 2)^k := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ,pow_succ,Real.sqrt_mul (by positivity),ih]
    push_cast
    rw [Real.sqrt_mul (by positivity),hpow]
    calc
      _ = r/Real.sqrt b*((Real.sqrt 2)⁻¹)^i := by rw [inv_pow]; ring
      _ ≤ _ := by gcongr
  have h (i : ℕ) (hi : 2^i*b ≤ N) : |β (2^i*b)-β b| ≤
      4*(r/Real.sqrt b)*(1-(3/4 : ℝ)^i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      let j := 2^i*b
      have he : 2^(i+1)*b = 2*j := by dsimp [j]; ring
      have hj : 1 ≤ j := Nat.mul_pos (by positivity) hb
      have hprev := ih (by omega : j ≤ N)
      have ht := hstep j hj (he ▸ hi)
      have hden : Real.sqrt (j : ℝ) ≤ Real.sqrt (2*j) := Real.sqrt_le_sqrt (by linarith only [Nat.cast_nonneg (α := ℝ) j])
      have hle := ht.trans ((div_le_div_of_nonneg_left hr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hj)) hden).trans (hscale i))
      rw [he,pow_succ (3/4 : ℝ)]
      have htri := abs_sub_le (β (2*j)) (β j) (β b)
      change |β j-β b| ≤ _ at hprev
      linarith only [htri,hprev,hle]
  have hlast := h k hk
  have hnon : 0 ≤ r/Real.sqrt b := div_nonneg hr (Real.sqrt_nonneg _)
  rw [mul_div_assoc]
  linarith only [hlast,mul_nonneg hnon (show 0 ≤ (3/4 : ℝ)^k by positivity)]

/-- Equation (2.8) in physical units and its geometric sum through the
base horizon. The comparison holds for any positive starting length. -/
theorem midpoint_variance_through_base.{u} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α : ℝ, 0 < α → 20*α < h₁ → ∀ᶠ d : ℕ in atTop,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d},
      UnitPoissonCountLaw μ config →
      let a := unitVolumeRadius d
      let N := baseHorizon α d
      let β (i : ℕ) := Real.sqrt ((∫ v, ‖v i‖^2 ∂poissonGreedyLaw μ config 0)/i)
      (∀ m : ℕ, 1 ≤ m → 2*m ≤ N → |β (2*m)-β m| ≤ 72*a/Real.sqrt (2*m)) ∧
      ∀ b k : ℕ, 1 ≤ b → 2^k*b ≤ N → |β (2^k*b)-β b| ≤ 288*a/Real.sqrt b := by
  obtain ⟨h₀,hpos,hjoin⟩ := ordinary_join_Lp_through_base.{u}
  refine ⟨h₀,hpos,?_⟩
  intro h₁ hp₁ hh α hα hhα
  filter_upwards [hjoin h₁ hp₁ hh α hα hhα,eventually_ge_atTop 1] with d hjoin hd
  intro Ω _ μ config hp a N β
  have ha : 0 < a := unitVolumeRadius_pos d
  let := hp.completion.isProbabilityMeasure
  have hstep (m : ℕ) (hm : 1 ≤ m) (hN : 2*m ≤ N) : |β (2*m)-β m| ≤ 72*a/Real.sqrt (2*m) := by
    have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have hlog : 1 ≤ Real.log (4*N) := (Real.le_log_iff_exp_le (by positivity)).mpr
      (by linarith only [hN₁,Real.exp_one_lt_three])
    have h := hjoin hp.completion hp.configuration_measurable_completion 0 m m (by omega) 2 le_rfl
      (by nlinarith only [one_le_pow₀ hlog (n := 2)])
    norm_num only [ENNReal.ofReal_ofNat] at h
    have hdiff := midpoint_rms hp.completion hp.configuration_measurable_completion hd m hm
    rw [hp.poissonGreedyLaw_completion] at hdiff
    apply hdiff.trans (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    change (eLpNorm _ _ _).toReal ≤ (ENNReal.ofReal (36*a*2)).toReal at hreal
    rw [ENNReal.toReal_ofReal (by positivity)] at hreal
    linarith only [hreal]
  refine ⟨hstep,?_⟩
  intro b k hb hk
  have h := dyadic_sum_of_midpoints (by positivity : 0 ≤ 72*a) hstep hb k hk
  convert h using 1
  ring

end Capacity.Paper62
