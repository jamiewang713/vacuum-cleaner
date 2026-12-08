import Paper62.InductionScales
import Paper62.EntranceTerminalBudget
import Paper62.RouteComparison
import Paper62.HeavyBallLastCut

/-! The discarded mass at the rounded cut on the exact radius band of Proposition 6.3. -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal
namespace Capacity.Paper62

/-- A lower bound for the logarithm of the buffer width, with the exponents from (3.1)
and the floor and ceiling of (5.1). -/
theorem heavy_ball_buffer_log_scale {α B : ℝ} (hα : 0 < α) (hB : 0 ≤ B) :
    ∀ᶠ d : ℕ in atTop, ∀ T : ℕ, baseHorizon α d < T →
      let R := ⌊Real.sqrt T/10⌋₊
      let γ := 1/(10*((d:ℝ)+B+1))
      let δ := γ/(100*(10*((d:ℝ)+1)))
      ∀ s : ℝ, (⌈(R:ℝ)^δ⌉₊:ℝ) ≤ s → (d:ℝ)^(-5:ℝ)*Real.exp (α*d) ≤ Real.log (s^γ) := by
  filter_upwards [induction_log_scales hα,tendsto_natCast_atTop_atTop.eventually_ge_atTop (max 2000 (B+1))]
    with d scales large
  have dim := (le_max_left ..).trans large
  have fixed := (le_max_right ..).trans large
  have dp : 0 < (d:ℝ) := by linarith only [dim]
  have d1 : (1:ℝ) ≤ d := by linarith only [dim]
  have pos : 0 < (d:ℝ)+B+1 := by linarith only [dp,hB]
  intro T hT R γ δ s band
  have gp : 0 < γ := by dsimp [γ]; positivity
  have ep : 0 < δ := by dsimp [δ]; positivity
  have hr := (scales T hT).1
  have hl := ((scales T hT).2 gp band).2
  change γ*δ*Real.log R ≤ Real.log (s^γ) at hl
  have den : 300000*((d:ℝ)+B+1)^2*((d:ℝ)+1) ≤ (d:ℝ)^5 := by
    have b : (d:ℝ)+B+1 ≤ 2*d := by linarith only [fixed]
    have u := mul_le_mul (pow_le_pow_left₀ pos.le b 2) (show (d:ℝ)+1 ≤ 2*d by linarith only [d1])
      (by positivity) (by positivity)
    have d2 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2000) dim 2
    nlinarith only [u,mul_le_mul_of_nonneg_right d2 (pow_nonneg dp.le 3)]
  have coeff : (d:ℝ)^(-5:ℝ) ≤ γ*δ/3 := by
    rw [Real.rpow_neg dp.le,show (5:ℝ)=(5:ℕ) by norm_num,Real.rpow_natCast]
    dsimp only [γ,δ]
    field_simp [ne_of_gt dp, ne_of_gt pos, ne_of_gt (show (0:ℝ)<d+1 by positivity)]
    nlinarith only [den]
  exact (mul_le_mul_of_nonneg_right coeff (Real.exp_pos _).le).trans
    ((show γ*δ/3*Real.exp (α*d) ≤ γ*δ*Real.log R by
      linarith only [mul_le_mul_of_nonneg_left hr (mul_pos gp ep).le]).trans hl)

/-- Pay for the discarded prefixes on the source of Proposition 6.3 with an arbitrarily
prescribed exponential in dimension, uniformly in the model, time index, history and ball. -/
theorem heavy_ball_early_cut_mass {α B b : ℝ} (hα : 0<α) (hB : 0≤B) :
    ∀ᶠ d : ℕ in atTop, ∀ T : ℕ, baseHorizon α d<T →
      let R := ⌊Real.sqrt T/10⌋₊
      let γ := 1/(10*((d:ℝ)+B+1))
      let δ := γ/(100*(10*((d:ℝ)+1)))
      ∀ s : ℝ, (⌈(R:ℝ)^δ⌉₊:ℝ)≤s →
      let ℓ := s^γ
      let q := ⌊ℓ^(1/4:ℝ)⌋₊
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → Measurable cfg → ∀ (A : Set (Space d)) (x : Space d),
      let E := cthickening 1 A ∩ ball x s
      ∫⁻ v in E, poissonGreedyLaw μ cfg v {Z | ∃ i≤q, Z i∉cthickening ℓ A} ≤
        ENNReal.ofReal (Real.exp (-b*d))*volume E := by
  have cp : 0 < 1-Real.log 2 := by have := Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ)<2) (by norm_num); linarith
  filter_upwards [heavy_ball_buffer_log_scale hα hB,entrance_log_scale hα 5 8,radius_le_quarter,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (max 4 (b/(1-Real.log 2)))] with d scale grow rad bound
  have dim := (le_max_left ..).trans bound
  have fixed := (le_max_right ..).trans bound
  have dp : 0 < (d:ℝ) := by linarith only [dim]
  have d1 : (1:ℝ) ≤ d := by linarith only [dim]
  have hd : 0<d := Nat.cast_pos.mp dp
  intro T hT R γ δ s band ℓ q Ω _ μ cfg hp hc A x E
  have bandlog := scale T hT s band
  have lp : 0<ℓ := by
    have ln : 0≤ℓ := Real.rpow_nonneg ((Nat.cast_nonneg _).trans band) _
    have h : 0<Real.log ℓ := (pow_pos dp 8).trans_le (grow.trans bandlog)
    exact lt_of_le_of_ne ln fun he => by rw [← he,Real.log_zero] at h; exact (lt_irrefl _) h
  have long : (d:ℝ)^8≤ℓ := (grow.trans bandlog).trans (by linarith only [Real.log_le_sub_one_of_pos lp])
  let u := ℓ^(1/4:ℝ)
  have up : 0<u := Real.rpow_pos_of_pos lp _
  have u4 : u^4=ℓ := by
    dsimp only [u]; rw [← Real.rpow_mul_natCast lp.le,show (1/4:ℝ)*(4:ℕ)=1 by norm_num,Real.rpow_one]
  have dl : (d:ℝ)^2≤u := by
    apply le_of_not_gt
    intro h
    have h4 := pow_lt_pow_left₀ h up.le (by decide : 4≠0)
    rw [u4,← pow_mul] at h4
    exact (not_lt_of_ge long) h4
  have qlo : d^2≤q := (Nat.le_floor_iff (by positivity : 0≤u)).mpr (by exact_mod_cast dl)
  have qhi : (q:ℝ)≤u := Nat.floor_le up.le
  have q1 : (1:ℝ)≤q := by exact_mod_cast ((one_le_pow₀ hd : 1≤d^2).trans qlo)
  have u1 : 1≤u := q1.trans qhi
  have u2 : 2≤ℓ := by nlinarith only [long,pow_le_pow_left₀ (by norm_num : (0:ℝ)≤4) dim 8]
  have sdu : Real.sqrt d ≤ u := by
    have h : Real.sqrt d ≤ d := (Real.sqrt_le_iff.mpr ⟨dp.le,le_self_pow₀ d1 (by decide : 2≠0)⟩)
    exact h.trans ((le_self_pow₀ d1 (by decide : 2≠0)).trans dl)
  have power : (2*(q:ℝ))^((d:ℝ)⁻¹) ≤ 2*u := by
    have v := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ)≤2*q by linarith only [q1])
      (inv_le_one_of_one_le₀ d1)
    rw [Real.rpow_one] at v
    linarith only [v,qhi]
  have size : (q:ℝ)*(unitVolumeRadius d*(2*(q:ℝ))^((d:ℝ)⁻¹)) ≤ ℓ-1 := by
    have r : unitVolumeRadius d ≤ u/4 := by linarith only [rad,sdu]
    have p := mul_le_mul qhi (mul_le_mul r power (Real.rpow_nonneg (by positivity) _) (by positivity))
      (mul_nonneg (unitVolumeRadius_pos d).le (Real.rpow_nonneg (by positivity) _)) up.le
    nlinarith only [p,mul_le_mul_of_nonneg_left u1 (pow_nonneg up.le 3),u4,u2]
  have loss := heavy_ball_early_discard_mass (A:=A) hp hc hd (by linarith only [u2]) size x s
  apply loss.trans
  apply mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have v := mul_le_mul_of_nonneg_right ((div_le_iff₀ cp).mp fixed) dp.le
  have qbound : (d:ℝ)^2 ≤ q := by exact_mod_cast qlo
  nlinarith only [v,mul_le_mul_of_nonneg_left qbound cp.le]

end Capacity.Paper62
