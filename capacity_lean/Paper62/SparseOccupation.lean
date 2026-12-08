import Paper62.OccupationCover
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Lemma 2.3 on the full doubly exponential base horizon. -/

noncomputable section
open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal Classical Topology

namespace Capacity.Paper62

/-- The least dyadic integer strictly above the doubly exponential scale of §2. -/
def baseHorizon (α : ℝ) (d : ℕ) : ℕ :=
  2^(Nat.log 2 ⌊Real.exp (Real.exp (α*d))⌋₊ + 1)

theorem baseHorizon_spec (α : ℝ) (d : ℕ) :
    let r := Real.exp (Real.exp (α*d))
    IsLeast {N : ℕ | (∃ j : ℕ, N = 2^j) ∧ r < N} (baseHorizon α d) ∧
      (baseHorizon α d : ℝ) ≤ 2*r := by
  intro r
  have hr : 1 ≤ r := Real.one_le_exp (Real.exp_pos _).le
  have hr₀ : 0 ≤ r := by linarith
  have hf : ⌊r⌋₊ ≠ 0 := (Nat.floor_pos.mpr hr).ne'
  change IsLeast _ (2^(Nat.log 2 ⌊r⌋₊+1)) ∧ ((2^(Nat.log 2 ⌊r⌋₊+1) : ℕ) : ℝ) ≤ _
  refine ⟨⟨⟨⟨_,rfl⟩,(Nat.floor_lt hr₀).mp (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)⟩,?_⟩,?_⟩
  · rintro _ ⟨⟨j,rfl⟩,hj⟩
    exact Nat.pow_le_pow_right (by decide) (Nat.log_lt_of_lt_pow hf ((Nat.floor_lt hr₀).mpr hj))
  · have he : ((2^Nat.log 2 ⌊r⌋₊ : ℕ) : ℝ) ≤ r :=
      (Nat.cast_le.mpr (Nat.pow_log_le_self 2 hf)).trans (Nat.floor_le hr₀)
    rw [pow_succ,Nat.cast_mul,Nat.cast_ofNat]
    linarith

private theorem occupation_trial_budget {d : ℕ} {q h : ℝ} (hq : 2000 ≤ q)
    (hd : (d : ℝ)^100 ≤ q) (hH : q^20 ≤ Real.exp (h*d)) :
    (⌈q^10⌉₊ : ℝ)*((d : ℝ)^100+82)+2 ≤ Real.exp (h*d)/256 := by
  have hq₁ : 1 ≤ q := by linarith
  have h₁ : (1 : ℝ) ≤ q^10 := one_le_pow₀ hq₁
  have h₂ : (⌈q^10⌉₊ : ℝ) ≤ 2*q^10 := by linarith only [h₁, Nat.ceil_lt_add_one (by positivity : 0 ≤ q^10)]
  have hm := mul_le_mul h₂ (show (d : ℝ)^100+82 ≤ 2*q by linarith)
    (show 0 ≤ (d : ℝ)^100+82 by positivity) (by positivity)
  have h₃ : q ≤ q^9 := by simpa only [pow_one] using pow_le_pow_right₀ hq₁ (by norm_num : 1 ≤ 9)
  have h₄ := mul_le_mul_of_nonneg_left (show (1536 : ℝ) ≤ q^9 by linarith) (show 0 ≤ q^11 by positivity)
  have h₅ : (1 : ℝ) ≤ q^11 := one_le_pow₀ hq₁
  linarith only [hm,h₄,h₅,hH]

private theorem occupation_grid_error {d n N : ℕ} {q : ℝ} (hq : 2000 ≤ q)
    (hd : (d : ℝ) ≤ q) (hn : n ≤ N) (hN : 1 ≤ N) (hmax : (N : ℝ) ≤ 2 * Real.exp q) :
    ((4*d*(2*n+1)+3 : ℕ) : ℝ≥0∞)^d * (4*(n+1) : ℕ) * (1/4 : ℝ≥0∞)^⌈q^10⌉₊ ≤
      ENNReal.ofReal (Real.exp (-2*(Real.log (4*N))^8)) := by
  let e := Real.exp q
  have he : q+1 ≤ e := Real.add_one_le_exp q
  have he₀ : 0 ≤ e := (Real.exp_pos _).le
  have he₁ : 1 ≤ e := by linarith
  have hdn : (d : ℝ) ≤ e := by linarith
  have hn' : (n : ℝ) ≤ 2*e := (Nat.cast_le.mpr hn).trans hmax
  have hb₁ := mul_le_mul hdn (show 2*(n : ℝ)+1 ≤ 5*e by linarith)
    (show 0 ≤ 2*(n : ℝ)+1 by positivity) he₀
  have h₂ : 1 ≤ e^2 := one_le_pow₀ he₁
  have h₃ := mul_le_mul_of_nonneg_left (show 23 ≤ e by linarith) (show 0 ≤ e^2 by positivity)
  have h₄ : e^3 ≤ e^4 := pow_le_pow_right₀ he₁ (by decide)
  have hbase : ((4*d*(2*n+1)+3 : ℕ) : ℝ) ≤ e^4 := by
    push_cast; linarith only [hb₁,h₂,h₃,h₄]
  have hrad : ((4*(n+1) : ℕ) : ℝ) ≤ e^4 := by
    push_cast
    have hm := mul_le_mul_of_nonneg_right (show 12 ≤ e by linarith) he₀
    have hpow : e^2 ≤ e^4 := pow_le_pow_right₀ he₁ (by decide)
    linarith only [hn',he₁,hm,hpow]
  have hgrid : ((4*d*(2*n+1)+3 : ℕ) : ℝ)^d * ((4*(n+1) : ℕ) : ℝ) ≤ Real.exp (4*q*(d+1)) := by
    apply (mul_le_mul (pow_le_pow_left₀ (by positivity) hbase d) hrad (by positivity) (by positivity)).trans_eq
    rw [← pow_succ, ← pow_mul]
    unfold e
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast; ring
  have hlog : Real.log (4*N) ≤ 2*q := by
    have hN' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hm : 4*(N : ℝ) ≤ 8*Real.exp q := by linarith only [hmax]
    have hl := Real.log_le_log (by positivity) hm
    rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _),Real.log_exp] at hl
    linarith only [hl,Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8),hq]
  have hlog₀ : 0 ≤ Real.log (4*N) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith)
  have hl8 := pow_le_pow_left₀ hlog₀ hlog 8
  have hq₁ : 1 ≤ q := by linarith
  have hdq := mul_le_mul_of_nonneg_left hd (show 0 ≤ q by linarith)
  have hq₂ : q ≤ q^2 := by simpa only [pow_one] using pow_le_pow_right₀ hq₁ (by decide : 1 ≤ 2)
  have hq₈ : q^2 ≤ q^8 := pow_le_pow_right₀ hq₁ (by decide)
  have hk₂ := mul_le_mul_of_nonneg_left (show 520 ≤ q^2 by linarith) (show 0 ≤ q^8 by positivity)
  have hcost : 4*q*(d+1) - ⌈q^10⌉₊ ≤ -2*Real.log (4*N)^8 := by
    linarith only [hdq,hq₂,hq₈,hk₂,hl8,Nat.le_ceil (q^10)]
  have htail : (1/4 : ℝ)^⌈q^10⌉₊ ≤ Real.exp (-(⌈q^10⌉₊ : ℝ)) := by
    rw [show -(⌈q^10⌉₊ : ℝ) = (⌈q^10⌉₊ : ℝ)*(-1) by ring,Real.exp_nat_mul,Real.exp_neg]
    apply pow_le_pow_left₀ (by norm_num) _ _
    rw [← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) (by linarith only [Real.exp_one_lt_three])
  have hreal := (mul_le_mul hgrid htail (by positivity) (Real.exp_pos _).le).trans
    (show Real.exp (4*q*(d+1)) * Real.exp (-(⌈q^10⌉₊ : ℝ)) ≤ Real.exp (-2*Real.log (4*N)^8) by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hcost)
  apply (le_of_eq _).trans (ENNReal.ofReal_le_ofReal hreal)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one,
    ENNReal.ofReal_ofNat]

/-- Lemma 2.3. The least dyadic horizon above `exp (exp (α*d))` lies
inside the stated range. The return hypothesis only involves `j < n`. -/
theorem sparse_cutoff_occupation.{u} :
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
      π {w | ¬ sparsePositions a (Real.exp (h₁*d)) (fun i => (Y (0,∅) w i).1) n} ≤
        ENNReal.ofReal (Real.exp (-2*(Real.log (4*N))^8)) := by
  obtain ⟨h₀,hpos,hgrid⟩ := cutoff_occupation_grid_bound.{u}
  refine ⟨h₀,hpos,?_⟩
  intro h₁ h₁₀ hh α hα hαh
  have hb : 1 < Real.exp α := Real.one_lt_exp_iff.mpr hα
  filter_upwards [hgrid, eventually_ge_atTop 2000,
    (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 100 hb).bound (by norm_num : (0 : ℝ) < 1)] with d hgrid hd₂ hhpow
  intro hd Ω _ μ _ config hp hc N hN hmax n hn a Y π hret
  let q := Real.exp (α*d)
  have hdq : (d : ℝ)^100 ≤ q := by
    dsimp [q]; rw [mul_comm,Real.exp_nat_mul]
    simpa only [Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg d) _),
      Real.norm_of_nonneg (pow_nonneg (Real.exp_pos α).le _),one_mul] using hhpow
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdq' : (d : ℝ) ≤ q := (show (d : ℝ) ≤ (d : ℝ)^100 by
    simpa only [pow_one] using pow_le_pow_right₀ hd₁ (by decide : 1 ≤ 100)).trans hdq
  have hq : 2000 ≤ q := (show (2000 : ℝ) ≤ d by exact_mod_cast hd₂).trans hdq'
  have hH : q^20 ≤ Real.exp (h₁*d) := by
    dsimp [q]; rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hαh.le (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  exact (hgrid hd h₁ h₁₀.le hh hp hc n hret _ (occupation_trial_budget hq hdq hH)).trans
    (occupation_grid_error hq hdq' hn hN hmax)

end Capacity.Paper62
