import Paper62.EntranceNormalTube
import Paper62.RouteFluctuations

/-! A uniform Brownian success probability for a doubled depth in Lemma 6.2. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace Capacity.Paper62

theorem entrance_doubling_tube.{u} :
    ∃ K q : ℝ, 1 ≤ K ∧ 0 < q ∧ q ≤ 1 ∧ ∀ {d : ℕ}, 0 < d →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → Space d},
      StandardBrownianMotion B P → (∀ w, Continuous (fun t => B t w)) →
      ∀ {σ : ℝ}, σ ∈ Icc 0.1 0.4 → ∀ e : Space d, ‖e‖=1 →
      ∀ {a : ℝ}, 0 < a → ∀ T : ℝ≥0, (T:ℝ) ∈ Icc (a^2) (3*a^2) →
      q ≤ P.real {w | (∀ t ≤ T, inner ℝ e (σ • B t w) ∈ Icc (-0.4*a) (1.7*a) ∧
          ‖σ • B t w‖ ≤ K/2*Real.sqrt d*a) ∧
        inner ℝ e (σ • B T w) ∈ Icc (1.04*a) (1.06*a)} := by
  obtain ⟨p,hp,tube⟩ := entrance_normal_tube.{u} (κ:=0.004) (M:=2) (by norm_num) (by norm_num)
  let q := min (p/2) (1:ℝ)
  have qp : 0 < q := lt_min (by positivity) zero_lt_one
  let E := |Real.log q|
  have Ep : 0 ≤ E := abs_nonneg _
  have pay : Real.exp (-E) ≤ q := (Real.le_log_iff_exp_le qp).mp (neg_abs_le _)
  let K := 2*Real.sqrt (96*(E+4))
  have boundK : 1 ≤ K := by
    have h := Real.sqrt_le_sqrt (show 1 ≤ 96*(E+4) by linarith)
    rw [Real.sqrt_one] at h
    dsimp only [K]; linarith
  refine ⟨K,q,boundK,qp,min_le_right ..,?_⟩
  intro d hd Ω _ P B hB cB σ hσ e unit a ap T time
  let := hB.gaussian.isProbabilityMeasure
  have Tp : 0 < T := (sq_pos_of_pos ap).trans_le time.1
  have roots : a ≤ Real.sqrt T ∧ Real.sqrt T ≤ 2*a := by
    refine ⟨(Real.le_sqrt ap.le (show 0 ≤ (T:ℝ) from T.coe_nonneg)).mpr time.1,(Real.sqrt_le_iff).mpr ⟨by positivity,?_⟩⟩
    nlinarith only [time.2,sq_nonneg a]
  let X (t : ℝ≥0) (w : Ω) := inner ℝ e (B t w)
  have mX t : Measurable (X t) := ((continuous_const.inner continuous_id : Continuous (fun v : Space d => inner ℝ e v)).measurable).comp (hB.measurable t)
  have cX w : Continuous (fun t => X t w) := continuous_const.inner (cB w)
  let z := 1.05*a
  have zp : 0 ≤ z := by dsimp only [z]; positivity
  have good := tube (entrance_normal_brownian hd hB unit) mX cX T Tp hσ z
    (by rw [abs_of_nonneg zp]; dsimp only [z]; linarith only [roots.1,ap])
  let cap := K/2*Real.sqrt d*a
  have dp : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have Kpos : 0 < K := by linarith only [boundK]
  have cap_pos : 0 < cap := by dsimp only [cap]; positivity
  have budget : 32*(T:ℝ)*(E+4*d) ≤ cap^2 := by
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left time.2 (by norm_num : (0:ℝ)≤32)) (by positivity))
    dsimp only [cap,K]
    rw [show 2*Real.sqrt (96*(E+4))/2=Real.sqrt (96*(E+4)) by ring,mul_pow,mul_pow,
      Real.sq_sqrt (by linarith : 0 ≤ 96*(E+4)),Real.sq_sqrt dp.le]
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left d1 Ep) (sq_nonneg a)]
  let F := {w | ∃ t ≤ T, cap < ‖σ • B t w‖}
  let S := {w | (∀ t ≤ T, inner ℝ e (σ • B t w) ∈ Icc (-0.4*a) (1.7*a) ∧ ‖σ • B t w‖ ≤ cap) ∧
    inner ℝ e (σ • B T w) ∈ Icc (1.04*a) (1.06*a)}
  have bad : P.real F ≤ q := by
    apply (ENNReal.toReal_mono ENNReal.ofReal_ne_top (route_scaled_maximum_bound hd hB cB Tp cap_pos Ep
      (σ:=σ) ⟨by linarith only [hσ.1],by linarith only [hσ.2]⟩ budget)).trans
    rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have incl : {w | ∀ t ≤ T, |σ*X t w-((t:ℝ)/T)*z| < 0.004*Real.sqrt T} ⊆ S ∪ F := by
    intro w tubeW
    by_cases large : w ∈ F
    · exact Or.inr large
    apply Or.inl
    have control (t : ℝ≥0) (ht : t ≤ T) := abs_lt.mp (tubeW t ht)
    have normal t : inner ℝ e (σ • B t w)=σ*X t w := real_inner_smul_right .. 
    constructor
    · intro t ht
      have frac : 0 ≤ (t:ℝ)/T := by positivity
      have one : (t:ℝ)/T ≤ 1 := (div_le_one (show 0 < (T:ℝ) from Tp)).mpr ht
      have lim := mul_le_of_le_one_left zp one
      have pos := mul_nonneg frac zp
      obtain ⟨low,high⟩ := control t ht
      rw [normal]
      exact ⟨⟨by linarith only [low,pos,roots.2,ap],by dsimp only [z] at high lim; linarith only [high,lim,roots.2,ap]⟩,
        le_of_not_gt fun far => large ⟨t,ht,far⟩⟩
    · obtain ⟨low,high⟩ := control T le_rfl
      rw [div_self (show (T:ℝ) ≠ 0 from (show 0 < (T:ℝ) from Tp).ne'),one_mul] at low high
      rw [normal]; dsimp only [z] at low high
      constructor <;> linarith only [low,high,roots.2,ap]
  have total := good.trans ((measureReal_mono (μ:=P) incl (measure_ne_top P _)).trans (measureReal_union_le S F))
  change q ≤ P.real S
  linarith only [total,bad,(min_le_left (p/2) 1 : q ≤ p/2)]

end Capacity.Paper62
