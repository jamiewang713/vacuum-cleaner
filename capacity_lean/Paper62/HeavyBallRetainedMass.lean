import Paper62.HeavyBallSourceCut
import Paper62.HeavyBallSourceWidths

/-! The time and mass requirements at the retained cubes in Proposition 6.3. -/
noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal NNReal Classical
namespace Capacity.Paper62

/-- The entrance time of each retained cell is short relative to both avoidance
and spending clocks. The tested cut and the seed both extend beyond the discarded prefix. -/
theorem heavy_ball_retained_clocks {d : ℕ} (hd : 1≤d) {s R ℓ : ℝ} (dim : 8192*(d:ℝ)≤s)
    (ratio : 1000*s≤R) (lp : 4≤ℓ) (scale : ℓ^2≤s) :
    let q := ⌊ℓ^(1/4:ℝ)⌋₊
    let T := ⌊(1/4096)*s^2/d⌋₊
    let m := ⌈40*s^2/d⌉₊
    let H := 2*⌈R^2/d⌉₊
    1≤q ∧ q≤T ∧ ∀ a : ℝ, 0.9*ℓ≤a → a≤1.1*ℓ →
      let b := ⌈a^2⌉₊
      q≤b ∧ b+(m+1)/2≤m ∧ b+(2*H+4)/5≤H/2 ∧ b<m ∧ b<H/2 := by
  intro q T m H
  have dp : (0:ℝ)<d := Nat.cast_pos.mpr hd
  have d1 : (1:ℝ)≤d := by exact_mod_cast hd
  have sp : 0<s := by linarith only [dim,dp]
  have rp : 0<R := by linarith only [ratio,sp]
  have l1 : 1≤ℓ := by linarith only [lp]
  have pos := zero_lt_one.trans_le l1
  have low : 1≤q := (Nat.le_floor_iff (Real.rpow_nonneg pos.le _)).mpr
    (by simpa only [Nat.cast_one] using Real.one_le_rpow l1 (by norm_num : (0:ℝ)≤1/4))
  have qℓ : (q:ℝ)≤ℓ := (Nat.floor_le (Real.rpow_nonneg pos.le _)).trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le l1 (by norm_num : (1/4:ℝ)≤1))
  have qT : q≤T := by
    apply (Nat.le_floor_iff (by positivity)).mpr
    apply (le_div_iff₀ dp).mpr
    have qs := qℓ.trans ((le_self_pow₀ l1 (by decide : 2≠0)).trans scale)
    nlinarith only [mul_le_mul_of_nonneg_right qs dp.le,mul_le_mul_of_nonneg_right dim sp.le]
  refine ⟨low,qT,?_⟩
  intro a lo hi b
  have ap : 0<a := by linarith only [lo,lp]
  have lower := Nat.le_ceil (a^2)
  have ceil := Nat.ceil_lt_add_one (sq_nonneg a)
  have bq : q≤b := by
    have a2 : 2≤a := by linarith only [lo,lp]
    have prod := mul_le_mul_of_nonneg_right a2 ap.le
    exact_mod_cast (show (q:ℝ)≤b by nlinarith only [qℓ,lower,lo,lp,prod])
  have small : (b:ℝ)≤2*s := by
    nlinarith only [ceil,pow_le_pow_left₀ ap.le hi 2,scale,lp,dim,d1]
  have ml : 20*(b:ℝ)+20≤m := by
    have bound := (div_le_iff₀ dp).mp (Nat.le_ceil (40*s^2/d))
    apply le_of_mul_le_mul_right (a:=(d:ℝ)) _ dp
    nlinarith only [bound,mul_le_mul_of_nonneg_right small dp.le,mul_le_mul_of_nonneg_right dim sp.le,
      mul_le_mul_of_nonneg_right (by linarith only [dim,d1] : 1≤s) dp.le]
  have Hl : 20*(b:ℝ)+20≤H := by
    have bound := (div_le_iff₀ dp).mp (Nat.le_ceil (R^2/d))
    dsimp only [H]; push_cast
    apply le_of_mul_le_mul_right (a:=(d:ℝ)) _ dp
    nlinarith only [bound,mul_le_mul_of_nonneg_right small dp.le,mul_le_mul_of_nonneg_right dim sp.le,
      mul_le_mul_of_nonneg_right (by linarith only [dim,d1] : 1≤s) dp.le,
      pow_le_pow_left₀ (by positivity : 0≤1000*s) ratio 2]
  have mN : 20*b+20≤m := by exact_mod_cast ml
  have HN : 20*b+20≤H := by exact_mod_cast Hl
  exact ⟨bq,by omega,by omega,by omega,by omega⟩

/-- Convert the original source-route bound and the single early-discard integral
into the retained-cell mass required by Proposition 6.1. -/
theorem heavy_ball_retained_mass {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d}
    (hp : UnitPoissonCountLaw μ cfg) (hd : 0<d) (D U Q A : Set (Space d)) (ne : A.Nonempty)
    (x : Space d) {s ℓ : ℝ} (lp : 0<ℓ) (width : ℓ≤s) {e : ℕ → ℝ} (mono : Monotone e)
    {q T m H : ℕ} (qT : q≤T) (hH : 0<H) (early : ∀ j≤T, 5+e j≤ℓ) (b : GridIndex d → ℕ)
    (clocks : ∀ k ∈ retainedCubeIndices x s ℓ A, b k+(m+1)/2≤m ∧ b k+(2*H+4)/5≤H/2)
    (c : ℝ≥0) :
    let E := cthickening 1 A ∩ ball x s
    let G := fun t k => bufferedLastCut D U Q A (bufferedCube ℓ k) ℓ e t T (b k) m H
    (∀ v ∈ E, 2*(c:ℝ≥0∞) ≤ poissonGreedyLaw μ cfg v (heavyBallSourceRoute D U Q A x s ℓ e T m H)) →
    (∫⁻ v in E, poissonGreedyLaw μ cfg v {V | ∃ i≤q, V i∉cthickening ℓ A}) ≤ (c:ℝ≥0∞)*volume E →
    (c:ℝ≥0∞)*volume E ≤ ∫⁻ v in E, ∑ t ∈ Finset.Icc q T, ∑ k ∈ retainedCubeIndices x s ℓ A,
      poissonGreedyLaw μ cfg v (G t k) := by
  intro E G source loss
  let sum (v : Space d) := ∑ t ∈ Finset.Icc q T, ∑ k ∈ retainedCubeIndices x s ℓ A, poissonGreedyLaw μ cfg v (G t k)
  let paid (v : Space d) := poissonGreedyLaw μ cfg v {V | ∃ i≤q, V i∉cthickening ℓ A}
  have mE : MeasurableSet E := isClosed_cthickening.measurableSet.inter measurableSet_ball
  have mPaid : Measurable paid := by
    apply measurable_fresh_event hp
    simp only [ofPred_exists,ofPred_and]
    exact MeasurableSet.iUnion fun i => (MeasurableSet.const _).inter
      ((isClosed_cthickening.measurableSet.preimage (measurable_pi_apply i)).compl)
  have total : (2*(c:ℝ≥0∞))*volume E ≤ (c:ℝ≥0∞)*volume E + ∫⁻ v in E, sum v := by
    rw [← setLIntegral_const]
    apply (setLIntegral_mono' mE fun v hv => (source v hv).trans
      (heavy_ball_source_cut_mass hd D U Q A ne x lp width mono qT hH early b clocks)).trans
    change (∫⁻ v in E, paid v+sum v)≤_
    rw [lintegral_add_left mPaid]
    exact add_le_add loss le_rfl
  rw [two_mul,add_mul] at total
  have finite : volume E ≠ ∞ := (lt_of_le_of_lt (measure_mono inter_subset_right) (measure_ball_lt_top ..)).ne
  exact ENNReal.le_of_add_le_add_left (ENNReal.mul_ne_top ENNReal.coe_ne_top finite) total

end Capacity.Paper62
