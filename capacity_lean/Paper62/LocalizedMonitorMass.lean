import Paper62.MonitorMassCapacity
import Paper62.MonitorSpendCost
import Paper62.SmallRadiusCapacity
import Paper62.LargeRadiusCapacity

/-! Equation (4.5) for one deterministic monitor, uniformly over partial
queries whose frozen history has the cover in (4.4). -/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Classical ENNReal
namespace Capacity.Paper62

def localizedMonitorCover {d : ℕ} (F : Set (Space d)) (o x : Space d) (R s smin : ℝ) : Prop :=
  ∀ v ∈ F ∩ ball x (s+3*unitVolumeRadius d+3), ∀ u : ℝ, 1 ≤ u →
    ∃ J : Finset (Space d), (F ∩ ball o (2.7006*R)) ∩ ball v u ⊆ ⋃ z ∈ J, ball z 1 ∧
      (J.card:ℝ) ≤ (5000000*Real.sqrt d)^(8*d)*(max smin (max s (u+2)))^6

namespace ProtectedPolicy
variable {d : ℕ} {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
  {μ : Measure Ω} {cfg : Ω → Configuration d}

def localizedMonitorExceedance (o : Space d) (R : ℝ) (π : ProtectedPolicy d (ball o (4*R)) E)
    (cfg : Ω → Configuration d) (x : Space d) (s smin a : ℝ) : Set (E × Ω) :=
  {z | ∃ (n : ℕ) (l : ℝ), protectedCount (π.queryTrace z.1 (cfg z.2)) n (ball o R) ≤ ⌈R^2*(Real.log R)^3⌉₊ ∧
    l ∈ Icc 0 ((π.queryTrace z.1 (cfg z.2) n).radius:ℝ) ∧
    localizedMonitorCover (π.partialHistory z.1 (cfg z.2) n l) o x R s smin ∧
    a < π.partialMonitorMass z.1 (cfg z.2) n l (ball x s)}

private theorem localized_monitor_mass_bound (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg)
    (hd : 25 ≤ d) (o : Space d) {R : ℝ} (π : ProtectedPolicy d (ball o (4*R)) E)
    (ν : Measure E) [IsProbabilityMeasure ν] (x : Space d) {s smin c w a : ℝ} (hlog : 1 ≤ Real.log R)
    (cp : 1 ≤ c) (wp : 0 ≤ w) (ss : 0 < s) (sR : s ≤ R)
    (inside : ball x (s+3*unitVolumeRadius d+3) ⊆ ball o (4*R)) {m H : ℕ} (hm : m < H/2) (ev : Even H)
    (frozen : ∀ F : Set (Space d), MeasurableSet F → localizedMonitorCover F o x R s smin →
      volume (F ∩ ball x (s+3*unitVolumeRadius d+3)) ≤
      ENNReal.ofReal w*unbufferedEscapeCapacity μ cfg (ball o (4*R)) (ball o R) x s F m H)
    (cost : let u := c*(Real.log R)^3
            let b := 200*m*(1+(⌈R^2*(Real.log R)^3⌉₊:ℝ)/H+u)*(1+Real.log (2+volume.real (ball x (2*s))))
            2*Real.exp (5*Real.sqrt d)*(Real.exp 1*w*b+u+1) ≤ a) :
    (ν.prod μ) (π.localizedMonitorExceedance o R cfg x s smin a) ≤ ENNReal.ofReal ((30*d*Real.log R+1)*Real.exp (-(c*(Real.log R)^3))) := by
  let u := c*(Real.log R)^3
  have p := π.monitor_mass_capacity_tail hp hc (by omega) o R ν x s inside hm ev ⌈R^2*(Real.log R)^3⌉₊
    (one_le_mul_of_one_le_of_one_le cp (one_le_pow₀ hlog) : 1 ≤ u) wp
  apply (measure_mono ?_).trans (p.trans (ENNReal.ofReal_le_ofReal ?_))
  · rintro z ⟨n,l,sp,hl,cover,cross⟩
    exact ⟨n,l,sp,hl,frozen _ (isClosed_prospectiveSweep ..).measurableSet cover,cost.trans_lt cross⟩
  · apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    linarith [monitor_log_volume hd x ss sR hlog]

private theorem monitor_cutoff_cost (d : ℕ) (hd : 0 < d) {s : ℝ} (hs : 1 ≤ s) :
    (⌊(1/4096)*s^2/d⌋₊:ℝ)+1 ≤ 2*s^2 := by
  have one : (1:ℝ) ≤ d := by exact_mod_cast hd
  have a := (Nat.floor_le (show 0 ≤ (1/4096:ℝ)*s^2/d by positivity)).trans (div_le_self (by positivity) one)
  linarith [one_le_pow₀ hs (n:=2)]


/-- The small-family estimate (4.5) at every localized partial query before spend. -/
theorem small_monitor_mass_tail.{u,v} {c : ℝ} (cp : 1 ≤ c) :
    ∃ C A h₀ : ℝ, 0 < C ∧ 0 < A ∧ 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α : ℝ, 0 < α → 20*α < h₁ → ∀ h A₀ : ℝ, 0 < h → h ≤ A₀ → ∀ᶠ d : ℕ in atTop,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → Measurable cfg → ∀ {E : Type v} [MeasurableSpace E] (o x : Space d) {R s : ℝ},
      Real.exp (2*A₀*d) ≤ R → 100*R^2 ≤ baseHorizon α d → Real.exp (h*d) ≤ s → s ≤ 2*Real.exp (A₀*d) → dist x o ≤ R+4*(R/d) →
      ∀ (π : ProtectedPolicy d (ball o (4*R)) E) (ν : Measure E) [IsProbabilityMeasure ν],
      (ν.prod μ) (π.localizedMonitorExceedance o R cfg x s (Real.exp (A₀*d))
        (A*Real.exp (5*Real.sqrt d)*s^(4+C/(d:ℝ))*((d:ℝ)*Real.log R)^6)) ≤
      ENNReal.ofReal ((30*d*Real.log R+1)*Real.exp (-(c*(Real.log R)^3))) := by
  obtain ⟨C,K,h₀,Cp,Kp,hp₀,capacity⟩ := small_radius_last_exit_capacity.{u}
  obtain ⟨A,Ap,cost⟩ := monitor_mass_cost cp Kp.le Cp.le
  refine ⟨C,A,h₀,Cp,Ap,hp₀,?_⟩
  intro h₁ hp₁ hsmall α hα hαle h A₀ hh hA
  filter_upwards [capacity h₁ hp₁ hsmall α hα hαle h A₀ hh hA,small_route_scales hh hA,
    eventually_ge_atTop 25] with d capacity scales hd
  intro Ω _ μ cfg hp hc E _ o x R s hR hN hlo hhi center π ν _
  have sc := scales hR hN hlo hhi
  let T := ⌊(1/4096)*s^2/d⌋₊
  let m := ⌈40*s^2⌉₊
  let H := 2*⌈(R/d)^2⌉₊
  have dr : (25:ℝ) ≤ d := by exact_mod_cast hd
  have d1 : (1:ℝ) ≤ d := by linarith
  have hs : 1 ≤ s := (Real.one_le_exp (mul_nonneg hh.le (Nat.cast_nonneg d))).trans hlo
  have dR : (d:ℝ) ≤ R := by linarith [sc.step_radius]
  have lg : 1 ≤ Real.log R := (Real.le_log_iff_exp_le sc.radius).mpr (by linarith [Real.exp_one_lt_three])
  have sR : s ≤ R := by linarith [sc.start_radius,unitVolumeRadius_pos d,div_le_self sc.radius.le d1]
  have inside : ball x (s+3*unitVolumeRadius d+3) ⊆ ball o (4*R) := by
    intro y hy
    apply mem_ball.mpr
    have rd : R/d ≤ R/25 := div_le_div_of_nonneg_left sc.radius.le (by norm_num) dr
    linarith [dist_triangle y x o,mem_ball.mp hy,sc.start_radius,sc.radius]
  let w := K*(1)*((T:ℝ)+1)*s^(C/(d:ℝ))
  have mb : (m:ℝ) ≤ 41*s^2 := by
    have up := Nat.ceil_lt_add_one (show 0 ≤ 40*s^2 by positivity)
    dsimp only [m]
    linarith [one_le_pow₀ hs (n:=2)]
  have dur : (R/d)^2 ≤ H := by
    exact sc.terminal_start.trans (Nat.cast_le.mpr (Nat.div_le_self H 2))
  apply localized_monitor_mass_bound hp hc hd o π ν x lg cp (show 0 ≤ w by dsimp [w]; positivity) sc.testRadius sR inside
    sc.avoidance_before_half (even_two_mul _) ?_ ?_
  · intro F mF cover
    have estimate := capacity hp o x F mF hR hN hlo hhi center cover
    change volume _ ≤ ENNReal.ofReal w*_ 
    dsimp only [w]
    rw [ENNReal.ofReal_mul (show 0 ≤ K*(1)*((T:ℝ)+1) by positivity),
      ENNReal.ofReal_mul (show 0 ≤ K*(1) by positivity),ENNReal.ofReal_add (Nat.cast_nonneg T) (by norm_num),ENNReal.ofReal_natCast,ENNReal.ofReal_one]
    simpa only [mul_one] using estimate
  · simpa only [w,mul_one] using cost hd x hs sR dR lg (le_refl 1) (monitor_cutoff_cost d sc.dimension hs) mb dur


/-- The large-family estimate (4.5) at every localized partial query before spend. -/
theorem large_monitor_mass_tail.{u,v} {c : ℝ} (cp : 1 ≤ c) :
    ∃ B C A h₀ : ℝ, 0 < B ∧ 0 < C ∧ 0 < A ∧ 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α : ℝ, 0 < α → 20*α < h₁ → ∀ h A₀ : ℝ, 0 < h → h ≤ A₀ → ∀ᶠ d : ℕ in atTop,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → Measurable cfg → ∀ {E : Type v} [MeasurableSpace E] (o x : Space d) {R s : ℝ},
      Real.exp (A₀*d) ≤ s → 1000*s ≤ R → 100*R^2 ≤ baseHorizon α d → dist x o ≤ 2.7*R →
      ∀ (π : ProtectedPolicy d (ball o (4*R)) E) (ν : Measure E) [IsProbabilityMeasure ν],
      (ν.prod μ) (π.localizedMonitorExceedance o R cfg x s (Real.exp (A₀*d))
        (A*Real.exp (5*Real.sqrt d)*Real.exp (B*d)*s^(4+C/(d:ℝ))*((d:ℝ)*Real.log R)^6)) ≤
      ENNReal.ofReal ((30*d*Real.log R+1)*Real.exp (-(c*(Real.log R)^3))) := by
  obtain ⟨B,C,K,h₀,Bp,Cp,Kp,hp₀,capacity⟩ := large_radius_last_exit_capacity.{u}
  obtain ⟨A,Ap,cost⟩ := monitor_mass_cost cp Kp.le Cp.le
  refine ⟨B,C,A,h₀,Bp,Cp,Ap,hp₀,?_⟩
  intro h₁ hp₁ hsmall α hα hαle h A₀ hh hA
  filter_upwards [capacity h₁ hp₁ hsmall α hα hαle h A₀ hh hA,large_route_scales hh,
    eventually_ge_atTop 25] with d capacity scales hd
  intro Ω _ μ cfg hp hc E _ o x R s hlo ratio hN center π ν _
  have slow := (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg d))).trans hlo
  have sc := scales slow ratio hN
  let T := ⌊(1/4096)*s^2/d⌋₊
  let m := ⌈40*s^2/d⌉₊
  let H := 2*⌈R^2/d⌉₊
  have dr : (25:ℝ) ≤ d := by exact_mod_cast hd
  have d1 : (1:ℝ) ≤ d := by linarith
  have hs : 1 ≤ s := (Real.one_le_exp (mul_nonneg hh.le (Nat.cast_nonneg d))).trans slow
  have dR : (d:ℝ) ≤ R := by linarith [sc.step_radius]
  have lg : 1 ≤ Real.log R := (Real.le_log_iff_exp_le sc.radius).mpr (by linarith [Real.exp_one_lt_three])
  have sR : s ≤ R := by linarith [sc.testRadius]
  have inside : ball x (s+3*unitVolumeRadius d+3) ⊆ ball o (4*R) := by
    intro y hy
    apply mem_ball.mpr
    linarith [dist_triangle y x o,mem_ball.mp hy,sc.start_slack,sc.radius]
  let w := K*(Real.exp (B*d))*((T:ℝ)+1)*s^(C/(d:ℝ))
  have mb : (m:ℝ) ≤ 41*s^2 := by
    have up := Nat.ceil_lt_add_one (show 0 ≤ 40*s^2/d by positivity)
    dsimp only [m]
    linarith [one_le_pow₀ hs (n:=2),div_le_self (show 0 ≤ 40*s^2 by positivity) d1]
  have dur : (R/d)^2 ≤ H := by
    have lower := Nat.le_ceil (R^2/d)
    have div1 := div_le_self (show 0 ≤ R^2/d by positivity) d1
    rw [div_pow,pow_two (d:ℝ),← div_div]
    dsimp only [H]; push_cast; linarith [div_nonneg (sq_nonneg R) (Nat.cast_nonneg d)]
  apply localized_monitor_mass_bound hp hc hd o π ν x lg cp (show 0 ≤ w by dsimp [w]; positivity) sc.testRadius sR inside
    sc.avoid_lt_half (even_two_mul _) ?_ ?_
  · intro F mF cover
    have estimate := capacity hp o x F mF hlo ratio hN center cover
    change volume _ ≤ ENNReal.ofReal w*_ 
    dsimp only [w]
    rw [ENNReal.ofReal_mul (show 0 ≤ K*(Real.exp (B*d))*((T:ℝ)+1) by positivity),
      ENNReal.ofReal_mul (show 0 ≤ K*(Real.exp (B*d)) by positivity),ENNReal.ofReal_add (Nat.cast_nonneg T) (by norm_num),ENNReal.ofReal_natCast,ENNReal.ofReal_one]
    exact estimate
  · exact cost hd x hs sR dR lg (Real.one_le_exp (mul_nonneg Bp.le (Nat.cast_nonneg d))) (monitor_cutoff_cost d sc.dimension hs) mb dur

end ProtectedPolicy
end Capacity.Paper62
