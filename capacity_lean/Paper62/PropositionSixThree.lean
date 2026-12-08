import Paper62.HeavyBallFirstCrossing
import Paper62.HeavyBallMonitorPrice
import Paper62.HeavyBallMonitorUnion
import Paper62.BaseWindow

/-! Proposition 6.3. Large heavy balls before the regional spending cutoff. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped ENNReal Classical
namespace Capacity.Paper62

/-- Complement of the manuscript's large-ball event. Query count zero represents
the initial history, and completing the last spending query is included. -/
def failedLargeBall {d : ℕ} (o : Space d) (R r : ℝ) : Set (ℕ → ProtectedQuery d) :=
  {tr | ∃ j : ℕ, (∀ k<j, protectedCount tr k (ball o R)<⌈R^2*(Real.log R)^3⌉₊) ∧
    ∃ w ∈ closedBall o (1.5*R), ∃ s ∈ Icc r R,
      ENNReal.ofReal (s^6)<protectedMass (ball o (4*R)) tr j (ball w s)}

namespace ProtectedPolicy

theorem failedLargeBall_subset_partial {d : ℕ} {E Ω : Type*} [MeasurableSpace E] (o : Space d)
    (R r : ℝ) (π : ProtectedPolicy d (ball o (4*R)) E) (cfg : Ω → Configuration d) :
    {z : E × Ω | π.queryTrace z.1 (cfg z.2) ∈ failedLargeBall o R r} ⊆ π.largeBallExceedance o R r cfg := by
  rintro z ⟨j,spend,w,hw,s,hs,bad⟩
  cases j with
  | zero => simp [protectedMass,protectedHistory,protectedCount] at bad
  | succ j =>
    rw [π.completed_monitor_mass] at bad
    exact ⟨j,_,(spend j (by omega)).le,⟨NNReal.coe_nonneg _,le_rfl⟩,w,hw,s,hs,lt_of_not_ge
      (fun h => bad.not_ge (ENNReal.ofReal_le_ofReal h))⟩

end ProtectedPolicy

/-- The $e^{-3\log^3 R}$ bound holds for every induction index above the base,
uniformly over protected plays. The stronger first bound includes every partial
query before spend. The second bound is on the completed-query event of the paper. -/
theorem proposition_six_three.{u,v} :
    ∃ a h₀ : ℝ, 0<a ∧ 0<h₀ ∧ ∀ h₁ : ℝ, 0<h₁ → h₁≤h₀ →
      ∀ α A h : ℝ, 0<α → 20*α<h₁ → 0≤A → 0<h → 6*h<Real.log 1.02 →
      ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, baseHorizon α d<n →
      let R := ⌊Real.sqrt n/10⌋₊
      let γ := 1/(10*((d:ℝ)+a+1))
      let ε := γ/100
      let δ := ε/(10*((d:ℝ)+1))
      let r := ⌈(R:ℝ)^δ⌉₊
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → Measurable cfg →
      (∀ j ∈ Finset.Ioc (d^100) (n-1), poissonGreedyLaw μ cfg 0 {Y | ‖Y j‖≤(j:ℝ)^(1/4:ℝ)} ≤ ENNReal.ofReal (((j:ℝ)^10)⁻¹)) →
      earlierCoreWindows μ cfg (baseHorizon α d) n A (Real.exp (h*d)) ε δ →
      ∀ (o : Space d) {E : Type v} [MeasurableSpace E] (π : ProtectedPolicy d (ball o (4*(R:ℝ))) E)
        (ν : Measure E) [IsProbabilityMeasure ν],
      (ν.prod μ) (π.largeBallExceedance o R r cfg) ≤ ENNReal.ofReal (Real.exp (-3*(Real.log R)^3)) ∧
      (ν.prod μ) {z | π.queryTrace z.1 (cfg z.2) ∈ failedLargeBall o R r} ≤ ENNReal.ofReal (Real.exp (-3*(Real.log R)^3)) := by
  obtain ⟨G,C,a,h₀,Gp,Cp,ap,hp,test⟩ := ProtectedPolicy.heavy_ball_protected_monitor.{u,v}
  refine ⟨a,h₀,ap,hp,?_⟩
  intro h₁ h1 small α A h pos sep hA hpos gap
  let C₀ := Real.log (108001*729)
  have c0 : 0≤C₀ := Real.log_nonneg (by norm_num)
  filter_upwards [test h₁ h1 small α A a h pos sep hA ap.le hpos gap,
    heavy_ball_monitor_scales pos ap.le (100*(2000+G+C+C₀)),eventually_ge_atTop 100] with d monitor scales hd
  intro n beyond R γ ε δ r Ω _ μ _ cfg poisson hc prior windows o E _ π ν _
  have dr : (100:ℝ)≤d := by exact_mod_cast hd
  have d1 : (1:ℝ)≤d := by linarith only [dr]
  have dp := zero_lt_one.trans_le d1
  have ep : (1/(1000*((d:ℝ)+a+1)))=ε := by dsimp only [ε,γ]; field_simp; ring
  obtain ⟨r2,ratio,bounds⟩ := scales n beyond
  change 2≤(r:ℝ) at r2
  change 1000*(r:ℝ)≤R at ratio
  have rr : (r:ℝ)≤R := by linarith only [r2,ratio]
  have rp : 0<(R:ℝ) := by linarith only [r2,rr]
  let L := Real.log R
  have dim : 100*(d:ℝ)^2≤L := by
    have p := (bounds R rr le_rfl).1
    nlinarith only [p,pow_le_pow_right₀ d1 (by decide : 3≤8),mul_le_mul_of_nonneg_right dr (sq_nonneg (d:ℝ))]
  have big : 7≤(R:ℝ) := by linarith only [ratio,r2]
  have L1 : 1≤L := by nlinarith only [dim,one_le_pow₀ d1 (n:=2)]
  let u := 10*L^3
  have u1 : 1≤u := by dsimp only [u]; nlinarith only [one_le_pow₀ L1 (n:=3)]
  have h0 := (bounds r le_rfl rr).2.1
  have init : 1≤Real.exp (-C₀*d)*(r:ℝ)^6 := by
    rw [← Real.exp_log (by linarith only [r2] : 0<(r:ℝ)),← Real.exp_nat_mul,← Real.exp_add]
    apply Real.one_le_exp
    have dd4 := le_self_pow₀ d1 (by decide : 4≠0)
    push_cast
    nlinarith only [h0,mul_le_mul_of_nonneg_left dd4 c0,mul_nonneg Gp.le (pow_nonneg dp.le 4),
      mul_nonneg Cp.le (pow_nonneg dp.le 4),mul_nonneg c0 (pow_nonneg dp.le 4),pow_nonneg dp.le 4]
  obtain ⟨F⟩ := exists_monitor_family (by omega : 0<d) o (by positivity : 0≤2.7*(R:ℝ)) (by norm_num : (0:ℝ)<1)
    (by linarith only [r2] : 0<(r:ℝ)) (by linarith only [ratio] : (r:ℝ)≤R/1000)
  have mesh : 1≤(r:ℝ)/50 := by
    have h := ((bounds r le_rfl rr).1.trans (Real.log_le_sub_one_of_pos (by linarith only [r2] : 0<(r:ℝ))))
    nlinarith only [h,dr,le_self_pow₀ d1 (by decide : 8≠0)]
  let tests := F.tests (Real.exp (-C₀*d))
  let H := 2*⌈(R:ℝ)^2/d⌉₊
  let K := ⌈(R:ℝ)^2*L^3⌉₊
  let w (s : ℝ) := (512:ℝ)^d*s^2*(s^γ)^d/(Real.exp (-G*d)*(Real.exp (-C*(d:ℝ)^4)*(s^γ)^(-a)))
  let bound (s : ℝ) := Real.exp 1*w s*(Real.exp (20*d*Real.log (2*d))*(⌈40*s^2/d⌉₊:ℝ)*(1+(K:ℝ)/H+u)*Real.log (2*s))+u
  have united := heavy_ball_monitor_union (d:=d) (by omega) rp dim
  have priced (p : Space d × ℝ × ℝ) (hp : p∈tests) :
      bound p.2.1<p.2.2 ∧ (ν.prod μ) (π.bufferedMonitorExceedance o R cfg p.1 p.2.1 (bound p.2.1))≤ENNReal.ofReal (Real.exp (-6*L^3)) := by
    obtain ⟨hz,hs,eq⟩ := F.test_spec hp
    obtain ⟨lo,hi⟩ := F.range _ hs
    have ss : 1<p.2.1 := by linarith only [lo,r2]
    have sr : 1000*p.2.1≤R := by linarith only [hi]
    have parent : p.2.1≤R := by linarith only [sr,ss]
    obtain ⟨_,pay,loglog⟩ := bounds p.2.1 lo parent
    refine ⟨?_,?_⟩
    · rw [eq]; exact heavy_ball_monitor_price (by omega) ss sr Gp.le Cp.le ap.le c0 pay loglog
    · have prob := monitor n beyond p.2.1 (by rwa [ep]) sr poisson hc prior (by rwa [ep]) o p.1
        (mem_closedBall.mp (F.core hz)) π ν u u1
      exact prob.trans (ENNReal.ofReal_le_ofReal (united.1 _ ss.le parent))
  have member := π.large_ball_first_crossing (by omega) o cfg F r2 mesh (le_refl C₀) init bound (fun p hp => (priced p hp).1)
  have num := F.tests_card (Real.exp (-C₀*d)) big (by norm_num) (by positivity) le_rfl (by linarith only [r2])
    (by positivity) (by linarith only [rp])
  have result : (ν.prod μ) (π.largeBallExceedance o R r cfg)≤ENNReal.ofReal (Real.exp (-3*L^3)) := calc
    _ ≤ ∑ p ∈ tests, (ν.prod μ) (π.bufferedMonitorExceedance o R cfg p.1 p.2.1 (bound p.2.1)) :=
      (measure_mono member).trans (measure_biUnion_finset_le ..)
    _ ≤ ∑ _p ∈ tests, ENNReal.ofReal (Real.exp (-6*L^3)) := Finset.sum_le_sum fun p hm => (priced p hm).2
    _ = ENNReal.ofReal ((tests.card:ℝ)*Real.exp (-6*L^3)) := by rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]; simp
    _ ≤ _ := ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right num (Real.exp_pos _).le).trans united.2)
  exact ⟨result,(measure_mono (π.failedLargeBall_subset_partial o R r cfg)).trans result⟩

end Capacity.Paper62
