import Paper62.FirstCrossingLocalization
import Paper62.MonitorCrossingThreshold
import Paper62.BaseMonitorFamilies

/-! Strategy-uniform exclusion of a first crossing in both base monitor families. -/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Classical ENNReal
namespace Capacity.Paper62.ProtectedPolicy

def monitorCrossing {d : ℕ} {E Ω : Type*} [MeasurableSpace E] (o : Space d) (R : ℝ)
    (π : ProtectedPolicy d (ball o (4*R)) E) (cfg : Ω → Configuration d) (tests : Finset (Space d × ℝ × ℝ)) : Set (E × Ω) :=
  {z | ∃ (n : ℕ) (t : ℝ), protectedCount (π.queryTrace z.1 (cfg z.2)) n (ball o R) ≤ ⌈R^2*(Real.log R)^3⌉₊ ∧
    t ∈ Icc 0 ((π.queryTrace z.1 (cfg z.2) n).radius:ℝ) ∧
    ∃ p ∈ tests, p.2.2 ≤ π.partialMonitorMass z.1 (cfg z.2) n t (ball p.1 p.2.1)}

private theorem base_monitor_union {d : ℕ} {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (o : Space d) {R s₀ sb C₀ : ℝ} (π : ProtectedPolicy d (ball o (4*R)) E) (cfg : Ω → Configuration d)
    (P : Measure (E × Ω)) (hd : 25 ≤ d) (slo : 50 ≤ s₀) (order : s₀ ≤ sb) (top : 2000*sb ≤ R)
    (lg : (d:ℝ) ≤ Real.log R) (hC : 0 ≤ C₀) (init : 1 ≤ Real.exp (-C₀*d)*sb^6)
    (F : MonitorFamily d o (2.7*R) (s₀/50) sb (R/1000))
    (S : MonitorFamily d o (R+4*(R/d)) (s₀/50) s₀ (2*sb))
    (a b : ℝ → ℝ)
    (large : ∀ p ∈ F.tests (Real.exp (-C₀*d)), a p.2.1 < p.2.2 ∧
      P (π.localizedMonitorExceedance o R cfg p.1 p.2.1 sb (a p.2.1)) ≤ ENNReal.ofReal ((30*d*Real.log R+1)*Real.exp (-(Real.log R)^3)))
    (small : ∀ p ∈ S.tests (1/10000), b p.2.1 < p.2.2 ∧
      P (π.localizedMonitorExceedance o R cfg p.1 p.2.1 sb (b p.2.1)) ≤ ENNReal.ofReal ((30*d*Real.log R+1)*Real.exp (-(Real.log R)^3))) :
    P (π.monitorCrossing o R cfg (F.tests (Real.exp (-C₀*d)) ∪ S.tests (1/10000))) ≤ ENNReal.ofReal (Real.exp (-2*(Real.log R)^2)) := by
  let I := F.tests (Real.exp (-C₀*d))
  let J := S.tests (1/10000)
  let tests := I ∪ J
  let val (p : Space d × ℝ × ℝ) := if p ∈ I then a p.2.1 else b p.2.1
  let bad (p : Space d × ℝ × ℝ) := π.localizedMonitorExceedance o R cfg p.1 p.2.1 sb (val p)
  let e := (30*d*Real.log R+1)*Real.exp (-(Real.log R)^3)
  have dr : (25:ℝ) ≤ d := by exact_mod_cast hd
  have rp : 0 < R := by linarith
  have r25 : R/d ≤ R/25 := div_le_div_of_nonneg_left rp.le (by norm_num) dr
  have centers : R+4*(R/d) ≤ 2.7*R := by linarith
  have lpos : 0 ≤ Real.log R := by linarith
  have ep : 0 ≤ e := by dsimp [e]; positivity
  have cases' (p) (hp : p ∈ tests) : val p < p.2.2 ∧ P (bad p) ≤ ENNReal.ofReal e := by
    by_cases h : p ∈ I
    · simpa only [bad,val,if_pos h] using large p h
    · simpa only [bad,val,if_neg h] using small p ((Finset.mem_union.mp hp).resolve_left h)
  have extraInit (p) (hp : p ∈ J) : 1 ≤ p.2.2 := by
    obtain ⟨_,hs,eq⟩ := S.test_spec hp
    have lower := (S.range _ hs).1
    rw [eq]
    have pow := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤50) (slo.trans lower) 6
    norm_num at pow; linarith
  have extraClear (p) (hp : p ∈ J) (x) (hx : x ∈ ball p.1 p.2.1) : closedBall x 1 ⊆ ball o (4*R) := by
    obtain ⟨hz,hs,_⟩ := S.test_spec hp
    intro y hy
    apply mem_ball.mpr
    linarith [mem_closedBall.mp hy,mem_ball.mp hx,mem_closedBall.mp (S.core hz),(S.range _ hs).2,dist_triangle y x o,dist_triangle x p.1 o]
  have region (p) (hp : p ∈ tests) : 0 ≤ p.2.1 ∧ ∃ y ∈ closedBall o (2.7*R), dist p.1 y ≤ s₀/50 := by
    rcases Finset.mem_union.mp hp with f|s
    · obtain ⟨hz,hs,_⟩ := F.test_spec f
      exact ⟨by linarith [(F.range _ hs).1],p.1,F.core hz,by rw [dist_self]; linarith⟩
    · obtain ⟨hz,hs,_⟩ := S.test_spec s
      exact ⟨by linarith [(S.range _ hs).1],p.1,(closedBall_subset_closedBall centers) (S.core hz),by rw [dist_self]; linarith⟩
  have sub : π.monitorCrossing o R cfg tests ⊆ ⋃ p ∈ tests, bad p :=
    π.crossing_implies_localized_exceedance hd o cfg F.centers F.radii J (by linarith) (by linarith) (by linarith)
      hC F.core F.grid F.last F.range F.scales init extraInit extraClear val (fun p hp => (cases' p hp).1) region
  have ci := F.tests_card (Real.exp (-C₀*d)) (by linarith : 7 ≤ R) (by linarith) (by positivity) le_rfl (by linarith) (by positivity) (by linarith)
  have cj := S.tests_card (1/10000) (by linarith : 7 ≤ R) (by linarith) (by positivity) centers (by linarith) (by linarith) (by linarith)
  have number : (tests.card:ℝ) ≤ 8*R^(2*d+1) := by
    have n := (Nat.cast_le (α:=ℝ)).mpr (Finset.card_union_le I J)
    rw [Nat.cast_add] at n
    change (I.card:ℝ) ≤ _ at ci
    change (J.card:ℝ) ≤ _ at cj
    change ((I ∪ J).card:ℝ) ≤ _
    linarith
  calc
    _ ≤ ∑ p ∈ tests, P (bad p) := (measure_mono sub).trans (measure_biUnion_finset_le ..)
    _ ≤ ∑ _p ∈ tests, ENNReal.ofReal e := Finset.sum_le_sum fun p hp => (cases' p hp).2
    _ = ENNReal.ofReal ((tests.card:ℝ)*e) := by rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]; simp
    _ ≤ _ := ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right number ep).trans (monitor_family_failure rp lg (by linarith)))

/-- Both deterministic monitor families stay below their thresholds through the spend budget,
except on an event of probability at most exp(-2 log² R), uniformly over admissible controllers. -/
theorem base_monitor_crossing_tail.{u,v} {C₀ : ℝ} (hC : 0 ≤ C₀) :
    ∃ A₀ h₀ : ℝ, 1 ≤ A₀ ∧ 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ h α : ℝ, 0 < h → h ≤ 1 → 0 < α → 20*α < h₁ → 6*α < h/4 → ∀ᶠ d : ℕ in atTop,
      ∀ (o : Space d) {R : ℝ}, Real.exp (2*A₀*d) ≤ R → 100*R^2 ≤ baseHorizon α d →
      let s₀ := Real.exp (h*d)
      let sb := Real.exp (A₀*d)
      ∃ F : MonitorFamily d o (2.7*R) (s₀/50) sb (R/1000),
      ∃ S : MonitorFamily d o (R+4*(R/d)) (s₀/50) s₀ (2*sb),
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → Measurable cfg → ∀ {E : Type v} [MeasurableSpace E]
      (π : ProtectedPolicy d (ball o (4*R)) E) (ν : Measure E) [IsProbabilityMeasure ν],
      (ν.prod μ) (π.monitorCrossing o R cfg (F.tests (Real.exp (-C₀*d)) ∪ S.tests (1/10000))) ≤
        ENNReal.ofReal (Real.exp (-2*(Real.log R)^2)) := by
  obtain ⟨B,C,K,b,Bp,Cp,Kp,bp,big⟩ := large_monitor_mass_tail.{u,v} (le_refl (1:ℝ))
  obtain ⟨C',K',b',Cp',Kp',bp',small⟩ := small_monitor_mass_tail.{u,v} (le_refl (1:ℝ))
  let A₀ := B+C₀+3
  have A1 : 1 ≤ A₀ := by dsimp [A₀]; linarith
  refine ⟨A₀,min b b',A1,lt_min bp bp',?_⟩
  intro h₁ hp₁ h₁max h α hh h1 hα hαle agap
  have hA := h1.trans A1
  have Ap : 0 < A₀ := by linarith
  have grow := Real.tendsto_exp_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop hh)
  filter_upwards [big h₁ hp₁ (h₁max.trans (min_le_left ..)) α hα hαle h A₀ hh hA,
    small h₁ hp₁ (h₁max.trans (min_le_right ..)) α hα hαle h A₀ hh hA,
    monitor_below_crossing_threshold (A:=K) (C:=C) (B:=B) (C₀:=C₀) (α:=α) (η:=1) Kp (by norm_num) Ap (by dsimp [A₀]; linarith),
    monitor_below_crossing_threshold (A:=K') (C:=C') (B:=0) (C₀:=0) (α:=α) (η:=1/10000) Kp' (by norm_num) hh (by linarith),
    grow.eventually_ge_atTop 2000,eventually_ge_atTop 25] with d big small absorb absorb' scale hd
  intro o R hR hN s₀ sb
  have dp : 0 < d := by omega
  have dr := Nat.cast_nonneg (α:=ℝ) d
  change 2000 ≤ s₀ at scale
  have order : s₀ ≤ sb := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hA dr)
  have sq : sb^2 ≤ R := by
    change (Real.exp (A₀*d))^2 ≤ R
    rw [← Real.exp_nat_mul]
    exact (show (2:ℕ)*(A₀*(d:ℝ)) = 2*A₀*d by push_cast; ring) ▸ hR
  have top : 2000*sb ≤ R := by nlinarith [mul_le_mul_of_nonneg_right (scale.trans order) (show 0 ≤ sb by linarith)]
  have rp : 0 < R := by linarith
  have lg : (d:ℝ) ≤ Real.log R := by
    have q := (Real.le_log_iff_exp_le rp).mpr hR
    linarith [mul_le_mul_of_nonneg_right A1 dr]
  have lu : Real.log R ≤ Real.exp (α*d) := by
    apply (Real.log_le_iff_le_exp rp).mpr
    nlinarith only [hN,(baseHorizon_spec α d).2,mul_nonneg rp.le (show 0 ≤ R-1 by linarith)]
  have init : 1 ≤ Real.exp (-C₀*d)*sb^6 := by
    dsimp only [sb]; rw [← Real.exp_nat_mul,← Real.exp_add]
    apply Real.one_le_exp
    have pos : 0 ≤ -C₀+6*A₀ := by dsimp [A₀]; linarith
    push_cast; linarith only [mul_nonneg pos dr]
  obtain ⟨F⟩ := exists_monitor_family dp o (show 0 ≤ 2.7*R by positivity) (show 0 < s₀/50 by linarith)
    (show 0 < sb by linarith) (show sb ≤ R/1000 by linarith)
  obtain ⟨S⟩ := exists_monitor_family dp o (show 0 ≤ R+4*(R/d) by positivity) (show 0 < s₀/50 by linarith)
    (show 0 < s₀ by linarith) (show s₀ ≤ 2*sb by linarith)
  refine ⟨F,S,?_⟩
  intro Ω _ μ cfg hp hc E _ π ν _
  let a (s : ℝ) := K*Real.exp (5*Real.sqrt d)*Real.exp (B*d)*s^(4+C/(d:ℝ))*((d:ℝ)*Real.log R)^6
  let b (s : ℝ) := K'*Real.exp (5*Real.sqrt d)*s^(4+C'/(d:ℝ))*((d:ℝ)*Real.log R)^6
  apply base_monitor_union o π cfg (ν.prod μ) hd (by linarith) order top lg hC init F S a b
  · intro p hp'
    obtain ⟨hz,hs,eq⟩ := F.test_spec hp'
    obtain ⟨lower,upper⟩ := F.range _ hs
    refine ⟨?_,?_⟩
    · rw [eq]
      simpa only [one_mul] using absorb lower (dr.trans lg) lu
    · simpa only [one_mul] using big hp hc o p.1 lower (by linarith : 1000*p.2.1 ≤ R) hN (mem_closedBall.mp (F.core hz)) π ν
  · intro p hp'
    obtain ⟨hz,hs,eq⟩ := S.test_spec hp'
    obtain ⟨lower,upper⟩ := S.range _ hs
    refine ⟨?_,?_⟩
    · rw [eq]
      simpa only [neg_zero,zero_mul,Real.exp_zero,mul_one] using absorb' lower (dr.trans lg) lu
    · simpa only [one_mul] using small hp hc o p.1 hR hN lower upper (mem_closedBall.mp (S.core hz)) π ν

end Capacity.Paper62.ProtectedPolicy
