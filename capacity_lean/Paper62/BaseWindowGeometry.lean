import Paper62.BaseMonitorFamilies
import Paper62.StoppedLocalization

/-! All-radius relaxation and the jump test inside the base windows. -/
noncomputable section
open MeasureTheory Set Metric
open scoped Classical ENNReal
namespace Capacity.Paper62.ProtectedPolicy
variable {d : ℕ} {E : Type*} [MeasurableSpace E] {o : Space d} {R s₀ sb C₀ : ℝ}

private theorem partial_mass_ball_mono {D : Set (Space d)} (π : ProtectedPolicy d D E) (e : E) (q : Configuration d)
    (n : ℕ) (l : ℝ) {x y : Space d} {r t : ℝ} (sub : ball x r ⊆ ball y t) :
    π.partialMonitorMass e q n l (ball x r) ≤ π.partialMonitorMass e q n l (ball y t) := by
  let tr := π.queryTrace e q
  let μ := historyMassMeasure (π.partialHistory e q n l) tr (if l = (tr n).radius then n+1 else n)
  have bound : μ (ball x r) ≤ μ (ball y t) := measure_mono sub
  rw [show μ (ball x r) = _ from π.partial_mass_ball e q n l x r,show μ (ball y t) = _ from π.partial_mass_ball e q n l y t] at bound
  exact (ENNReal.ofReal_le_ofReal_iff (by unfold partialMonitorMass; positivity)).mp bound

theorem base_window_relaxation (hd : 25 ≤ d) (π : ProtectedPolicy d (ball o (4*R)) E) (e : E) (q : Configuration d)
    (n : ℕ) (l : ℝ) (F : MonitorFamily d o (2.7*R) (s₀/50) sb (R/1000))
    (S : MonitorFamily d o (R+4*(R/d)) (s₀/50) s₀ (2*sb))
    (slo : 2 ≤ s₀) (order : s₀ ≤ sb) (top : sb ≤ R/1000) (hC : Real.log (108001*729) ≤ C₀)
    (good : ∀ p ∈ F.tests (Real.exp (-C₀*d)) ∪ S.tests (1/10000),
      π.partialMonitorMass e q n l (ball p.1 p.2.1) ≤ p.2.2) :
    ∀ w : Space d, dist w o ≤ R+R/d → ∀ s ∈ Icc s₀ R, π.partialMonitorMass e q n l (ball w s) ≤ s^6 := by
  intro w hw s hs
  have dr : (25:ℝ) ≤ d := by exact_mod_cast hd
  have rp : 0 ≤ R := by linarith
  have rd : R/d ≤ R/25 := div_le_div_of_nonneg_left rp (by norm_num) dr
  by_cases ge : sb ≤ s
  · apply π.central_mass_of_monitor_bounds (by omega) e q n l o w F.centers F.radii (by linarith) top
      (by linarith : s₀/50 ≤ sb/50) (by linarith) ⟨ge,hs.2⟩ F.grid F.last F.scales hC
    intro z hz ρ hρ
    exact good (z,ρ,Real.exp (-C₀*d)*ρ^6) (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(z,ρ),Finset.mem_product.mpr ⟨hz,hρ⟩,rfl⟩))
  have wsmall : w ∈ closedBall o (R+4*(R/d)) := mem_closedBall.mpr (by linarith [div_nonneg rp (Nat.cast_nonneg (α:=ℝ) d)])
  obtain ⟨z,hz,close⟩ := S.grid w wsmall
  obtain ⟨ρ,hρ,lower,upper⟩ := S.scales (s+s₀/50) (by linarith [hs.1]) (by linarith [lt_of_not_ge ge,hs.1])
  have sub : ball w s ⊆ ball z ρ := by intro y hy; exact (dist_triangle y w z).trans_lt (by linarith [mem_ball.mp hy])
  have bound := good (z,ρ,(1/10000)*ρ^6) (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(z,ρ),Finset.mem_product.mpr ⟨hz,hρ⟩,rfl⟩))
  change π.partialMonitorMass e q n l (ball z ρ) ≤ (1/10000)*ρ^6 at bound
  apply (π.partial_mass_ball_mono e q n l sub).trans (bound.trans ?_)
  have pow := pow_le_pow_left₀ (show 0 ≤ ρ by linarith [hs.1]) (show ρ ≤ 3*s by linarith [hs.1]) 6
  nlinarith only [pow,pow_nonneg (show 0 ≤ s by linarith [hs.1]) 6]

/-- An exponential test ball has volume strictly larger than its sixth-power allowance. -/
theorem test_ball_volume_gt {d : ℕ} (hd : 13 ≤ d) {s : ℝ} (hs : (d:ℝ)^2 ≤ s) (w : Space d) :
    s^6 < volume.real (ball w s) := by
  have dp : 0 < d := by omega
  have dr : (13:ℝ) ≤ d := by exact_mod_cast hd
  have ha := unitVolumeRadius_pos d
  have rad := normalized_ball_radius_upper dp ha (volume_ball_unitVolumeRadius dp 0)
  have a : unitVolumeRadius d ≤ d := by nlinarith [Real.sq_sqrt (Nat.cast_nonneg d),sq_nonneg (Real.sqrt d-1)]
  have sp : 1 < s := by nlinarith [sq_nonneg ((d:ℝ)-1)]
  have ratio : 1 < s/unitVolumeRadius d := (one_lt_div ha).mpr (by nlinarith [sq_nonneg ((d:ℝ)-1)])
  have sq : s ≤ (s/unitVolumeRadius d)^2 := by
    rw [div_pow,le_div_iff₀ (sq_pos_of_pos ha)]
    nlinarith only [mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ ha.le a 2).trans hs) (by linarith : 0 ≤ s)]
  have pow := pow_le_pow_left₀ (by linarith : 0 ≤ s) sq 6
  rw [← pow_mul] at pow
  rw [Measure.real,Measure.addHaar_ball_center volume,volume_ball_from_normalized ha (volume_ball_unitVolumeRadius dp 0)
    (show 0 < s by linarith),ENNReal.toReal_ofReal (by positivity)]
  exact pow.trans_lt (pow_lt_pow_right₀ ratio (by omega : 2*6 < d))

/-- At a central query, a sweep of radius 4s₀ would contain the entire
local test ball. The argument uses the actual clipped history. -/
theorem central_query_radius (hd : 25 ≤ d) (π : ProtectedPolicy d (ball o (4*R)) E)
    (e : E) (q : Configuration d) (n : ℕ) (slo : (d:ℝ)^2 ≤ s₀) (sr : s₀ ≤ R/1000)
    (center : dist (π.queryTrace e q n).center o ≤ 1.5*R)
    (mass : π.partialMonitorMass e q n (π.queryTrace e q n).radius (ball (π.queryTrace e q n).center s₀) ≤ s₀^6) :
    ((π.queryTrace e q n).radius:ℝ) < 4*s₀ := by
  let t := π.queryTrace e q n
  let F := π.partialHistory e q n t.radius
  have dp : (25:ℝ) ≤ d := by exact_mod_cast hd
  have sp : 0 < s₀ := by nlinarith [sq_nonneg ((d:ℝ)-1)]
  have rp : 0 ≤ R := by linarith
  by_contra! wide
  have sub : ball t.center s₀ ⊆ cthickening 1 F ∩ ball t.center s₀ := by
    intro y hy
    have mem : y ∈ F := by
      apply Or.inr
      refine ⟨subset_closure (mem_ball.mpr ?_),mem_closedBall.mpr ?_⟩
      · change dist y o < 4*R
        have ct : dist t.center o ≤ 1.5*R := center
        linarith [dist_triangle y t.center o,mem_ball.mp hy]
      · change dist y t.center ≤ ((π.queryTrace e q n).radius:ℝ)
        linarith [mem_ball.mp hy]
    exact ⟨self_subset_cthickening F mem,hy⟩
  have bound := measureReal_mono (μ:=volume) sub (isBounded_ball.subset inter_subset_right).measure_lt_top.ne
  change volume.real (cthickening 1 F ∩ ball t.center s₀)+_ ≤ s₀^6 at mass
  linarith only [bound,mass,test_ball_volume_gt (by omega : 13 ≤ d) slo t.center,
    Nat.cast_nonneg (α:=ℝ) (π.partialCount e q n t.radius (ball t.center s₀))]

theorem base_window_query_radius (hd : 25 ≤ d) (π : ProtectedPolicy d (ball o (4*R)) E)
    (e : E) (q : Configuration d) (n : ℕ) (slo : (d:ℝ)^2 ≤ s₀) (sr : s₀ ≤ R/1000)
    (center : dist (π.queryTrace e q n).center o ≤ R+R/d)
    (mass : π.partialMonitorMass e q n (π.queryTrace e q n).radius (ball (π.queryTrace e q n).center s₀) ≤ s₀^6) :
    ((π.queryTrace e q n).radius:ℝ) < 4*s₀ := by
  have rp : 0≤R := by linarith only [slo,sr,sq_nonneg (d:ℝ)]
  have dr : (25:ℝ)≤d := by exact_mod_cast hd
  have rd := div_le_div_of_nonneg_left rp (by norm_num : (0:ℝ)<25) dr
  exact π.central_query_radius hd e q n slo sr (by linarith only [center,rd,rp]) mass

end Capacity.Paper62.ProtectedPolicy
