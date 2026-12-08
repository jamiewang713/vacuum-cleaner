import Paper62.MonitorStop
import Paper62.SpatialMonitorMass

/-! Equation (4.4) at the common first crossing of the actual protected play. -/
noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal Classical

namespace Capacity.Paper62.ProtectedPolicy
variable {d : ℕ} {E : Type*} [MeasurableSpace E] {D : Set (Space d)}

theorem partial_mass_ball (π : ProtectedPolicy d D E) (e : E) (q : Configuration d)
    (n : ℕ) (l : ℝ) (z : Space d) (ρ : ℝ) :
    let tr := π.queryTrace e q
    historyMassMeasure (π.partialHistory e q n l) tr (if l = (tr n).radius then n+1 else n) (ball z ρ) =
      ENNReal.ofReal (π.partialMonitorMass e q n l (ball z ρ)) := by
  dsimp only
  rw [π.partial_history_mass_apply e q n l measurableSet_ball,partialMonitorMass,
    ENNReal.ofReal_add measureReal_nonneg (Nat.cast_nonneg _),Measure.real,
    ENNReal.ofReal_toReal (isBounded_ball.subset inter_subset_right).measure_lt_top.ne,ENNReal.ofReal_natCast]

/-- At every completed or partial query below the monitored thresholds, the
sixth-power relaxation test holds simultaneously throughout the central region. -/
theorem central_mass_of_monitor_bounds (hd : 0 < d) (π : ProtectedPolicy d D E)
    (e : E) (q : Configuration d) (n : ℕ) (l : ℝ) (o w : Space d)
    (G : Finset (Space d)) (radii : Finset ℝ) {R mesh smin s C₀ : ℝ}
    (hmin : 2 ≤ smin) (htop : smin ≤ R/1000) (hm : mesh ≤ smin/50)
    (hw : dist w o ≤ 1.5*R) (hs : s ∈ Icc smin R)
    (grid : ∀ y ∈ closedBall o (2.7*R), ∃ z ∈ G, dist y z ≤ mesh)
    (htopmem : R/1000 ∈ radii)
    (scales : ∀ t, smin ≤ t → t ≤ R/1000 → ∃ ρ ∈ radii, t ≤ ρ ∧ ρ ≤ 2*t)
    (hC : Real.log (108001*729) ≤ C₀)
    (monitor : ∀ z ∈ G, ∀ ρ ∈ radii, π.partialMonitorMass e q n l (ball z ρ) ≤ Real.exp (-C₀*d)*ρ^6) :
    π.partialMonitorMass e q n l (ball w s) ≤ s^6 := by
  let tr := π.queryTrace e q
  let μ := historyMassMeasure (π.partialHistory e q n l) tr (if l = (tr n).radius then n+1 else n)
  have h := mass_le_of_monitored_thresholds hd μ o w G radii hmin htop hm hw hs grid htopmem scales hC
    (fun z hz ρ hρ => (π.partial_mass_ball e q n l z ρ).le.trans (ENNReal.ofReal_le_ofReal (monitor z hz ρ hρ)))
  rw [show μ (ball w s) = _ from π.partial_mass_ball e q n l w s] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

/-- The initial center costs at most unit volume in the large-dimensional range. -/
theorem initial_unit_ball_volume (hd : 25 ≤ d) : volume.real (closedBall (0 : Space d) 1) ≤ 1 := by
  have hd' : 0 < d := by omega
  let : Nonempty (Fin d) := ⟨⟨0,hd'⟩⟩
  have root : (5:ℝ) ≤ Real.sqrt d := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    exact_mod_cast hd
  have ha := unitVolumeRadius_ge_sqrt_div_five hd'
  rw [Measure.real,Measure.addHaar_closedBall_eq_addHaar_ball]
  apply ENNReal.toReal_le_of_le_ofReal (by norm_num)
  simpa only [ENNReal.ofReal_one,← volume_ball_unitVolumeRadius hd' (0 : Space d)] using
    (measure_mono (μ := volume) (ball_subset_ball (x := (0 : Space d)) (show 1 ≤ unitVolumeRadius d by linarith)))

/-- A single clipped history at the common stop obeys (4.4) for every
admissible start and radius. Additional tests can use any independent choice
of centers, radii and thresholds in the same protected region. -/
theorem stopped_history_localization (hd : 25 ≤ d) (o : Space d) {R mesh smin C₀ : ℝ}
    (π : ProtectedPolicy d (ball o (4*R)) E) (e : E) (q : Configuration d) (N : ℕ)
    (G : Finset (Space d)) (radii : Finset ℝ) (extra : Finset (Space d × ℝ × ℝ))
    (hmin : 2 ≤ smin) (htop : smin ≤ R/1000) (hm : mesh ≤ smin/50) (hC : 0 ≤ C₀)
    (core : (G : Set (Space d)) ⊆ closedBall o (2.7*R))
    (grid : ∀ y ∈ closedBall o (2.7*R), ∃ z ∈ G, dist y z ≤ mesh)
    (htopmem : R/1000 ∈ radii) (range : ∀ ρ ∈ radii, ρ ∈ Icc smin (R/1000))
    (scales : ∀ t, smin ≤ t → t ≤ R/1000 → ∃ ρ ∈ radii, t ≤ ρ ∧ ρ ≤ 2*t)
    (init : 1 ≤ Real.exp (-C₀*d)*smin^6)
    (extraInit : ∀ p ∈ extra, 1 ≤ p.2.2)
    (extraClear : ∀ p ∈ extra, ∀ x ∈ ball p.1 p.2.1, closedBall x 1 ⊆ ball o (4*R)) :
    let η := Real.exp (-C₀*d)
    let tests := ((G ×ˢ radii).image fun p => (p.1,p.2,η*p.2^6)) ∪ extra
    let L := fun k => ((π.queryTrace e q k).radius:ℝ)
    let M := fun k t (p : Space d × ℝ × ℝ) => π.partialMonitorMass e q k t (ball p.1 p.2.1)
    ∃ n ≤ N, ∃ l ∈ Icc 0 (L n),
      (∀ k < n, ∀ t ∈ Icc 0 (L k), ∀ p ∈ tests, M k t p < p.2.2) ∧
      (∀ t ∈ Ico 0 l, ∀ p ∈ tests, M n t p < p.2.2) ∧
      (∀ p ∈ tests, M n l p ≤ p.2.2+1) ∧
      ((n = N ∧ l = L n) ∨ ∃ p ∈ tests, p.2.2 ≤ M n l p) ∧
      ∀ (x v : Space d) (s u : ℝ), 0 ≤ s → 1 ≤ u →
        (∃ p ∈ closedBall o (2.7*R), dist x p ≤ mesh) → dist v x ≤ s+3*unitVolumeRadius d+3 →
        let A := π.partialHistory e q n l ∩ ball v u ∩ ball o (2.7006*R)
        ∃ S : Finset (Space d), (S : Set (Space d)) ⊆ A ∧ A ⊆ ⋃ y ∈ S, ball y 1 ∧
          (S.card:ℝ) ≤ (5000000*Real.sqrt d)^(8*d)*(max smin (max s (u+2)))^6 := by
  intro η tests L M
  have unit := initial_unit_ball_volume hd
  have tag (z) (hz : z ∈ G) (ρ) (hρ : ρ ∈ radii) : (z,ρ,η*ρ^6) ∈ tests :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(z,ρ),Finset.mem_product.mpr ⟨hz,hρ⟩,rfl⟩)
  have clear (p) (hp : p ∈ tests) : ∀ x ∈ ball p.1 p.2.1, closedBall x 1 ⊆ ball o (4*R) := by
    rcases Finset.mem_union.mp hp with tagged|small
    · obtain ⟨⟨z,ρ⟩,hz,rfl⟩ := Finset.mem_image.mp tagged
      obtain ⟨hz,hρ⟩ := Finset.mem_product.mp hz
      intro x hx w hw
      have hc := mem_closedBall.mp (core hz)
      change dist x z < ρ at hx
      apply mem_ball.mpr
      linarith [dist_triangle w x o,dist_triangle x z o,mem_closedBall.mp hw,(range ρ hρ).2]
    · exact extraClear p small
  have start (p) (hp : p ∈ tests) : volume.real (closedBall (0 : Space d) 1) ≤ p.2.2 := by
    apply unit.trans
    rcases Finset.mem_union.mp hp with tagged|small
    · obtain ⟨⟨z,ρ⟩,h,rfl⟩ := Finset.mem_image.mp tagged
      apply init.trans
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (range ρ (Finset.mem_product.mp h).2).1 _) (Real.exp_pos _).le
    · exact extraInit p small
  obtain ⟨n,hn,l,hl,prior,before,bound,last⟩ := π.common_monitor_stop (by omega) e q N tests
    Prod.fst (fun p => p.2.1) (fun p => p.2.2) clear start
  refine ⟨n,hn,l,hl,prior,before,bound,last,?_⟩
  intro x v s u hs hu hx hv
  apply spatial_localization_cover (by omega) _ o x v G radii hmin htop hm hs hu grid htopmem scales hx hv
  intro z hz ρ hρ
  have mass := bound _ (tag z hz ρ hρ)
  change volume.real _ + (π.partialCount e q n l (ball z ρ):ℝ) ≤ η*ρ^6+1 at mass
  have small : η ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hC) (Nat.cast_nonneg d))
  linarith [Nat.cast_nonneg (α := ℝ) (π.partialCount e q n l (ball z ρ)),mul_le_mul_of_nonneg_right small (show 0 ≤ ρ^6 by positivity)]

end Capacity.Paper62.ProtectedPolicy
