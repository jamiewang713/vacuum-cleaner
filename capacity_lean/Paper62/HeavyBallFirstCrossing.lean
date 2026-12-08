import Paper62.HeavyBallProtectedMonitor
import Paper62.BaseMonitorCrossing

/-! Localize a failure of the large-ball condition at the first monitored crossing. -/
noncomputable section
open MeasureTheory Set Metric
open scoped Classical
namespace Capacity.Paper62.ProtectedPolicy

/-- Failure of the central sixth-power bound at any partial query through the
spending cutoff, over the full continuum of test centers and radii. -/
def largeBallExceedance {d : ℕ} {E Ω : Type*} [MeasurableSpace E] (o : Space d) (R smin : ℝ)
    (π : ProtectedPolicy d (ball o (4*R)) E) (cfg : Ω → Configuration d) : Set (E × Ω) :=
  {z | ∃ (n : ℕ) (l : ℝ), protectedCount (π.queryTrace z.1 (cfg z.2)) n (ball o R)≤⌈R^2*(Real.log R)^3⌉₊ ∧
    l ∈ Icc 0 ((π.queryTrace z.1 (cfg z.2) n).radius:ℝ) ∧
    ∃ w ∈ closedBall o (1.5*R), ∃ s ∈ Icc smin R, s^6<π.partialMonitorMass z.1 (cfg z.2) n l (ball w s)}

/-- A failure at any finite witness time gives a single localized buffered
monitor at the common stop. The initial bound and the one-discovery overshoot
are those of the stopped localization theorem. -/
theorem large_ball_first_crossing {d : ℕ} {E Ω : Type*} [MeasurableSpace E] (hd : 25≤d)
    (o : Space d) {R smin mesh C₀ : ℝ} (π : ProtectedPolicy d (ball o (4*R)) E) (cfg : Ω → Configuration d)
    (F : MonitorFamily d o (2.7*R) mesh smin (R/1000)) (hmin : 2≤smin)
    (hm : mesh≤smin/50) (hC : Real.log (108001*729)≤C₀) (init : 1≤Real.exp (-C₀*d)*smin^6)
    (bound : ℝ → ℝ) (low : ∀ p ∈ F.tests (Real.exp (-C₀*d)), bound p.2.1<p.2.2) :
    π.largeBallExceedance o R smin cfg ⊆
      ⋃ p ∈ F.tests (Real.exp (-C₀*d)), π.bufferedMonitorExceedance o R cfg p.1 p.2.1 (bound p.2.1) := by
  let η := Real.exp (-C₀*d)
  let I := F.tests η
  have top := (F.range _ F.bottom).2
  have cp : 0≤C₀ := (Real.log_nonneg (by norm_num : (1:ℝ)≤108001*729)).trans hC
  rintro z ⟨N,t,budget,ht,w,hw,s,hs,fail⟩
  have crossing : ∃ p ∈ I, p.2.2≤π.partialMonitorMass z.1 (cfg z.2) N t (ball p.1 p.2.1) := by
    by_contra! clear
    apply fail.not_ge
    apply π.central_mass_of_monitor_bounds (by omega) z.1 (cfg z.2) N t o w F.centers F.radii
      hmin top hm hw hs F.grid F.last F.scales hC
    intro x hx r hr
    have mem : (x,r,η*r^6)∈I := Finset.mem_image.mpr ⟨(x,r),Finset.mem_product.mpr ⟨hx,hr⟩,rfl⟩
    exact (clear _ mem).le
  obtain ⟨n,hn,l,hl,_,before,_,stop,loc⟩ := π.stopped_history_localization hd o z.1 (cfg z.2) N
    F.centers F.radii ∅ hmin top hm cp F.core F.grid F.last F.range F.scales init (by simp) (by simp)
  simp only [Finset.union_empty] at before stop
  have reached : ∃ p ∈ I, p.2.2≤π.partialMonitorMass z.1 (cfg z.2) n l (ball p.1 p.2.1) := by
    rcases stop with ⟨rfl,he⟩|hit
    · obtain ⟨p,mem,cross⟩ := crossing
      have tl := ht.2.trans he.ge
      have eq : t=l := (lt_or_eq_of_le tl).resolve_left fun lt => (before t ⟨ht.1,lt⟩ p mem).not_ge cross
      exact ⟨p,mem,eq ▸ cross⟩
    · exact hit
  obtain ⟨p,mem,cross⟩ := reached
  obtain ⟨hc,hr,_⟩ := F.test_spec mem
  have lower := (F.range _ hr).1
  have nb : protectedCount (π.queryTrace z.1 (cfg z.2)) n (ball o R)≤⌈R^2*(Real.log R)^3⌉₊ :=
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hn))).trans budget
  refine mem_iUnion₂.mpr ⟨p,mem,n,l,nb,hl,?_,(low p mem).trans_le cross⟩
  intro v hv u hu
  have hmesh : 0≤mesh := by
    obtain ⟨p',_,near⟩ := F.grid o (mem_closedBall_self (by linarith only [top,hmin] : 0≤2.7*R))
    exact dist_nonneg.trans near
  obtain ⟨J,_,sub,count⟩ := loc p.1 v p.2.1 u (by linarith only [lower,hmin]) hu
    ⟨p.1,F.core hc,by simpa using hmesh⟩ (by
      have dv := (mem_ball.mp hv.2).le
      linarith only [dv,unitVolumeRadius_pos d])
  refine ⟨J,fun y hy => sub ⟨⟨hy.1.1,hy.2⟩,hy.1.2⟩,?_⟩
  rwa [max_eq_right (lower.trans (le_max_left ..))] at count

end Capacity.Paper62.ProtectedPolicy
