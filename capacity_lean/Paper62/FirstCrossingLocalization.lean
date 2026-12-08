import Paper62.LocalizedMonitorMass
import Paper62.StoppedLocalization

/-! Reduction of an arbitrary pre-spend crossing to a localized monitor at the common first crossing. -/
noncomputable section
open MeasureTheory Set Metric
open scoped Classical ENNReal
namespace Capacity.Paper62.ProtectedPolicy

theorem crossing_implies_localized_exceedance {d : ℕ} {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (hd : 25 ≤ d) (o : Space d) {R mesh smin C₀ : ℝ}
    (π : ProtectedPolicy d (ball o (4*R)) E) (cfg : Ω → Configuration d)
    (G : Finset (Space d)) (radii : Finset ℝ) (extra : Finset (Space d × ℝ × ℝ))
    (hmin : 2 ≤ smin) (htop : smin ≤ R/1000) (hm : mesh ≤ smin/50) (hC : 0 ≤ C₀)
    (core : (G : Set (Space d)) ⊆ closedBall o (2.7*R))
    (grid : ∀ y ∈ closedBall o (2.7*R), ∃ z ∈ G, dist y z ≤ mesh)
    (htopmem : R/1000 ∈ radii) (range : ∀ ρ ∈ radii, ρ ∈ Icc smin (R/1000))
    (scales : ∀ t, smin ≤ t → t ≤ R/1000 → ∃ ρ ∈ radii, t ≤ ρ ∧ ρ ≤ 2*t)
    (init : 1 ≤ Real.exp (-C₀*d)*smin^6)
    (extraInit : ∀ p ∈ extra, 1 ≤ p.2.2)
    (extraClear : ∀ p ∈ extra, ∀ x ∈ ball p.1 p.2.1, closedBall x 1 ⊆ ball o (4*R)) :
    let tests := ((G ×ˢ radii).image fun p => (p.1,p.2,Real.exp (-C₀*d)*p.2^6)) ∪ extra
    ∀ (a : Space d × ℝ × ℝ → ℝ), (∀ p ∈ tests, a p < p.2.2) →
    (∀ p ∈ tests, 0 ≤ p.2.1 ∧ ∃ y ∈ closedBall o (2.7*R), dist p.1 y ≤ mesh) →
    {z : E × Ω | ∃ (N : ℕ) (t : ℝ), protectedCount (π.queryTrace z.1 (cfg z.2)) N (ball o R) ≤ ⌈R^2*(Real.log R)^3⌉₊ ∧
      t ∈ Icc 0 ((π.queryTrace z.1 (cfg z.2) N).radius:ℝ) ∧
      ∃ p ∈ tests, p.2.2 ≤ π.partialMonitorMass z.1 (cfg z.2) N t (ball p.1 p.2.1)} ⊆
    ⋃ p ∈ tests, π.localizedMonitorExceedance o R cfg p.1 p.2.1 smin (a p) := by
  intro tests a low region z hz
  obtain ⟨N,t,budget,ht,p,hp,cross⟩ := hz
  obtain ⟨n,hn,l,hl,_,before,_,stop,loc⟩ := π.stopped_history_localization hd o z.1 (cfg z.2) N G radii extra
    hmin htop hm hC core grid htopmem range scales init extraInit extraClear
  have reached : ∃ p ∈ tests, p.2.2 ≤ π.partialMonitorMass z.1 (cfg z.2) n l (ball p.1 p.2.1) := by
    rcases stop with ⟨rfl,he⟩|hit
    · have tl := ht.2.trans he.ge
      have same : t = l := (lt_or_eq_of_le tl).resolve_left fun strict => (before t ⟨ht.1,strict⟩ p hp).not_ge cross
      exact ⟨p,hp,same ▸ cross⟩
    · exact hit
  obtain ⟨p,hp,cross⟩ := reached
  have nb : protectedCount (π.queryTrace z.1 (cfg z.2)) n (ball o R) ≤ ⌈R^2*(Real.log R)^3⌉₊ := by
    apply le_trans _ budget
    unfold protectedCount
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hn))
  refine mem_iUnion₂.mpr ⟨p,hp,?_⟩
  refine ⟨n,l,nb,hl,?_,(low p hp).trans_le cross⟩
  intro v hv u hu
  obtain ⟨J,_,sub,size⟩ := loc p.1 v p.2.1 u (region p hp).1 hu (region p hp).2 (mem_ball.mp hv.2).le
  refine ⟨J,?_,size⟩
  exact fun y hy => sub ⟨⟨hy.1.1,hy.2⟩,hy.1.2⟩

end Capacity.Paper62.ProtectedPolicy
