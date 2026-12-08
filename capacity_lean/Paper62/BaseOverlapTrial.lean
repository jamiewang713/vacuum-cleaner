import Paper62.OrdinaryBase
import Paper62.SparseReturn

/-! The one-trial estimates of Section 4 at the base horizon, using the
proved original-walk return bound from Proposition 2.1. -/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped ENNReal Classical Topology

namespace Capacity.Paper62

/-- For any deterministic sparse capped history and every exterior starting
point, the fresh hit and the one-unit continuation overlap have exponentially
small probability, uniformly over the full base horizon. -/
theorem sparse_history_trial_through_base.{u} :
    ∃ c h₀ : ℝ, 0 < c ∧ 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α : ℝ, 0 < α → 20*α < h₁ → ∀ᶠ d : ℕ in atTop,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d},
      UnitPoissonCountLaw μ config → ∀ (W : Path d) {n t : ℕ}, t ≤ n →
      sparsePositions (unitVolumeRadius d) (Real.exp (h₁*d)) W n →
      (∀ i < t, dist (W i) (W (i+1)) ≤ 1.05*unitVolumeRadius d) →
      ∀ x ∉ openSearchHistory W t, ∀ m ≤ baseHorizon α d,
      μ {ω | ∃ j < m, greedyPath (config ω).1 x (j+1) ∈ openSearchHistory W t} ≤
        ENNReal.ofReal (Real.exp (-c*d)) ∧
      (1-ENNReal.ofReal (Real.exp (-1))) *
        (μ.map (fun ω => greedyPrefix x m (restrictConfiguration (openSearchHistory W t)ᶜ (config ω))))
          {v | 1 ≤ volume.real (openSearchHistory W t ∩ openSearchHistory v m)} ≤
        ENNReal.ofReal (Real.exp (-c*d)) := by
  obtain ⟨hr,hpr,hret⟩ := ordinary_return_through_base.{u}
  obtain ⟨c₁,hA,hc₁,hpA,hhit⟩ := sparse_history_hit_of_return.{u}
  obtain ⟨c₂,hB,hc₂,hpB,htrial⟩ := sparse_overlap_trial_of_return.{u}
  refine ⟨min c₁ c₂,min hr (min hA hB),lt_min hc₁ hc₂,lt_min hpr (lt_min hpA hpB),?_⟩
  intro h₁ hp₁ hh α hα hhα
  have hh' := hh.trans (min_le_right ..)
  filter_upwards [hhit,htrial,hret h₁ hp₁ (hh.trans (min_le_left ..)) α hα hhα] with d hhit htrial hret
  intro Ω _ μ config hp W n t ht hs hc x hx m hm
  have hreturn (j : ℕ) (hj : d^100 < j) (hjm : j ≤ m) :
      transitionLaw (poissonGreedyLaw μ config) j x (closedBall x (unitVolumeRadius d*(j : ℝ)^(1/4 : ℝ))) ≤
        ENNReal.ofReal ((j : ℝ)^(-(d : ℝ)/8)) := by
    have h := hret hp j hj.le (hjm.trans hm) 0
    have hshift : Measurable (fun (v : Path d) (i : ℕ) => x+v i) :=
      measurable_pi_lambda _ (fun i => measurable_const.add (measurable_pi_apply i))
    rw [transitionLaw, Measure.map_apply (measurable_pi_apply j) measurableSet_closedBall,
      congrFun hp.poissonGreedyLaw_eq_translatedFreshLaw x,translatedFreshLaw,
      Measure.map_apply hshift
        (measurableSet_closedBall.preimage (measurable_pi_apply j))]
    simpa [Set.preimage,mem_closedBall,dist_eq_norm] using h
  constructor
  · apply (hhit h₁ (hh'.trans (min_le_left ..)) hp W ht hs hc x hx m hreturn).trans
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left ..)) (Nat.cast_nonneg d)))
  · apply (htrial h₁ (hh'.trans (min_le_right ..)) hp W ht hs hc x hx m hreturn).trans
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right ..)) (Nat.cast_nonneg d)))

end Capacity.Paper62
