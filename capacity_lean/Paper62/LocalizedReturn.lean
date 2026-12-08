import Paper62.LocalizationHit
import Paper62.OrdinaryBase

/-! Sum the radial and angular contributions to a late hit on the frozen
localized history over the test's finite horizon. -/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal Classical

namespace Capacity.Paper62

theorem localized_hit_through_base.{u} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α : ℝ, 0 < α → 20*α < h₁ → ∀ᶠ d : ℕ in atTop,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → ∀ (v : Space d) (F : Set (Space d)), MeasurableSet F →
      ∀ (t S : ℕ), d^100 ≤ t → S ≤ baseHorizon α d → ∀ (K m : ℝ), 0 ≤ K → 1 ≤ m →
      (∀ u : ℝ, 1 ≤ u → ∃ J : Finset (Space d), F ∩ ball v u ⊆ ⋃ z ∈ J, ball z 1 ∧
        (J.card:ℝ) ≤ K*(max m (u+2))^6) →
      μ {ω | ∃ j ∈ Finset.Ioc t S, greedyPath (cfg ω).1 v j ∈ F} ≤
        ENNReal.ofReal (∑ j ∈ Finset.Ioc t S,
          ((j:ℝ)^(-(d:ℝ)/8) + K*(4*m)^6*2^(d-1)/((j:ℝ)^(1/4:ℝ))^(d-7))) := by
  obtain ⟨h₀,hpos,ret⟩ := ordinary_return_through_base.{u}
  refine ⟨h₀,hpos,?_⟩
  intro h₁ h₁pos h₁le α hα hαle
  filter_upwards [ret h₁ h₁pos h₁le α hα hαle,eventually_ge_atTop 25] with d radial hd
  intro Ω _ μ cfg hp v F hF t S ht hS K m hK hm cover
  let J := Finset.Ioc t S
  let event (j : ℕ) := {ω | greedyPath (cfg ω).1 v j ∈ F}
  have each (j) (hj : j ∈ J) : μ (event j) ≤ ENNReal.ofReal
      ((j:ℝ)^(-(d:ℝ)/8) + K*(4*m)^6*2^(d-1)/((j:ℝ)^(1/4:ℝ))^(d-7)) := by
    obtain ⟨after,upto⟩ := Finset.mem_Ioc.mp hj
    have jpos : 1 ≤ j := by omega
    let b := (j:ℝ)^(1/4:ℝ)
    have hb : 1 ≤ b := Real.one_le_rpow (by exact_mod_cast jpos) (by norm_num)
    let ν := transitionLaw (poissonGreedyLaw μ cfg) j v
    have far := localized_far_endpoint (by omega) hp v F hF jpos hK hm hb cover
    have near : ν (closedBall v (unitVolumeRadius d*b)) ≤ ENNReal.ofReal ((j:ℝ)^(-(d:ℝ)/8)) := by
      have h := radial hp j (ht.trans after.le) (upto.trans hS) 0
      have shift : Measurable (fun (W : Path d) (i : ℕ) => v+W i) :=
        measurable_pi_lambda _ (fun i => measurable_const.add (measurable_pi_apply i))
      change transitionLaw _ _ _ _ ≤ _
      rw [transitionLaw,Measure.map_apply (measurable_pi_apply j) measurableSet_closedBall,
        congrFun hp.poissonGreedyLaw_eq_translatedFreshLaw v,translatedFreshLaw,
        Measure.map_apply shift (measurableSet_closedBall.preimage (measurable_pi_apply j))]
      simpa [b,Set.preimage,mem_closedBall,dist_eq_norm] using h
    have ha := unitVolumeRadius_ge_sqrt_div_five (by omega : 0 < d)
    have hroot : (5:ℝ) ≤ Real.sqrt d := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by exact_mod_cast hd)
    have sub : F ⊆ closedBall v (unitVolumeRadius d*b) ∪ (F \ ball v b) := by
      intro y hy
      by_cases h : y ∈ ball v b
      · exact Or.inl ((closedBall_subset_closedBall (le_mul_of_one_le_left (by linarith) (by linarith))) (ball_subset_closedBall h))
      · exact Or.inr ⟨hy,h⟩
    have h := ((measure_mono (μ := ν) sub).trans (measure_union_le ..)).trans (add_le_add near far)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at h
    change transitionLaw (poissonGreedyLaw μ cfg) j v F ≤ _ at h
    rwa [transitionLaw_apply _ _ _ hF,poissonGreedyLaw,Measure.map_apply_of_aemeasurable
      (hp.greedyPath_aemeasurable v) (hF.preimage (measurable_pi_apply j))] at h
  have h := (measure_biUnion_finset_le (μ := μ) J event).trans (Finset.sum_le_sum each)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)] at h
  have inc : {ω | ∃ j ∈ Finset.Ioc t S, greedyPath (cfg ω).1 v j ∈ F} ⊆ ⋃ j ∈ J, event j := by
    rintro ω ⟨j,hj,hit⟩
    exact mem_iUnion₂.mpr ⟨j,hj,hit⟩
  exact (measure_mono inc).trans h

end Capacity.Paper62
