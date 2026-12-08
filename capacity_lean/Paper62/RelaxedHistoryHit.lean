import Paper62.RelaxedEarlyReturns
import Paper62.RelaxedLateReturns
import Capacity.DemonLocalHistoryVolume
import Capacity.DemonSampledPair

/-! The common-reference failure test at a relaxed ordinary prefix. -/
noncomputable section
open MeasureTheory Metric Set Filter
open scoped Classical ENNReal
namespace Capacity.Paper62
variable {d : ℕ}

theorem openSearchHistory_subset_full (W : Path d) (n : ℕ) :
    openSearchHistory W n ⊆ protectedHistory univ (freeQuery W) n := by
  rw [openSearchHistory_eq_union]
  intro z hz
  obtain ⟨i,hi,hit⟩ := mem_iUnion₂.mp hz
  apply mem_iUnion₂.mpr
  refine ⟨i,hi,by simp,?_⟩
  change z ∈ closedBall (W i) (min (dist (W i) (W (i+1))) (dist (W i) (W (i+1))))
  simpa only [min_self] using ball_subset_closedBall hit

/-- Positive-lag fresh endpoints almost surely miss every boundary of a fixed prefix. -/
theorem fresh_avoids_closed_history_boundary {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg) (hd : 0 < d) (w : Space d) (W : Path d) (n : ℕ) :
    ∀ᵐ Y ∂poissonGreedyLaw μ cfg w, ∀ j : ℕ, 1 ≤ j → Y j ∈ closure (pathHistory W n) → Y j ∈ openSearchHistory W n := by
  apply ae_all_iff.mpr; intro j
  by_cases hj : 1 ≤ j
  · have quasi : Measure.QuasiMeasurePreserving (fun Y : Path d => Y j) (poissonGreedyLaw μ cfg w) volume :=
      ⟨measurable_pi_apply j,Measure.absolutelyContinuous_of_le (hp.transitionLaw_le_volume928 hd w hj)⟩
    filter_upwards [quasi.ae (closedHistory_ae_openSearchHistory hd W n)] with Y eq
    intro _ hit
    exact eq.mp hit
  · exact .of_forall (fun _ h => False.elim (hj h))

theorem relaxed_fresh_history_hit.{u} {h η : ℝ} (hh : 0 < h) (gap : 6*h < Real.log 1.02) (hη : 0 < η) :
    ∀ᶠ d : ℕ in atTop, ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → ∀ (W : Path d) (n : ℕ) (w : Space d), w ∉ openSearchHistory W n →
      (∀ s, Real.exp (h*d) ≤ s → protectedMass univ (freeQuery W) n (ball w s) ≤ ENNReal.ofReal (s^6)) →
      ∀ M : ℕ, (∀ j ∈ Finset.Ioc (d^100) M, poissonGreedyLaw μ cfg 0 {Y | ‖Y j‖ ≤ (j:ℝ)^(1/4:ℝ)} ≤
        ENNReal.ofReal (((j:ℝ)^10)⁻¹)) →
      poissonGreedyLaw μ cfg w {Y | ∃ j ∈ Finset.Icc 1 M, Y j ∈ closure (pathHistory W n)} ≤ ENNReal.ofReal η := by
  filter_upwards [relaxed_early_returns.{u} hh gap (half_pos hη),relaxed_late_returns.{u} (half_pos hη),
    eventually_ge_atTop 1] with d early late hd
  intro Ω _ μ cfg hp W n w out relaxed M h₁
  have e := early hp W n w out (relaxed _ le_rfl)
  have hu : h ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.02)]
  have l := late hp W n w hh.le hu relaxed M h₁
  apply (measure_mono_ae ?_).trans ((measure_union_le ..).trans ((add_le_add e l).trans ?_))
  · filter_upwards [fresh_avoids_closed_history_boundary hp hd w W n] with Y boundary
    rintro ⟨j,hj,hit⟩
    obtain ⟨jp,jM⟩ := Finset.mem_Icc.mp hj
    have op := boundary j jp hit
    by_cases short : j ≤ d^100
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      exact Or.inl ⟨i,by omega,op⟩
    · exact Or.inr ⟨j,Finset.mem_Ioc.mpr ⟨lt_of_not_ge short,jM⟩,openSearchHistory_subset_full W n op⟩
  · rw [← ENNReal.ofReal_add (half_pos hη).le (half_pos hη).le,add_halves]

/-- An ordinary record stores the current tip as the center of each completed query. -/
theorem free_record_failure_probability {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg) (r : Demon.Record d) (n M : ℕ)
    (centers : ∀ i < n, r.1 i = r.2 i) :
    poissonGreedyLaw μ cfg 0 {Y | (r,Y) ∈ Demon.couplingFailureTest univ n M} =
      poissonGreedyLaw μ cfg (r.2 n) {Y | ∃ j ∈ Finset.Icc 1 M, Y j ∈ closure (pathHistory r.2 n)} := by
  have hist : Demon.history r n = pathHistory r.2 n :=
    (Demon.history_congr (s:=(r.2,r.2)) centers (fun _ _ => rfl)).trans (Demon.history_diagonal ..)
  let B := {Y : Path d | ∃ j ∈ Finset.Icc 1 M, Y j ∈ closure (pathHistory r.2 n)}
  have mb : MeasurableSet B := by
    simp only [B,ofPred_exists,ofPred_and]
    exact MeasurableSet.iUnion fun j => (MeasurableSet.const _).inter
      (isClosed_closure.measurableSet.preimage (measurable_pi_apply j))
  have shift : Measurable (fun (Y : Path d) j => r.2 n + Y j) := measurable_pi_lambda _ fun j =>
    measurable_const.add (measurable_pi_apply j)
  change _ = poissonGreedyLaw μ cfg (r.2 n) B
  rw [congrFun hp.poissonGreedyLaw_eq_translatedFreshLaw (r.2 n),translatedFreshLaw,Measure.map_apply shift mb]
  congr 1
  ext Y
  simp only [B,Demon.couplingFailureTest,Demon.historyHitTest,Demon.domainExitTest,mem_union,mem_ofPred_eq,
    mem_univ,not_true_eq_false,and_false,exists_false,or_false,mem_preimage,Finset.mem_Icc,hist,and_assoc]

end Capacity.Paper62
