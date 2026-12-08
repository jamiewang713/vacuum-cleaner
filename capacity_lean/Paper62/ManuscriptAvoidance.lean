import Paper62.ChildTrialHistoryHit
import Paper62.RelaxedHistoryHit

/-! Lemma 3.3 for closed balls of radius 3ℓ/4. An arbitrary positive η
expresses the uniform o_d(1), with the dimension threshold before the
history, horizon and relaxation radius. -/
noncomputable section
open MeasureTheory Metric Set Filter
open scoped ENNReal
namespace Capacity.Paper62

/-- The protected walk at a discovery, including the finite-radius cutoff. -/
theorem protected_closed_history_avoidance.{u,v} {h η : ℝ}
    (hp : 0 < h) (gap : 6*h < Real.log 1.02) (price : 0 < η) :
    ∀ᶠ d : ℕ in atTop, ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → ∀ {D : Set (Space d)} {E : Type v} [MeasurableSpace E]
      (π : ProtectedPolicy d D E) (e : E) (q : Configuration d) (n : ℕ) (w : Space d) {ℓ : ℝ},
      (π.queryTrace e q n).discovery = some w → Real.exp (h*d) ≤ ℓ → ball w (Real.exp (h*d)) ⊆ D →
      (∀ s ∈ Icc (Real.exp (h*d)) ℓ, protectedMass D (π.queryTrace e q) (n+1) (ball w s) ≤ ENNReal.ofReal (s^6)) →
      ∀ H : ℕ, (∀ j ∈ Finset.Icc (d^100) H, poissonGreedyLaw μ cfg 0 {Y | ‖Y j‖ ≤ (j:ℝ)^(1/4:ℝ)} ≤
        ENNReal.ofReal (((j:ℝ)^10)⁻¹)) →
      poissonGreedyLaw μ cfg w {Y | ∃ j ∈ Finset.Icc 1 H,
        Y j ∈ protectedHistory D (π.queryTrace e q) (n+1) ∩ closedBall w (3*ℓ/4)} ≤ ENNReal.ofReal η := by
  have grow := Real.tendsto_exp_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop hp)
  filter_upwards [protected_trial_history_hit.{u,v} hp gap price,grow.eventually_ge_atTop 10] with d hit large
  intro Ω _ μ cfg poisson D E _ π e q n w ℓ landing cut inside relaxed H prior
  have room : 10 ≤ ℓ := le_trans large cut
  apply (measure_mono ?_).trans (hit poisson π e q n w landing room cut inside relaxed H (fun j hj =>
    prior j (Finset.mem_Icc.mpr ⟨(Finset.mem_Ioc.mp hj).1.le,(Finset.mem_Ioc.mp hj).2⟩)))
  rintro Y ⟨j,hj,old,near⟩
  exact ⟨j,hj,old,mem_ball.mpr (by linarith only [mem_closedBall.mp near,room])⟩

/-- The ordinary walk. Its short-time overlap bound only uses the mass at
the first test radius. The later packing argument stops at ℓ. -/
theorem ordinary_closed_history_avoidance.{u} {h η : ℝ}
    (hp : 0 < h) (gap : 6*h < Real.log 1.02) (price : 0 < η) :
    ∀ᶠ d : ℕ in atTop, ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → ∀ (W : Path d) (n : ℕ) (w : Space d) {ℓ : ℝ},
      w ∉ openSearchHistory W n → Real.exp (h*d) ≤ ℓ →
      (∀ s ∈ Icc (Real.exp (h*d)) ℓ, protectedMass univ (freeQuery W) n (ball w s) ≤ ENNReal.ofReal (s^6)) →
      ∀ H : ℕ, (∀ j ∈ Finset.Icc (d^100) H, poissonGreedyLaw μ cfg 0 {Y | ‖Y j‖ ≤ (j:ℝ)^(1/4:ℝ)} ≤
        ENNReal.ofReal (((j:ℝ)^10)⁻¹)) →
      poissonGreedyLaw μ cfg w {Y | ∃ j ∈ Finset.Icc 1 H,
        Y j ∈ closure (pathHistory W n) ∩ closedBall w (3*ℓ/4)} ≤ ENNReal.ofReal η := by
  have grow := Real.tendsto_exp_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop hp)
  filter_upwards [relaxed_early_returns.{u} hp gap (half_pos price),covered_late_returns.{u} (half_pos price),
    grow.eventually_ge_atTop 10,eventually_ge_atTop 1] with d early late large hd
  intro Ω _ μ cfg poisson W n w ℓ outside cut relaxed H prior
  have room : 10 ≤ ℓ := le_trans large cut
  have first := early poisson W n w outside (relaxed _ ⟨le_rfl,cut⟩)
  let F := protectedHistory univ (freeQuery W) n ∩ ball w (0.95*ℓ)
  have mF : MeasurableSet F := by
    dsimp only [F]
    rw [← completedSweep_eq_protectedHistory]
    exact (isClosed_completedSweep ..).measurableSet.inter measurableSet_ball
  have hu : h ≤ 1 := by linarith only [gap,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.02)]
  have last := late poisson F mF w hp.le hu
    (fun r _ => trial_restricted_history_cover hd univ (freeQuery W) n w cut room relaxed r) H
    (fun j hj => prior j (Finset.mem_Icc.mpr ⟨(Finset.mem_Ioc.mp hj).1.le,(Finset.mem_Ioc.mp hj).2⟩))
  apply (measure_mono_ae ?_).trans ((measure_union_le ..).trans ((add_le_add first last).trans ?_))
  · filter_upwards [fresh_avoids_closed_history_boundary poisson hd w W n] with Y boundary
    rintro ⟨j,hj,old,near⟩
    obtain ⟨jp,jH⟩ := Finset.mem_Icc.mp hj
    have op := boundary j jp old
    by_cases short : j ≤ d^100
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      exact Or.inl ⟨i,by omega,op⟩
    · exact Or.inr ⟨j,Finset.mem_Ioc.mpr ⟨lt_of_not_ge short,jH⟩,openSearchHistory_subset_full W n op,
        mem_ball.mpr (by linarith only [mem_closedBall.mp near,room])⟩
  · rw [← ENNReal.ofReal_add (half_pos price).le (half_pos price).le,add_halves]

end Capacity.Paper62
