import Paper62.ChildTrialEarlyGeometry
import Paper62.ChildTrialLateHistory
import Paper62.RelaxedEarlyReturns

/-! The history error for a fresh continuation from an actual protected
landing. The estimate uses only the observed mass tests through radius R. -/
noncomputable section
open MeasureTheory Metric Set Filter
open scoped Classical ENNReal
namespace Capacity.Paper62

theorem ProtectedPolicy.landing_outside_openQueryBalls {d : ℕ} {D : Set (Space d)} {E : Type*} [MeasurableSpace E]
    (π : ProtectedPolicy d D E) (e : E) (q : Configuration d) (n : ℕ) {w : Space d}
    (hit : (π.queryTrace e q n).discovery=some w) : w∉openQueryBalls (π.queryTrace e q) (n+1) := by
  rintro hw
  obtain ⟨i,hi,inside⟩ := mem_iUnion₂.mp hw
  have hn := Finset.mem_range.mp hi
  by_cases eq : i=n
  · subst i
    have spec := π.observe_feasible n e (π.history e q n) q
    change (π.queryTrace e q n).Feasible D at spec
    simp only [ProtectedQuery.Feasible,hit] at spec
    exact (mem_ball.mp inside).ne (by simpa only [dist_comm] using spec.2)
  · exact (π.discovery_fresh e q n hit).2 i (by omega) (ball_subset_closedBall inside)

theorem protected_trial_history_hit.{u,v} {h η : ℝ} (hp : 0<h) (gap : 6*h<Real.log 1.02) (price : 0<η) :
    ∀ᶠ d : ℕ in atTop, ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → ∀ {D : Set (Space d)} {E : Type v} [MeasurableSpace E]
      (π : ProtectedPolicy d D E) (e : E) (q : Configuration d) (n : ℕ) (w : Space d) {R : ℝ},
      (π.queryTrace e q n).discovery=some w → 10≤R → Real.exp (h*d)≤R → ball w (Real.exp (h*d))⊆D →
      (∀ s∈Icc (Real.exp (h*d)) R, protectedMass D (π.queryTrace e q) (n+1) (ball w s)≤ENNReal.ofReal (s^6)) →
      ∀ M : ℕ, (∀ j∈Finset.Ioc (d^100) M, poissonGreedyLaw μ cfg 0 {Y | ‖Y j‖≤(j:ℝ)^(1/4:ℝ)}≤ENNReal.ofReal (((j:ℝ)^10)⁻¹)) →
      poissonGreedyLaw μ cfg w {Y | ∃ j∈Finset.Icc 1 M, Y j∈protectedHistory D (π.queryTrace e q) (n+1) ∩ ball w (0.95*R)}≤ENNReal.ofReal η := by
  filter_upwards [capped_early_returns.{u} hp gap (half_pos price),covered_late_returns.{u} (half_pos price),
    eventually_ge_atTop 1] with d early late hd
  intro Ω _ μ cfg poisson D E _ π e q n w R hit room cut inside relaxed M prior
  let tr := π.queryTrace e q
  let F := protectedHistory D tr (n+1) ∩ ball w (0.95*R)
  have mF : MeasurableSet F := by
    dsimp only [F]; rw [← completedSweep_eq_protectedHistory]; exact (isClosed_completedSweep ..).measurableSet.inter measurableSet_ball
  have mop : MeasurableSet (openQueryBalls tr (n+1)) :=
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => measurableSet_ball
  have hmax : h≤1 := by linarith only [gap,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.02)]
  have first := early poisson _ mop w (π.landing_outside_openQueryBalls e q n hit)
    (fun margin small x out => π.trial_capped_overlap e q hd (n+1) w x margin inside small (relaxed _ ⟨le_rfl,cut⟩) out)
  have last := late poisson F mF w hp.le hmax
    (fun u _ => trial_restricted_history_cover hd D tr (n+1) w cut room relaxed u) M prior
  let : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have null (i : ℕ) : ∀ᵐ z : Space d ∂volume, z∉sphere (tr i).center (tr i).radius :=
    measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_sphere volume _ _)
  have boundary : ∀ᵐ Y ∂poissonGreedyLaw μ cfg w, ∀ j : ℕ, 1≤j → Y j∈F → Y j∈openQueryBalls tr (n+1) := by
    apply ae_all_iff.mpr; intro j
    by_cases jp : 1≤j
    · have quasi : Measure.QuasiMeasurePreserving (fun Y : Path d => Y j) (poissonGreedyLaw μ cfg w) volume :=
        ⟨measurable_pi_apply j,Measure.absolutelyContinuous_of_le (poisson.transitionLaw_le_volume928 hd w jp)⟩
      filter_upwards [quasi.ae (ae_all_iff.mpr null)] with Y avoid
      rintro _ ⟨mem,_⟩
      obtain ⟨i,hi,sw⟩ := mem_iUnion₂.mp mem
      have closed : dist (Y j) (tr i).center≤(tr i).radius := by simpa only [min_self,mem_closedBall] using sw.2
      exact mem_iUnion₂.mpr ⟨i,hi,lt_of_le_of_ne closed (avoid i)⟩
    · exact ae_of_all _ (fun _ jpos => (jp jpos).elim)
  apply (measure_mono_ae ?_).trans ((measure_union_le ..).trans ((add_le_add first last).trans ?_))
  · filter_upwards [boundary] with Y avoid
    rintro ⟨j,hj,mem⟩
    obtain ⟨jp,jM⟩ := Finset.mem_Icc.mp hj
    by_cases soon : j≤d^100
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
      exact Or.inl ⟨i,by omega,avoid _ jp mem⟩
    · exact Or.inr ⟨j,Finset.mem_Ioc.mpr ⟨lt_of_not_ge soon,jM⟩,mem⟩
  · rw [← ENNReal.ofReal_add (half_pos price).le (half_pos price).le,add_halves]

end Capacity.Paper62

