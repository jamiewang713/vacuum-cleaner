import Paper62.FreeProtectedLaw
import Paper62.RelaxationMeasurability
import Paper62.FreeCoreGeometry

/-! Transferring the protected H2 assertion to the genuine ordinary walk in one core. -/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Classical NNReal ENNReal
namespace Capacity.Paper62
variable {d : ℕ}

def failedCoreWindow (o : Space d) (b s₀ δ : ℝ) (L : ℕ) : Set (ℕ → ProtectedQuery d) :=
  {tr | ∃ u : ℕ, (tr u).center ∈ ball o b ∧
    (∀ k < u+L, protectedCount tr k (ball o b) < ⌈b^2*(Real.log b)^3⌉₊) ∧
    ¬ relaxationWindow o b s₀ δ tr u L}

theorem measurableSet_failedCoreWindow (o : Space d) (b s₀ δ : ℝ) (L : ℕ) :
    MeasurableSet (failedCoreWindow o b s₀ δ L) := by
  simp only [failedCoreWindow,ofPred_exists,ofPred_and,ofPred_forall]
  apply MeasurableSet.iUnion; intro u
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · exact measurableSet_ball.preimage (ProtectedQuery.measurable_center.comp (measurable_pi_apply u))
  · exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_lt (measurable_protectedCount_ball measurable_id k (measurable_const (a:=o)) b) measurable_const
  · exact (measurableSet_relaxationWindow o b s₀ δ u L).compl

theorem measurable_projected_trace (D : Set (Space d)) (mD : MeasurableSet D) :
    Measurable (fun (W : Path d) i => (freeQuery W i).project D) := by
  apply measurable_pi_lambda; intro i
  have mq : Measurable (fun W : Path d => freeQuery W i) := ProtectedQuery.measurable_record
    (c:=fun W : Path d => W i) (L:=fun _ => (0:ℝ≥0)) (o:=fun W => Sum.inl (W (i+1)))
    (measurable_pi_apply i) measurable_const (measurable_inl.comp (measurable_pi_apply (i+1)))
  exact (ProtectedQuery.measurable_project mD).comp mq

private theorem trace_event_of_map_eq {X Y Z V : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSpace V] (μ : Measure X) (η : Measure Y)
    (w : X → V) (f : V → Z) (g : Y → Z) (mw : Measurable w) (mf : Measurable f) (mg : Measurable g)
    (law : μ.map (f ∘ w) = η.map g) (B : Set Z) (mB : MeasurableSet B) :
    (μ.map w) (f ⁻¹' B) = η (g ⁻¹' B) := by
  rw [← Measure.map_apply mf mB,Measure.map_map mf mw,law,Measure.map_apply mg mB]

attribute [local irreducible] freeExteriorPolicy ProtectedPolicy.queryTrace failedCoreWindow

/-- Equality of failure probabilities, retaining all starts and all real test radii. -/
theorem free_core_window_probability {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d}
    (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg) (hd : 0 < d) (o start fallback : Space d)
    (b s₀ δ : ℝ) (L : ℕ) (hf : fallback ∉ ball o (4*b)) :
    let D := ball o (4*b)
    let ν := μ.map (fun z => restrictConfiguration Dᶜ (cfg z))
    let π := freeExteriorPolicy (D:=D) measurableSet_ball start fallback hf
    (poissonGreedyLaw μ cfg start) {W | (fun i => (freeQuery W i).project D) ∈ failedCoreWindow o b s₀ δ L} =
      (ν.prod μ) {p | π.queryTrace p.1 (cfg p.2) ∈ failedCoreWindow o b s₀ δ L} := by
  intro D ν π
  let B := failedCoreWindow o b s₀ δ L
  let project (W : Path d) := fun i => (freeQuery W i).project D
  let W (z : Ω) := greedyPath (cfg z).1 start
  let run (p : Configuration d × Ω) := π.queryTrace p.1 (cfg p.2)
  change (μ.map W) (project ⁻¹' B) = (ν.prod μ) (run ⁻¹' B)
  refine trace_event_of_map_eq μ (ν.prod μ) W project run (measurable_greedyPath hc measurable_const)
    (measurable_projected_trace D measurableSet_ball) ?_ ?_ B (measurableSet_failedCoreWindow ..)
  · exact (π.measurable_queryTrace measurableSet_ball).comp
      (measurable_fst.prodMk (hc.comp measurable_snd) : Measurable (fun p : Configuration d × Ω => (p.1,cfg p.2)))
  · exact free_projected_trace_law (D:=D) hp hc hd measurableSet_ball isBounded_ball start fallback hf

/-- Apply a protected bound for one core at its original query and spending clocks. -/
theorem free_core_of_h2 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d}
    (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg) (hd : 0 < d) (o start : Space d)
    (b s₀ δ : ℝ) (L : ℕ) (p : ℝ≥0∞)
    (h₂ : ∀ (π : ProtectedPolicy d (ball o (4*b)) (Configuration d)) (ν : Measure (Configuration d))
      [IsProbabilityMeasure ν], (ν.prod μ) {z | π.queryTrace z.1 (cfg z.2) ∈ failedCoreWindow o b s₀ δ L} ≤ p) :
    (poissonGreedyLaw μ cfg start) {W | (fun i => (freeQuery W i).project (ball o (4*b))) ∈ failedCoreWindow o b s₀ δ L} ≤ p := by
  let := hp.isProbabilityMeasure
  let : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  obtain ⟨v,hv⟩ := NormedSpace.exists_lt_norm ℝ (Space d) (4*b)
  have hf : v+o ∉ ball o (4*b) := by simpa only [mem_ball,dist_eq_norm,add_sub_cancel_right,not_lt] using hv.le
  let ν := μ.map (fun z => restrictConfiguration (ball o (4*b))ᶜ (cfg z))
  let : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map
    ((measurable_restrictConfiguration _ measurableSet_ball.compl).comp hc).aemeasurable
  exact (free_core_window_probability hp hc hd o start (v+o) b s₀ δ L hf).le.trans (h₂ _ ν)

/-- The projected ordinary walk satisfies the one-core exception on the entire initialized band. -/
theorem free_core_base_h2.{u} :
    ∃ A₀ h₀ : ℝ, 1 ≤ A₀ ∧ 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ h α : ℝ, 0 < h → h ≤ 1/4 → 0 < α → 20*α < h₁ → 6*α < h/4 → ∀ᶠ d : ℕ in atTop,
      ∀ (o start : Space d) (b : ℕ), Real.exp (2*A₀*d) ≤ b → (b:ℝ) ≤ Real.sqrt (baseHorizon α d)/10 →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → Measurable cfg → ∀ a : ℝ, 0 ≤ a →
      let ε := (1/(10*((d:ℝ)+a+1)))/100
      let δ := ε/(10*((d:ℝ)+1))
      let L := ⌈(b:ℝ)^ε⌉₊
      (poissonGreedyLaw μ cfg start) {W | (fun i => (freeQuery W i).project (ball o (4*(b:ℝ)))) ∈
        failedCoreWindow o b (Real.exp (h*d)) δ L} ≤ ENNReal.ofReal (Real.exp (-(Real.log b)^2)) := by
  obtain ⟨A,H,hA,hH,base⟩ := base_h2.{u,0}
  refine ⟨A,H,hA,hH,?_⟩
  intro h₁ hp₁ hu₁ h α hh hu hα hα₁ hα₂
  filter_upwards [base h₁ hp₁ hu₁ h α hh hu hα hα₁ hα₂,eventually_gt_atTop 0] with d run hd
  intro o start b hlow hhigh Ω _ μ cfg hp hc a ha ε δ L
  apply free_core_of_h2 hp hc hd
  intro π ν _
  simpa only [failedCoreWindow,mem_ofPred_eq] using run o b hlow hhigh hp hc π ν a ha

end Capacity.Paper62
