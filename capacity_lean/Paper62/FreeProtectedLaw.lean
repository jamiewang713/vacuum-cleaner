import Paper62.FreeProtectedSimulation
import Paper62.ProtectedSearchExterior

/-! The full projected ordinary trace has the law of an admissible
protected play with independent external randomness. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric
open scoped Classical ENNReal
namespace Capacity.Paper62
variable {d : ℕ} {D : Set (Space d)}

theorem ProtectedPolicy.queryTrace_restrictConfiguration {E : Type*} [MeasurableSpace E]
    (π : ProtectedPolicy d D E) (e : E) (q : Configuration d) :
    π.queryTrace e (restrictConfiguration D q) = π.queryTrace e q := by
  have obs (n : ℕ) (h : QueryHistory d n) : π.observe n e h (restrictConfiguration D q) = π.observe n e h q := by
    let a := π.action n (e,h)
    apply congrArg (queryRecord a.1 a.2)
    apply protectedSearch_local _ _ _ _ _ _ le_rfl
    exact fun z hz => ⟨fun h => ⟨h,hz.1.1⟩,fun h => h.1⟩
  have eq (n : ℕ) : π.history e (restrictConfiguration D q) n = π.history e q n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [ProtectedPolicy.history,ProtectedPolicy.history,ih,obs]
  funext n
  simp only [ProtectedPolicy.queryTrace,eq,obs]

theorem ProtectedPolicy.measurable_queryTrace {E : Type*} [MeasurableSpace E] (π : ProtectedPolicy d D E)
    (mD : MeasurableSet D) : Measurable (fun p : E × Configuration d => π.queryTrace p.1 p.2) := by
  apply measurable_pi_lambda
  intro n
  simpa only [Function.comp_def,π.history_apply_trace,Fin.val_last] using
    ((measurable_pi_apply (Fin.last n)).comp (π.measurable_history mD (n+1)))

theorem free_projected_trace_law {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d}
    (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg) (hd : 0 < d) (mD : MeasurableSet D)
    (bounded : Bornology.IsBounded D) (start fallback : Space d) (hf : fallback ∉ D) :
    let π := freeExteriorPolicy mD start fallback hf
    let ν := μ.map (fun z => restrictConfiguration Dᶜ (cfg z))
    μ.map (fun z n => (freeQuery (greedyPath (cfg z).1 start) n).project D) =
      (ν.prod μ).map (fun p => π.queryTrace p.1 (cfg p.2)) := by
  intro π ν
  let := hp.isProbabilityMeasure
  let ext (z : Ω) := restrictConfiguration Dᶜ (cfg z)
  let inner (z : Ω) := restrictConfiguration D (cfg z)
  have me : Measurable ext := (measurable_restrictConfiguration Dᶜ mD.compl).comp hc
  have mi : Measurable inner := (measurable_restrictConfiguration D mD).comp hc
  let : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map me.aemeasurable
  have pair : μ.map (fun z => (ext z,inner z)) = (ν.prod μ).map (Prod.map id inner) := by
    have indep := hp.restricted_configurations_independent mD.compl mD (Set.disjoint_left.mpr fun _ h => h)
    rw [indep.map_prod_eq_prod_map_map me.aemeasurable mi.aemeasurable,← Measure.map_prod_map ν μ measurable_id mi,Measure.map_id]
  let run (p : Configuration d × Configuration d) := π.queryTrace p.1 p.2
  have mr : Measurable run := π.measurable_queryTrace mD
  calc
    _ = μ.map (run ∘ fun z => (ext z,inner z)) := by
      apply Measure.map_congr
      filter_upwards [free_projected_trace_ae hp hd mD bounded start fallback hf] with z hz
      change _ = π.queryTrace (ext z) (restrictConfiguration D (cfg z))
      rw [π.queryTrace_restrictConfiguration]; exact (funext (hz ·)).symm
    _ = (μ.map (fun z => (ext z,inner z))).map run := (Measure.map_map mr (me.prodMk mi)).symm
    _ = ((ν.prod μ).map (Prod.map id inner)).map run := congrArg (Measure.map run) pair
    _ = (ν.prod μ).map (run ∘ Prod.map id inner) := Measure.map_map mr (measurable_id.prodMap mi)
    _ = _ := by
      apply congrArg (fun f => (ν.prod μ).map f)
      funext p
      exact π.queryTrace_restrictConfiguration p.1 (cfg p.2)

end Capacity.Paper62
