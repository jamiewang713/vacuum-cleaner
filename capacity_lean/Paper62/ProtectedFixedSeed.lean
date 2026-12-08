import Paper62.FreeCoreWindow

/-! A controller with an independent external seed is an integral of
deterministic controllers with the very same observed query traces. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Capacity.Paper62.ProtectedPolicy
variable {d : ℕ} {E : Type*} [MeasurableSpace E] {D : Set (Space d)}

def fixedSeed (π : ProtectedPolicy d D E) (e : E) : ProtectedPolicy d D Unit where
  action n p := π.action n (e,p.2)
  measurable_action n := (π.measurable_action n).comp (measurable_const.prodMk measurable_snd)
  exterior_cutoff n p := π.exterior_cutoff n (e,p.2)
  next_center n p := π.next_center n (e,p.2)

theorem fixedSeed_queryTrace (π : ProtectedPolicy d D E) (e : E) (q : Configuration d) :
    (π.fixedSeed e).queryTrace () q=π.queryTrace e q := by
  have hist (n : ℕ) : (π.fixedSeed e).history () q n=π.history e q n := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [history,ih]; rfl
  funext n
  change (π.fixedSeed e).observe n () ((π.fixedSeed e).history () q n) q=π.observe n e (π.history e q n) q
  rw [hist] <;> rfl

set_option maxHeartbeats 1200000 in
theorem trace_probability_of_fixed_seeds {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {cfg : Ω → Configuration d} (hc : Measurable cfg) (mD : MeasurableSet D) (A : Set (ℕ → ProtectedQuery d))
    (mA : MeasurableSet A) (p : ℝ≥0∞)
    (bound : ∀ τ : ProtectedPolicy d D Unit, ((Measure.dirac ()).prod μ) {z | τ.queryTrace z.1 (cfg z.2)∈A}≤p)
    (π : ProtectedPolicy d D E) (ν : Measure E) [IsProbabilityMeasure ν] :
    (ν.prod μ) {z | π.queryTrace z.1 (cfg z.2)∈A}≤p := by
  let inputs (z : E × Ω) : E × Configuration d := (z.1,cfg z.2)
  have mi : Measurable inputs := measurable_fst.prodMk (hc.comp measurable_snd)
  let run (z : E × Configuration d) := π.queryTrace z.1 z.2
  have mr : Measurable run := π.measurable_queryTrace mD
  change (ν.prod μ) ((run ∘ inputs) ⁻¹' A)≤p
  have m : Measurable (run ∘ inputs) := mr.comp mi
  rw [Measure.prod_apply (mA.preimage m)]
  have each (e : E) : μ {z | π.queryTrace e (cfg z)∈A}≤p := by
    have one := bound (π.fixedSeed e)
    have eq : {z : Unit × Ω | (π.fixedSeed e).queryTrace z.1 (cfg z.2)∈A}=univ ×ˢ {z | π.queryTrace e (cfg z)∈A} := by
      ext ⟨u,z⟩; cases u; simp [fixedSeed_queryTrace]
    rwa [eq,Measure.prod_prod,measure_univ,one_mul] at one
  change (∫⁻ x, μ {z | π.queryTrace x (cfg z)∈A} ∂ν)≤p
  simpa only [lintegral_const,measure_univ,mul_one] using lintegral_mono (μ:=ν) each

end Capacity.Paper62.ProtectedPolicy

