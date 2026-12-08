import Paper62.FreshSuffixTest
import Capacity.PoissonTranslation

/-! The common-proposal segment comparison used in the proof of Lemma 6.2. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace Capacity.Paper62

/-- A test of length T after cut n, against a Brownian motion independent of the entire prefix. -/
def entranceComparison {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (cfg : Ω → Configuration d) (n T : ℕ) (tol loss : ℝ) : Prop :=
  ∃ σ ∈ Icc (0.1:ℝ) 0.4, ∃ M : Measure ((ℕ → Ω) × BrownianTrajectory d),
    IsProbabilityMeasure M ∧ HasLaw Prod.fst (Measure.infinitePi (fun _ : ℕ => μ)) M ∧
    StandardBrownianMotion (fun t w => w.2 t) M ∧
    IndepFun (fun w => fun j : Fin n => w.1 j.val) Prod.snd M ∧
    M.real {w | ∃ j ≤ T, tol < dist (intervalEndpoint cfg 0 (n+j) w.1-intervalEndpoint cfg 0 n w.1) (σ • w.2 j)} ≤ loss

theorem entrance_walk_law {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg) (hd : 0<d) (z : Space d) :
    HasLaw (fun w j => z+intervalEndpoint cfg 0 j w) (poissonGreedyLaw μ cfg z) (Measure.infinitePi (fun _ : ℕ => μ)) := by
  let shift := fun v : Path d => fun j => z+v j
  have m : Measurable shift := measurable_pi_lambda _ fun j => measurable_const.add (measurable_pi_apply j)
  refine ⟨(m.comp (measurable_intervalPath hc 0)).aemeasurable,?_⟩
  rw [congrFun hp.poissonGreedyLaw_eq_translatedFreshLaw z,translatedFreshLaw,← intervalPath_law hp hc hd 0,
    Measure.map_map m (measurable_intervalPath hc 0)]
  rfl

end Capacity.Paper62

