import Paper62.IndependentSuffixCoupling
import Capacity.CouplingExtension

/-! Realizing a path-based Brownian test on fresh proposals at a deterministic cut. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Capacity.Paper62

theorem fresh_suffix_path_coupling {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg)
    (hc : Measurable cfg) (hd : 0 < d) {Q : Measure (Path d × BrownianTrajectory d)} [IsProbabilityMeasure Q]
    (walk : HasLaw Prod.fst (poissonGreedyLaw μ cfg 0) Q)
    (br : StandardBrownianMotion (fun t z => z.2 t) Q) (s : ℕ) :
    ∃ M : Measure ((ℕ → Ω) × BrownianTrajectory d), IsProbabilityMeasure M ∧
      HasLaw Prod.fst (Measure.infinitePi (fun _ : ℕ => μ)) M ∧
      StandardBrownianMotion (fun t z => z.2 t) M ∧
      HasLaw (fun z => (intervalPath cfg s z.1,z.2)) Q M ∧
      IndepFun (fun z => fun j : Fin s => z.1 j.val) Prod.snd M := by
  let ν := Measure.infinitePi (fun _ : ℕ => μ)
  let γ := Q.map Prod.swap
  let : IsProbabilityMeasure γ := Measure.isProbabilityMeasure_map measurable_swap.aemeasurable
  let Y := intervalPath cfg s
  have mY : Measurable Y := measurable_intervalPath hc s
  have same : ν.map Y = γ.map Prod.snd := by
    rw [show γ=Q.map Prod.swap from rfl,Measure.map_map measurable_snd measurable_swap]
    exact (intervalPath_law hp hc hd s).trans walk.map_eq.symm
  let A := couplingExtension γ ν Y mY
  have hν := couplingExtension_fst γ ν Y mY
  have joint := couplingExtension_joint γ ν Y mY same
  have swap : HasLaw Prod.swap Q γ := by
    refine ⟨measurable_swap.aemeasurable,?_⟩
    dsimp only [γ]; rw [Measure.map_map measurable_swap measurable_swap]; simp
  have law : HasLaw (fun w : (ℕ → Ω) × BrownianTrajectory d => (Y w.1,w.2)) Q A := swap.comp joint
  have hB : StandardBrownianMotion (fun t w => w.2 t) A := br.pullback (mY.comp measurable_fst |>.prodMk measurable_snd) law
  obtain ⟨M,hM,stream,hB',tail,ind⟩ := independent_suffix_coupling hν hB s
  refine ⟨M,hM,stream,hB',?_,ind⟩
  let after (w : (ℕ → Ω) × BrownianTrajectory d) := (fun i : ℕ => w.1 (s+i),w.2)
  let test (w : (ℕ → Ω) × BrownianTrajectory d) := (intervalPath cfg 0 w.1,w.2)
  have ma : Measurable after := (measurable_pi_lambda _ fun i => (measurable_pi_apply (s+i)).comp measurable_fst).prodMk measurable_snd
  have mt : Measurable test := ((measurable_intervalPath hc 0).comp measurable_fst).prodMk measurable_snd
  have eq : test ∘ after = fun w => (Y w.1,w.2) := by
    funext w
    simp [test,after,Y,intervalPath]
  have push : HasLaw test Q (A.map after) := ⟨mt.aemeasurable,(Measure.map_map mt ma).trans (eq ▸ law.map_eq)⟩
  rw [← eq]
  exact push.comp tail

end Capacity.Paper62
