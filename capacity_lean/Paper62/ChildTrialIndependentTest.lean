import Paper62.ParentBrownianChildTrial

/-! Integrate the inward, avoiding Brownian event over the random
burn-in endpoint, keeping the comparison failure on its original joint law. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal Classical
namespace Capacity.Paper62

def childBrownianTrial {d : ℕ} {ι : Type*} (S : Finset ι) (c : ι → Space d) (o w v : Space d)
    (σ R r C : ℝ) (b m H : ℕ) (f : BrownianTrajectory d) : Prop :=
  (∀ j∈Finset.Icc b H, dist (v+σ • f (j-b:ℕ)) w<0.8*R) ∧
  (∀ j∈Finset.Icc (H/2) H, dist (v+σ • f (j-b:ℕ)) o≤R-R/d) ∧
  ∀ i∈S, ∀ j∈Finset.Icc m H, 2*r+C*(j:ℝ)^(0.48:ℝ)<dist (v+σ • f (j-b:ℕ)) (c i)

theorem independent_child_trial {d : ℕ} {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (S : Finset ι) (c : ι → Space d) (o w : Space d) (σ R r C : ℝ) (b m H : ℕ)
    {X : Ω → Space d} {B : Ω → BrownianTrajectory d} (mX : Measurable X) (mB : Measurable B) (ind : IndepFun X B P)
    {p : ℝ} (pp : 0≤p) (pu : p≤1)
    (trial : ∀ v : Space d, dist v w≤r/10 → p≤(P.map B).real {f | childBrownianTrial S c o w v σ R r C b m H f}) :
    p≤P.real {z | dist (X z) w≤r/10 → childBrownianTrial S c o w (X z) σ R r C b m H (B z)} := by
  let G := {z : Space d × BrownianTrajectory d | dist z.1 w≤r/10 → childBrownianTrial S c o w z.1 σ R r C b m H z.2}
  have V (j : ℕ) : Measurable (fun z : Space d × BrownianTrajectory d => z.1+σ • z.2 (j-b:ℕ)) :=
    measurable_fst.add (((measurable_trajectory_eval _).comp measurable_snd).const_smul σ)
  have mG : MeasurableSet G := by
    have split : G={z : Space d × BrownianTrajectory d | dist z.1 w≤r/10}ᶜ ∪
        {z | childBrownianTrial S c o w z.1 σ R r C b m H z.2} := by ext z; simp only [G,mem_setOf_eq,mem_union,mem_compl_iff,imp_iff_not_or]
    rw [split]
    apply (measurableSet_le (measurable_fst.dist measurable_const) measurable_const).compl.union
    simp only [childBrownianTrial,ofPred_and,ofPred_forall]
    refine (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => measurableSet_lt ((V j).dist measurable_const) measurable_const).inter
      ((MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => measurableSet_le ((V j).dist measurable_const) measurable_const).inter ?_)
    exact S.measurableSet_biInter fun i _ => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_lt measurable_const ((V j).dist measurable_const)
  let : IsProbabilityMeasure (P.map B) := Measure.isProbabilityMeasure_map mB.aemeasurable
  let : IsProbabilityMeasure (P.map X) := Measure.isProbabilityMeasure_map mX.aemeasurable
  have each (v : Space d) : ENNReal.ofReal p≤(P.map B) ((fun f => (v,f)) ⁻¹' G) := by
    by_cases ok : dist v w≤r/10
    · have gain := ENNReal.ofReal_le_ofReal (trial v ok)
      rw [show (fun f => (v,f)) ⁻¹' G={f | childBrownianTrial S c o w v σ R r C b m H f} by ext f; simp [G,ok],
        ← ENNReal.ofReal_toReal (measure_ne_top (P.map B) _)]
      exact gain
    · rw [show (fun f => (v,f)) ⁻¹' G=univ by ext f; simp [G,ok],measure_univ]
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal pu
  have enough : ENNReal.ofReal p≤P ((fun z => (X z,B z)) ⁻¹' G) := by
    rw [← Measure.map_apply (mX.prodMk mB) mG,ind.map_prod_eq_prod_map_map mX.aemeasurable mB.aemeasurable,Measure.prod_apply mG]
    simpa only [lintegral_const,measure_univ,mul_one] using (lintegral_mono (μ:=P.map X) each)
  change p≤(P ((fun z => (X z,B z)) ⁻¹' G)).toReal
  simpa only [ENNReal.toReal_ofReal pp] using (ENNReal.toReal_mono (measure_ne_top P _) enough)

end Capacity.Paper62

