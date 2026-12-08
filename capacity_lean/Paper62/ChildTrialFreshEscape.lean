import Paper62.ChildTrialBurnIn
import Paper62.ChildTrialPathTransfer
import Paper62.ChildTrialWalkCoupling
import Paper62.ChildTrialIndependentTest
import Paper62.ChildTrialHistoryHit

/-! The page-24 single-trial escape probability from an observed relaxed
landing, for the original fresh walk tested against that protected history. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Metric Set
open scoped ENNReal Classical
namespace Capacity.Paper62

theorem child_trial_fresh_escape.{u,v} :
    ∃ p h₀ : ℝ, 0<p ∧ p≤1 ∧ 0<h₀ ∧ ∀ h₁ : ℝ, 0<h₁ → h₁≤h₀ → ∀ α A a h : ℝ,
      0<α → 20*α<h₁ → 0≤A → 0≤a → 0<h → 6*h<Real.log 1.02 →
      ∀ᶠ d : ℕ in atTop, ∀ T : ℕ, baseHorizon α d<T →
      let R := ⌊Real.sqrt T/10⌋₊
      let ε := (1/(10*((d:ℝ)+a+1)))/100
      let δ := ε/(10*((d:ℝ)+1))
      let r := ⌈(R:ℝ)^δ⌉₊
      let k := ⌈20*δ⁻¹^2*Real.log R⌉₊
      let m := ⌈40*(r:ℝ)^2⌉₊
      let H := 2*⌈(R:ℝ)^2/(d:ℝ)^2⌉₊
      let s₀ := Real.exp (h*d)
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → Measurable cfg →
      (∀ j∈Finset.Ioc (d^100) (T-1), poissonGreedyLaw μ cfg 0 {Y | ‖Y j‖≤(j:ℝ)^(1/4:ℝ)}≤ENNReal.ofReal (((j:ℝ)^10)⁻¹)) →
      earlierCoreWindows μ cfg (baseHorizon α d) T A s₀ ε δ →
      ∀ {ι : Type*} (S : Finset ι) (c : ι → Space d) (i₀ : ι), S.card=k →
      (∀ i∈S, i≠i₀ → (r:ℝ)*(Real.log R)^2≤dist (c i₀) (c i)) →
      ∀ (o w : Space d), dist w o≤(R:ℝ)+R/d → dist w (c i₀)≤2*(r:ℝ) →
      ∀ {E : Type v} [MeasurableSpace E] (π : ProtectedPolicy d (ball o (4*(R:ℝ))) E) (e : E) (q : Configuration d) (n : ℕ),
      let tr := π.queryTrace e q
      (tr n).discovery=some w →
      (∀ s∈Icc s₀ (R:ℝ), protectedMass (ball o (4*(R:ℝ))) tr (n+1) (ball w s)≤ENNReal.ofReal (s^6)) →
      ENNReal.ofReal p≤escapeProbability μ cfg (ball o (4*(R:ℝ))) (ball o R) (⋃ i∈S,ball (c i) (2*(r:ℝ)))
        (protectedHistory (ball o (4*(R:ℝ))) tr (n+1)) m H w := by
  obtain ⟨p,pp,pu,brown⟩ := parent_brownian_child_trial
  obtain ⟨C,h₀,cp,h0,test⟩ := child_trial_walk_coupling.{u}
  refine ⟨p/2,h₀,half_pos pp,by linarith only [pp,pu],h0,?_⟩
  intro h₁ h1 low α A a h pos sep hA ap hpos gap
  let η := p/8
  have ep : 0<η := div_pos pp (by norm_num)
  filter_upwards [test h₁ h1 low α A a h η pos sep hA ap hpos gap ep,brown α a C pos ap cp,
    child_trial_comparison_scales pos ap cp,child_trial_burn_in (a:=a) pos ap,
    protected_trial_history_hit.{u,v} hpos gap ep,parent_window_scales pos ap h,
    eventually_ge_atTop 25,tendsto_natCast_atTop_atTop.eventually_ge_atTop (1/η)] with d test brown clock burn avoid sizes hd price
  intro T beyond R ε δ r k m H s₀ Ω _ μ _ cfg poisson hc prior windows ι S c i₀ card separate o w start core E _ π e q n tr hit relaxed
  let b := ⌊(r:ℝ)^(0.1:ℝ)⌋₊
  have dr : (25:ℝ)≤d := by exact_mod_cast hd
  have dp : 0<(d:ℝ) := by linarith only [dr]
  obtain ⟨dd,ratio,_,init,_⟩ := sizes T beyond
  change (d:ℝ)^2≤(r:ℝ) at dd
  change 1000*(r:ℝ)≤(R:ℝ) at ratio
  change Real.exp (2*h*d)≤(r:ℝ) at init
  have rp := (sq_pos_of_pos dp).trans_le dd
  have R10 : 10≤(R:ℝ) := by nlinarith only [dr,dd,ratio,sq_nonneg ((d:ℝ)-25)]
  have Rp : 0<(R:ℝ) := by linarith only [R10]
  have width := div_le_div_of_nonneg_left Rp.le (by norm_num : (0:ℝ)<25) dr
  have cut : s₀≤(r:ℝ) := (Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hpos.le dp.le] : h*d≤2*h*d)).trans init
  have inner : ball w s₀⊆ball o (4*(R:ℝ)) := by
    intro z hz; apply mem_ball.mpr; linarith only [mem_ball.mp hz,dist_triangle z w o,start,cut,ratio,rp,width,Rp]
  obtain ⟨b2,bm,bh,earlier,_,db,clear⟩ := clock T beyond
  change 2≤b at b2
  change b≤m at bm
  change b≤H/2 at bh
  change 2*H<T at earlier
  change (d:ℝ)≤Real.log b at db
  change ∀ j≤H, C*(j:ℝ)^(0.48:ℝ)<(R:ℝ)/d at clear
  let D := ball o (4*(R:ℝ))
  let Q := ⋃ i∈S, ball (c i) (2*(r:ℝ))
  let F := protectedHistory D tr (n+1)
  let law := poissonGreedyLaw μ cfg w
  let Z := (ℕ → Ω) × BrownianTrajectory d
  let W (z : Z) (j : ℕ) := w+intervalEndpoint cfg 0 j z.1
  obtain ⟨σ,diff,M,prob,br,inputs⟩ := test T beyond poisson hc prior windows
  let := prob
  obtain ⟨walk,ind,bad⟩ := inputs w
  let X (z : Z) := W z b
  have eval (z : Z) : freezePath b (W z) b=X z := by simp only [freezePath,min_self,X]
  change IndepFun (fun z : Z => freezePath b (W z)) Prod.snd M at ind
  have independent : IndepFun X Prod.snd M := by
    simpa only [Function.comp_def,eval,id_eq] using ind.comp (measurable_pi_apply b) measurable_id
  have mX : Measurable X := measurable_const.add (((measurable_pi_apply b).comp (measurable_intervalPath hc 0)).comp measurable_fst)
  have hQ := standardBrownian_trajectory_law br (fun z => z.2.continuous)
  have ok := independent_child_trial S c o w σ R r C b m H mX measurable_snd independent pp.le pu
    (fun v near => brown T beyond hQ S c i₀ card separate diff o w v start core near)
  let early := {Y : Path d | ∃ j≤b, (r:ℝ)/10<dist (Y j) w}
  have me : MeasurableSet early := by
    simp only [early,ofPred_exists,ofPred_and]; exact MeasurableSet.iUnion fun j => (MeasurableSet.const _).inter (measurableSet_lt measurable_const ((measurable_pi_apply j).dist measurable_const))
  have bp : 0<(b:ℝ) := Nat.cast_pos.mpr (by omega)
  have pay : 1≤(b:ℝ)*η := (div_le_iff₀ ep).mp (price.trans (db.trans (by linarith only [Real.log_le_sub_one_of_pos bp])))
  have cost : Real.exp (-(b:ℝ))≤η := by
    rw [Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _)]
    nlinarith only [pay,mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b:ℝ)) ep.le,ep]
  have hE := (walk.measure_eq me).le.trans ((burn T beyond poisson w).trans (ENNReal.ofReal_le_ofReal cost))
  let old := {Y : Path d | ∃ j∈Finset.Icc 1 H, Y j∈F ∩ ball w (0.95*(R:ℝ))}
  have mF : MeasurableSet F := by rw [show F=completedSweep D (fun i : Fin (n+1) => tr i) from (completedSweep_eq_protectedHistory ..).symm]; exact (isClosed_completedSweep ..).measurableSet
  have mo : MeasurableSet old := by
    simp only [old,ofPred_exists,ofPred_and]; exact MeasurableSet.iUnion fun j => (MeasurableSet.const _).inter ((mF.inter measurableSet_ball).preimage (measurable_pi_apply j))
  have hO := (walk.measure_eq mo).le.trans (avoid poisson π e q n w hit R10 (cut.trans (by linarith only [rp,ratio])) inner relaxed H
    (fun j hj => prior j (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hj).1,by have := (Finset.mem_Ioc.mp hj).2; omega⟩)))
  let fail := {z : Z | ∃ j∈Finset.Icc b H, C*(j:ℝ)^(0.48:ℝ)<dist (W z j) (X z+σ • z.2 (j-b:ℕ))}
  let succ := capacityEscapeEvent D (ball o R) Q F m H
  have inc : {z : Z | dist (X z) w≤(r:ℝ)/10 → childBrownianTrial S c o w (X z) σ R r C b m H z.2}⊆
      ((W ⁻¹' succ ∪ W ⁻¹' early) ∪ W ⁻¹' old) ∪ fail := by
    intro z good
    by_contra lost
    have short (j : ℕ) (hj : j≤b) : dist (W z j) w≤(r:ℝ)/10 :=
      le_of_not_gt (fun h => lost (Or.inl (Or.inl (Or.inr ⟨j,hj,h⟩))))
    obtain ⟨motion,inward,away⟩ := good (short b le_rfl)
    apply lost
    refine Or.inl (Or.inl (Or.inl (child_trial_path_transfer S c o w (W z) (fun j => X z+σ • z.2 (j-b:ℕ)) F Rp
      (by linarith only [ratio]) width start bm bh short (fun j hj => le_of_not_gt (fun h => lost (Or.inr ⟨j,hj,h⟩))) clear motion inward away
      (fun j hj mem => lost (Or.inl (Or.inr ⟨j,hj,mem⟩))))))
  have total := ok.trans ((measureReal_mono (μ:=M) inc (measure_ne_top M _)).trans (measureReal_union_le _ _))
  have add := measureReal_union_le (μ:=M) (W ⁻¹' succ ∪ W ⁻¹' early) (W ⁻¹' old)
  have pair := measureReal_union_le (μ:=M) (W ⁻¹' succ) (W ⁻¹' early)
  have paidE : M.real (W ⁻¹' early)≤η := ENNReal.toReal_le_of_le_ofReal ep.le hE
  have paidO : M.real (W ⁻¹' old)≤η := ENNReal.toReal_le_of_le_ofReal ep.le hO
  have paidF : M.real fail≤η := ENNReal.toReal_le_of_le_ofReal ep.le bad
  have gain : p/2≤M.real (W ⁻¹' succ) := by dsimp only [η] at paidE paidO paidF; linarith only [total,add,pair,paidE,paidO,paidF,pp]
  have mQ : MeasurableSet Q := S.measurableSet_biUnion fun _ _ => measurableSet_ball
  have g := ENNReal.ofReal_le_ofReal (gain.trans_eq (walk.measureReal_eq (measurableSet_capacityEscapeEvent D measurableSet_ball mQ mF m H)))
  let := poisson.greedyLaw_isProbabilityMeasure w
  rwa [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] at g

end Capacity.Paper62

