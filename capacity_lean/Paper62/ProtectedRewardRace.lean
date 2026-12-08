import Paper62.ProtectedRewardLaw

/-! The conditional product calculation on page 9 for numerical
continuation rewards. A losing region uses its own payoff at the
radius observed in the completed global record. -/

noncomputable section
open MeasureTheory Set Metric
open scoped NNReal ENNReal Classical

namespace Capacity.Paper62

def projectedQueryReward {d : ℕ} (U : Set (Space d)) (c : Space d) (L : ℝ≥0)
    (g : Space d → ℝ) (h : ℝ → ℝ) : QueryOutcome d → ℝ :=
  Sum.elim (fun w => if w ∈ U then g w else h (dist c w)) (fun _ => h L)

theorem measurable_projectedQueryReward {d : ℕ} {U : Set (Space d)} (hU : MeasurableSet U)
    (c : Space d) (L : ℝ≥0) {g : Space d → ℝ} {h : ℝ → ℝ} (mg : Measurable g) (mh : Measurable h) :
    Measurable (projectedQueryReward U c L g h) :=
  (Measurable.ite hU mg (mh.comp (measurable_const.dist measurable_id))).sumElim measurable_const

def survivingQueryReward {d : ℕ} (U : Set (Space d)) (c : Space d) (h : ℝ → ℝ) (r : ℝ) : ℝ :=
  Real.exp (-volume.real (ball c r ∩ U)) * h r

private theorem rn_void_product {d : ℕ} {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg) (hd : 0 < d)
    (I : Finset ι) (U : ι → Set (Space d)) (hU : ∀ i, MeasurableSet (U i))
    (hdj : (I : Set ι).PairwiseDisjoint U) (c : Space d) (l : ℝ≥0) :
    ENNReal.ofReal (Real.exp (-volume.real (ball c l ∩ ⋃ j ∈ I, U j))) =
      ∏ j ∈ I, ENNReal.ofReal (Real.exp (-volume.real (ball c l ∩ U j))) := by
  have h := (protectedSearch_no_hit hp (I.measurableSet_biUnion fun i _ => hU i) c l).symm.trans
    (protected_race_no_hit hp I U (fun i _ => hU i) hdj c l)
  simpa only [inter_comm (⋃ j ∈ I, U j),Measure.real,marked_closedBall_volume_eq_ball hd] using h

/-- Exact expectation on the global Poisson cloud, split into the
all-region miss and the mutually exclusive winning regions. -/
theorem protected_reward_race {d : ℕ} {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    {μ : Measure Ω} {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg)
    (hd : 0 < d) (I : Finset ι) (U : ι → Set (Space d)) (hU : ∀ i, MeasurableSet (U i))
    (hdj : (I : Set ι).PairwiseDisjoint U) (c : Space d) (L : ℝ≥0)
    (g : ι → Space d → ℝ) (h : ι → ℝ → ℝ) (mg : ∀ i, Measurable (g i)) (mh : ∀ i, Measurable (h i)) :
    let O (ω : Ω) := protectedSearch (⋃ j ∈ I, U j) c L (cfg ω)
    let b (i : ι) := survivingQueryReward (U i) c (h i)
    (∫⁻ ω, ∏ j ∈ I, ENNReal.ofReal (projectedQueryReward (U j) c L (g j) (h j) (O ω)) ∂μ) =
      (∏ j ∈ I, ENNReal.ofReal (b j L)) + ∑ i ∈ I, ∫⁻ r in Ioc 0 (L:ℝ),
        ∏ j ∈ I.erase i, ENNReal.ofReal (b j r) ∂winningRadiusMeasure (U i) c (g i) := by
  intro O b
  let W := ⋃ j ∈ I, U j
  let payoff (o : QueryOutcome d) := ∏ j ∈ I, ENNReal.ofReal (projectedQueryReward (U j) c L (g j) (h j) o)
  have mp : Measurable payoff := Finset.measurable_fun_prod _ fun j _ =>
    ENNReal.measurable_ofReal.comp (measurable_projectedQueryReward (hU j) c L (mg j) (mh j))
  let v (i : ι) (r : ℝ) := ENNReal.ofReal (Real.exp (-volume.real (ball c r ∩ U i)))
  have bb (i : ι) (r : ℝ) : ENNReal.ofReal (b i r) = v i r * ENNReal.ofReal (h i r) :=
    ENNReal.ofReal_mul (Real.exp_pos _).le
  have mf (i : ι) : Measurable (fun r => ∏ j ∈ I.erase i, ENNReal.ofReal (b j r)) :=
    Finset.measurable_fun_prod _ fun j _ => ENNReal.measurable_ofReal.comp
      ((Real.measurable_exp.comp (continuous_marked_ball_volume_toReal hd c (hU j)).measurable.neg).mul (mh j))
  change (∫⁻ ω, payoff (protectedSearch W c L (cfg ω)) ∂μ) = _
  rw [protected_query_lintegral hp hc hd (I.measurableSet_biUnion fun i _ => hU i) c L payoff mp]
  congr 1
  · rw [inter_comm W,Measure.real,marked_closedBall_volume_eq_ball hd]
    change ENNReal.ofReal (Real.exp (-volume.real (ball c L ∩ W))) *
      (∏ j ∈ I, ENNReal.ofReal (h j L)) = _
    rw [rn_void_product hp hd I U hU hdj c L]
    simp_rw [bb]
    exact Finset.prod_mul_distrib.symm
  · let B (i : ι) := closedBall c (L:ℝ) ∩ U i
    have he : closedBall c (L:ℝ) ∩ W = ⋃ i ∈ I, B i := by simp [W,B,inter_iUnion]
    have hm (i : ι) : MeasurableSet (B i) := measurableSet_closedBall.inter (hU i)
    rw [he,lintegral_biUnion_finset (fun i hi j hj hij => (hdj hi hj hij).mono
      (inter_subset_right : B i ⊆ U i) (inter_subset_right : B j ⊆ U j)) (fun i _ => hm i)]
    apply Finset.sum_congr rfl
    intro i hi
    rw [winningRadiusMeasure_lintegral hd (hU i) c (mg i) L (mf i)]
    apply setLIntegral_congr_fun (hm i)
    intro w hw
    let r := dist c w
    have hw_i : w ∈ U i := hw.2
    have hf : payoff (.inl w) = ENNReal.ofReal (g i w) * ∏ j ∈ I.erase i, ENNReal.ofReal (h j r) := by
      dsimp only [payoff]
      rw [← I.mul_prod_erase _ hi]
      simp only [projectedQueryReward,Sum.elim_inl,if_pos hw_i]
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      have hw_j : w ∉ U j := Set.disjoint_left.mp
        (hdj hi (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm) hw_i
      rw [if_neg hw_j]
    dsimp only
    have hv := rn_void_product hp hd I U hU hdj c (nndist c w)
    simp only [coe_nndist] at hv
    rw [hf,hv,ENNReal.ofReal_mul (Real.exp_pos _).le]
    simp_rw [bb]
    rw [Finset.prod_mul_distrib]
    change (∏ j ∈ I, v j r) * _ = _
    rw [← I.mul_prod_erase (fun j => v j r) hi]
    change (v i r * ∏ j ∈ I.erase i, v j r) *
      (ENNReal.ofReal (g i w) * ∏ j ∈ I.erase i, ENNReal.ofReal (h j r)) =
      (v i r * ENNReal.ofReal (g i w)) *
      ((∏ j ∈ I.erase i, v j r) * ∏ j ∈ I.erase i, ENNReal.ofReal (h j r))
    ac_rfl

end Capacity.Paper62
