import Paper62.ProtectedSearchExterior
import Capacity.PoissonWindowTilt
import Capacity.PoissonNoTies

/-! The exponential weight for marked points in a bounded Poisson window.
A clipped query splits its count into the observed marked hit and the
still unseen count. -/

noncomputable section
open MeasureTheory ProbabilityTheory Metric Set
open scoped NNReal ENNReal Classical

namespace Capacity.Paper62

/-- The counting-process exponential for marked volume v and count n. -/
def countExponential (θ v : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp ((1-Real.exp θ)*v + θ*n))

theorem countExponential_add (θ u v : ℝ) (i j : ℕ) :
    countExponential θ (u+v) (i+j) = countExponential θ u i * countExponential θ v j := by
  simp only [countExponential,Nat.cast_add]
  rw [show (1-Real.exp θ)*(u+v)+θ*(i+j) =
    ((1-Real.exp θ)*u+θ*i)+((1-Real.exp θ)*v+θ*j) by ring,Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le]

theorem measurable_countExponential {X : Type*} [MeasurableSpace X] (θ : ℝ)
    {v : X → ℝ} (mv : Measurable v) {n : X → ℕ} (mn : Measurable n) :
    Measurable (fun x => countExponential θ (v x) (n x)) :=
  (((mv.const_mul _).add (((measurable_of_countable (fun k : ℕ => (k:ℝ))).comp mn).const_mul θ)).exp).ennreal_ofReal

theorem window_countExponential_mean {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg)
    (W : PoissonWindow d) (θ : ℝ) :
    ∫⁻ ω, countExponential θ (volume.real W.1) (configurationCount W (cfg ω)) ∂μ = 1 := by
  let r := poissonWindowRate W
  let b := Real.exp θ
  have hs : HasSum (fun n : ℕ => (Real.exp (-(r:ℝ)) * (r:ℝ)^n / n.factorial) * b^n)
      (Real.exp ((b-1)*(r:ℝ))) := by
    have h := (NormedSpace.expSeries_div_hasSum_exp (b*(r:ℝ))).mul_left (Real.exp (-(r:ℝ)))
    rw [← Real.exp_eq_exp_ℝ,← Real.exp_add,show -(r:ℝ)+b*(r:ℝ) = (b-1)*(r:ℝ) by ring] at h
    rw [show (fun n : ℕ => (Real.exp (-(r:ℝ)) * (r:ℝ)^n / n.factorial) * b^n) =
      (fun n : ℕ => Real.exp (-(r:ℝ)) * ((b*(r:ℝ))^n / n.factorial)) by
      funext n
      rw [mul_pow]
      ring]
    exact h
  have hi : Integrable (fun n : ℕ => b^n) (poissonMeasure r) := by
    rw [integrable_poissonMeasure_iff]
    simpa only [Real.norm_eq_abs,abs_pow,abs_of_pos (show 0 < b from Real.exp_pos θ)] using hs.summable
  have hm : ∫ n : ℕ, b^n ∂poissonMeasure r = Real.exp ((b-1)*(r:ℝ)) := by
    rw [integral_poissonMeasure]
    simpa only [smul_eq_mul] using hs.tsum_eq
  have he (n : ℕ) : countExponential θ (volume.real W.1) n =
      ENNReal.ofReal (Real.exp ((1-b)*(r:ℝ))) * ENNReal.ofReal (b^n) := by
    unfold countExponential
    rw [Real.exp_add,mul_comm θ,Real.exp_nat_mul,ENNReal.ofReal_mul (Real.exp_pos _).le]
    rfl
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    (hp.count_law W).lintegral_comp (f := fun n => ENNReal.ofReal (b^n)) (.of_discrete),
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun n => pow_nonneg (Real.exp_pos _).le n),hm,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,
    show (1-b)*(r:ℝ)+(b-1)*(r:ℝ) = 0 by ring,Real.exp_zero,ENNReal.ofReal_one]

/-- The number of marked atoms disclosed by the hit or miss record. -/
def queryMarkedCount {d : ℕ} (W : Set (Space d)) : QueryOutcome d → ℕ :=
  Sum.elim (W.indicator (fun _ => 1)) (fun _ => 0)

theorem measurable_queryMarkedCount {d : ℕ} {W : Set (Space d)} (mW : MeasurableSet W) :
    Measurable (queryMarkedCount W) := (measurable_const.indicator mW).sumElim measurable_const

theorem count_in_query_ball {d : ℕ} {U : Set (Space d)} (c : Space d) (L : ℝ≥0)
    (W : PoissonWindow d) (hw : W.1 ⊆ U) (q : Configuration d) (ht : InjOn (dist c) q.1) :
    let o := protectedSearch U c L q
    configurationCount (windowIntersection (closedBall c (queryRecord c L o).radius) measurableSet_closedBall W) q =
      queryMarkedCount W.1 o := by
  intro o
  cases he : o with
  | inl w =>
    have hw' := protectedSearch_hit_spec (show protectedSearch U c L q = .inl w from he)
    have unique (z) (hz : z ∈ q.1 ∩ (W.1 ∩ closedBall c (dist c w))) : z = w := by
      have hzw : dist c z ≤ dist c w := (dist_comm c z).trans_le hz.2.2
      have hzl : z ∈ closedBall c L := closedBall_subset_closedBall
        ((dist_comm c w).trans_le hw'.1.1.2.2) hz.2.2
      exact ht hz.1 hw'.1.1.1 (le_antisymm hzw (hw'.2 z ⟨⟨hz.1,hw hz.2.1,hzl⟩,by simp⟩).1)
    change (q.1 ∩ (W.1 ∩ closedBall c (dist c w))).ncard = W.1.indicator (fun _ => 1) w
    by_cases h : w ∈ W.1
    · rw [indicator_of_mem h,show q.1 ∩ (W.1 ∩ closedBall c (dist c w)) = {w} from
        Set.Subset.antisymm (fun z hz => unique z hz) (singleton_subset_iff.mpr
          ⟨hw'.1.1.1,h,mem_closedBall.mpr (by rw [dist_comm])⟩),Set.ncard_singleton]
    · rw [indicator_of_notMem h,show q.1 ∩ (W.1 ∩ closedBall c (dist c w)) = ∅ from
        eq_empty_iff_forall_notMem.mpr fun z hz => h (unique z hz ▸ hz.2.1),Set.ncard_empty]
  | inr t =>
    cases t
    have hm := (protectedSearch_none_iff U c L q).mp he
    change (q.1 ∩ (W.1 ∩ closedBall c L)).ncard = 0
    rw [show q.1 ∩ (W.1 ∩ closedBall c L) = ∅ from eq_empty_iff_forall_notMem.mpr
      fun z hz => Set.disjoint_left.mp hm hz.1 ⟨hw hz.2.1,hz.2.2⟩,Set.ncard_empty]

end Capacity.Paper62
