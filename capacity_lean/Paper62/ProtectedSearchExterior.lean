import Paper62.ProtectedSearch
import Capacity.ConfigurationLawLimits
import Capacity.PoissonRegionIndependence
import Mathlib.MeasureTheory.Function.Floor

/-! The point configuration left unseen by a clipped, stopped radial search.
The independent-copy identity retains the full observed outcome. -/

noncomputable section
open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped NNReal ENNReal Classical Topology

namespace Capacity.Paper62

def queryExterior {d : ℕ} (U : Set (Space d)) (c : Space d) (L : ℝ≥0)
    (o : QueryOutcome d) (q : Configuration d) : Configuration d :=
  restrictConfiguration (U \ closedBall c (queryRecord c L o).radius) q

private theorem measurable_exterior_at {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {U : Set (Space d)} (hU : MeasurableSet U) (c : Space d) {r : Ω → ℝ} (hr : Measurable r)
    {q : Ω → Configuration d} (hq : Measurable q) :
    Measurable (fun w => restrictConfiguration (U \ closedBall c (r w)) (q w)) :=
  measurable_moving_restrictConfiguration hq ((hU.preimage measurable_snd).diff
    (measurableSet_le (measurable_snd.dist measurable_const) (hr.comp measurable_fst)))

private def shell (n : ℕ) (r : ℝ) := ⌈r*((n:ℝ)+1)⌉₊
private def upperRadius (n k : ℕ) : ℝ := k/((n:ℝ)+1)

private theorem radius_le_upper (n : ℕ) (r : ℝ) : r ≤ upperRadius n (shell n r) :=
  (le_div_iff₀ (by positivity)).mpr (Nat.le_ceil _)

private theorem upper_tendsto (r : ℝ) (hr : 0 ≤ r) :
    Tendsto (fun n => upperRadius n (shell n r)) atTop (𝓝 r) := by
  have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using h.const_add r) (fun n => radius_le_upper n r)
  intro n
  apply (div_le_iff₀ (by positivity)).mpr
  have he := Nat.ceil_lt_add_one (mul_nonneg hr (by positivity : (0:ℝ) ≤ n+1))
  dsimp [shell]
  rw [add_mul,div_mul_cancel₀ _ (by positivity)]
  exact he.le

private theorem eventually_exterior {d : ℕ} (U : Set (Space d)) (hU : Bornology.IsBounded U)
    (c : Space d) (q : Configuration d) (r : ℝ) (hr : 0 ≤ r) :
    ∀ᶠ n : ℕ in atTop, restrictConfiguration (U \ closedBall c (upperRadius n (shell n r))) q =
      restrictConfiguration (U \ closedBall c r) q := by
  obtain ⟨b,hb⟩ := hU.subset_closedBall c
  have hfin : (q.1 ∩ U).Finite := (q.2 c b).subset (fun _ hy => ⟨hy.1,hb hy.2⟩)
  have hAll : ∀ᶠ n : ℕ in atTop, ∀ y ∈ q.1 ∩ U,
      (dist y c ≤ upperRadius n (shell n r) ↔ dist y c ≤ r) := by
    apply (eventually_all_finite hfin).mpr
    intro y _
    by_cases hy : dist y c ≤ r
    · exact Eventually.of_forall fun n => iff_of_true (hy.trans (radius_le_upper n r)) hy
    · exact ((upper_tendsto r hr).eventually_lt_const (lt_of_not_ge hy)).mono fun _ h => iff_of_false h.not_ge hy
  filter_upwards [hAll] with n hn
  apply Subtype.ext
  ext y
  change y ∈ q.1 ∧ y ∈ U ∧ ¬dist y c ≤ _ ↔ y ∈ q.1 ∧ y ∈ U ∧ ¬dist y c ≤ r
  exact ⟨fun h => ⟨h.1,h.2.1,fun ht => h.2.2 ((hn y ⟨h.1,h.2.1⟩).mpr ht)⟩,
    fun h => ⟨h.1,h.2.1,fun ht => h.2.2 ((hn y ⟨h.1,h.2.1⟩).mp ht)⟩⟩

private theorem measure_partition {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (i : Ω → ℕ) (hi : Measurable i) (A : ℕ → Set Ω) (hA : ∀ k, MeasurableSet (A k)) :
    μ {w | w ∈ A (i w)} = ∑' k, μ {w | i w = k ∧ w ∈ A k} := by
  have he : {w | w ∈ A (i w)} = ⋃ k, {w | i w = k ∧ w ∈ A k} := by
    ext w
    simp
  rw [he,measure_iUnion]
  · intro k j hkj
    exact Set.disjoint_left.mpr fun _ hk hj => hkj (hk.1.symm.trans hj.1)
  · exact fun k => (measurableSet_eq_fun hi measurable_const).inter (hA k)

private theorem rounded_query_event {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg)
    {U : Set (Space d)} (hU : MeasurableSet U) (c : Space d) (L : ℝ≥0) (n : ℕ)
    (A : Set (QueryOutcome d × Configuration d)) (hA : MeasurableSet A) :
    let O := protectedSearch U c L
    let i (q : Configuration d) := shell n ((queryRecord c L (O q)).radius : ℝ)
    let F (k : ℕ) := restrictConfiguration (U \ closedBall c (upperRadius n k))
    μ {w | (O (cfg w),F (i (cfg w)) (cfg w)) ∈ A} =
      (μ.prod μ) {p : Ω × Ω | (O (cfg p.1),F (i (cfg p.1)) (cfg p.2)) ∈ A} := by
  intro O i F
  let := hp.isProbabilityMeasure
  have mO : Measurable O := measurable_protectedSearch (U := fun _ => U) measurable_id (hU.preimage measurable_snd) measurable_const measurable_const
  have mi : Measurable i := Nat.measurable_ceil.comp (((measurable_queryRadius c L).comp mO).mul_const _)
  have mF (k) : Measurable (F k) := measurable_restrictConfiguration _ (hU.diff measurableSet_closedBall)
  apply (measure_partition μ (i ∘ cfg) (mi.comp hc)
    (fun k => {w | (O (cfg w),F k (cfg w)) ∈ A}) (fun k => hA.preimage ((mO.comp hc).prodMk ((mF k).comp hc)))).trans
  apply Eq.trans _ (measure_partition (μ.prod μ) (i ∘ cfg ∘ Prod.fst) ((mi.comp hc).comp measurable_fst)
    (fun k => {p : Ω × Ω | (O (cfg p.1),F k (cfg p.2)) ∈ A})
      (fun k => hA.preimage (((mO.comp hc).comp measurable_fst).prodMk (((mF k).comp hc).comp measurable_snd)))).symm
  apply tsum_congr
  intro k
  let b := upperRadius n k
  let I := restrictConfiguration (closedBall c b)
  have mI : Measurable I := measurable_restrictConfiguration _ measurableSet_closedBall
  have hag (q : Configuration d) : ∀ z ∈ U ∩ closedBall c b, z ∈ q.1 ↔ z ∈ (I q).1 :=
    fun z hz => ⟨fun h => ⟨h,hz.2⟩,fun h => h.1⟩
  have invariance (q : Configuration d) (v : Configuration d) :
      (i q = k ∧ (O q,v) ∈ A) ↔ (i (I q) = k ∧ (O (I q),v) ∈ A) := by
    constructor
    · rintro ⟨hk,h⟩
      have hb := radius_le_upper n ((queryRecord c L (O q)).radius : ℝ)
      change _ ≤ upperRadius n (i q) at hb
      rw [hk] at hb
      have he : O (I q) = O q := protectedSearch_local U c L q (I q) b hb (hag q)
      exact ⟨(congrArg (fun o => shell n ((queryRecord c L o).radius : ℝ)) he).trans hk,he ▸ h⟩
    · rintro ⟨hk,h⟩
      have hb := radius_le_upper n ((queryRecord c L (O (I q))).radius : ℝ)
      change _ ≤ upperRadius n (i (I q)) at hb
      rw [hk] at hb
      have he : O q = O (I q) := protectedSearch_local U c L (I q) q b hb (fun z hz => (hag q z hz).symm)
      exact ⟨(congrArg (fun o => shell n ((queryRecord c L o).radius : ℝ)) he).trans hk,he ▸ h⟩
  let T := {p : Configuration d × Configuration d | i p.1 = k ∧ (O p.1,p.2) ∈ A}
  have hT : MeasurableSet T := (measurableSet_eq_fun (mi.comp measurable_fst) measurable_const).inter
    (hA.preimage ((mO.comp measurable_fst).prodMk measurable_snd))
  have hlaw : μ.map (fun w => (I (cfg w),F k (cfg w))) =
      (μ.prod μ).map (fun p : Ω × Ω => (I (cfg p.1),F k (cfg p.2))) :=
    ((hp.restricted_configurations_independent measurableSet_closedBall (hU.diff measurableSet_closedBall)
      (Set.disjoint_left.mpr fun _ hx hy => hy.2 hx)).map_prod_eq_prod_map_map
      (mI.comp hc).aemeasurable ((mF k).comp hc).aemeasurable).trans
      (Measure.map_prod_map μ μ (mI.comp hc) ((mF k).comp hc))
  have hval := congrArg (fun m : Measure (Configuration d × Configuration d) => m T) hlaw
  have ml : Measurable (fun w => (I (cfg w),F k (cfg w))) := (mI.comp hc).prodMk ((mF k).comp hc)
  have mr : Measurable (fun p : Ω × Ω => (I (cfg p.1),F k (cfg p.2))) :=
    ((mI.comp hc).comp measurable_fst).prodMk (((mF k).comp hc).comp measurable_snd)
  rw [Measure.map_apply ml hT,Measure.map_apply mr hT] at hval
  exact (measure_congr (Eventually.of_forall fun w => propext (invariance (cfg w) _))).trans
    (hval.trans (measure_congr (Eventually.of_forall fun p => propext (invariance (cfg p.1) _).symm)))

/-- Joint law of a stopped observation and the whole unseen configuration.
Conditionally on the outcome, the remaining points are a fresh Poisson
configuration restricted to the part of U outside its tested closed ball. -/
theorem protectedSearch_exterior_joint_law.{u} {d : ℕ} {Ω : Type u} [MeasurableSpace Ω]
    {μ : Measure Ω} {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg)
    {U : Set (Space d)} (hU : MeasurableSet U) (hb : Bornology.IsBounded U) (c : Space d) (L : ℝ≥0) :
    let O := protectedSearch U c L
    μ.map (fun w => (O (cfg w),queryExterior U c L (O (cfg w)) (cfg w))) =
      (μ.prod μ).map (fun p : Ω × Ω => (O (cfg p.1),queryExterior U c L (O (cfg p.1)) (cfg p.2))) := by
  intro O
  let := hp.isProbabilityMeasure
  let r (o : QueryOutcome d) : ℝ := (queryRecord c L o).radius
  have mO : Measurable O := measurable_protectedSearch (U := fun _ => U) measurable_id (hU.preimage measurable_snd) measurable_const measurable_const
  have mr : Measurable r := measurable_queryRadius c L
  ext1 A hA
  have approx {Ξ : Type u} [MeasurableSpace Ξ] (P : Measure Ξ) [IsFiniteMeasure P]
      (f g : Ξ → Configuration d) (mf : Measurable f) (mg : Measurable g) :
      Tendsto (fun n => P {w | (O (f w),restrictConfiguration
        (U \ closedBall c (upperRadius n (shell n (r (O (f w)))))) (g w)) ∈ A}) atTop
        (𝓝 ((P.map (fun w => (O (f w),queryExterior U c L (O (f w)) (g w)))) A)) := by
    have m := mr.comp (mO.comp mf)
    have mp : Measurable (fun w => (O (f w),queryExterior U c L (O (f w)) (g w))) :=
      (mO.comp mf).prodMk (measurable_exterior_at hU c m mg)
    rw [Measure.map_apply mp hA]
    refine tendsto_measure_of_eventually_membership (fun n => ?_) (hA.preimage mp) (fun w => ?_)
    · have ms : Measurable (fun w => upperRadius n (shell n (r (O (f w))))) :=
        ((measurable_of_countable (fun k : ℕ => (k:ℝ))).comp
          (Nat.measurable_ceil.comp (m.mul_const _))).div_const _
      exact hA.preimage ((mO.comp mf).prodMk (measurable_exterior_at hU c ms mg))
    · filter_upwards [eventually_exterior U hb c (g w) (r (O (f w))) (queryRecord c L (O (f w))).radius.2] with n hn
      change (_,_) ∈ A ↔ (_,_) ∈ A
      rw [hn]
      rfl
  exact tendsto_nhds_unique (approx μ cfg cfg hc hc)
    ((approx (μ.prod μ) (cfg ∘ Prod.fst) (cfg ∘ Prod.snd) (hc.comp measurable_fst) (hc.comp measurable_snd)).congr
      (fun n => (rounded_query_event hp hc hU c L n A hA).symm))

end Capacity.Paper62
