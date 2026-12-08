import Paper62.CutOverlapGeometry

/-! Observable sparse prefixes for the overlap trials, and the single
exceptional event controlling every prefix and deterministic cut. -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal Classical Topology

namespace Capacity.Paper62
variable {d : ℕ}

def overlapRegular (H : ℝ) (n : ℕ) : Set (Path d) := {v |
  sparsePositions (unitVolumeRadius d) H v n ∧
  (∀ i < n, dist (v i) (v (i+1)) ≤ 1.05*unitVolumeRadius d) ∧
  (∀ i ≤ n, v i ∉ openSearchHistory v i) ∧
  ∀ i < n, ∀ t ≤ i, cutOverlap v t (i+1) ≤ cutOverlap v t i + 1}

theorem measurableSet_overlapRegular (H : ℝ) (n : ℕ) : MeasurableSet (overlapRegular (d := d) H n) := by
  unfold overlapRegular
  simp only [Set.ofPred_and,Set.ofPred_forall]
  apply (isClosed_sparsePositions _ _ n).measurableSet.inter
  apply MeasurableSet.inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_le ((measurable_pi_apply i).dist (measurable_pi_apply (i+1))) measurable_const)
  apply MeasurableSet.inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    ((measurableSet_openSearchHistory i).preimage (measurable_id.prodMk (measurable_pi_apply i))).compl)
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun t =>
    MeasurableSet.iInter fun _ => measurableSet_le (measurable_cutOverlap t (i+1)) ((measurable_cutOverlap t i).add_const 1)

theorem overlapRegular_antitone (H : ℝ) : Antitone (overlapRegular (d := d) H) := by
  intro i j hij v hv
  exact ⟨sparsePositions_mono hv.1 hij,fun a ha => hv.2.1 a (ha.trans_le hij),
    fun a ha => hv.2.2.1 a (ha.trans hij),fun a ha => hv.2.2.2 a (ha.trans_le hij)⟩

theorem overlapRegular_of_prefix {H : ℝ} {a : ℕ} {v w : Path d} (eq : ∀ i ≤ a, v i = w i)
    (h : w ∈ overlapRegular H a) : v ∈ overlapRegular H a := by
  refine ⟨sparsePositions_of_prefix eq h.1,?_,?_,?_⟩
  · intro i hi
    rw [eq i hi.le,eq (i+1) hi]
    exact h.2.1 i hi
  · intro i hi
    rw [eq i hi,openSearchHistory_congr (fun j hj => eq j (hj.trans hi))]
    exact h.2.2.1 i hi
  · intro i hi t ht
    rw [cutOverlap_prefix_congr (n := i+1) (fun j hj => eq j (hj.trans hi)),
      cutOverlap_prefix_congr (n := i) (fun j hj => eq j (hj.trans hi.le))]
    exact h.2.2.2 i hi t ht

private theorem sparse_translate (x : Space d) {v : Path d} {a H : ℝ} {n : ℕ}
    (hs : sparsePositions a H v n) : sparsePositions a H (fun i => x+v i) n := by
  intro y r hr
  have he i : dist (x+v i) y = dist (v i) (y-x) := by
    rw [dist_eq_norm,dist_eq_norm]
    congr 1
    abel
  simpa only [he] using hs (y-x) r hr

theorem overlap_regular_through_base.{u} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α : ℝ, 0 < α → 20*α < h₁ → ∀ᶠ d : ℕ in atTop,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → ∀ (x : Space d),
      let N := baseHorizon α d
      poissonGreedyLaw μ cfg x (overlapRegular (Real.exp (h₁*d)) N)ᶜ ≤
        ENNReal.ofReal (Real.exp (-(Real.log (4*N))^8)) := by
  obtain ⟨hs,hps,base⟩ := ordinary_sparse_jumps_through_base.{u}
  obtain ⟨hj,hpj,jump⟩ := sparse_query_overlap_lt_one
  refine ⟨min hs hj,lt_min hps hpj,?_⟩
  intro h₁ hp₁ hh α hα ha
  filter_upwards [base h₁ hp₁ (hh.trans (min_le_left ..)) α hα ha,jump,eventually_ge_atTop 1] with d hbase hjump hd
  intro Ω _ μ cfg hp x N
  let H := Real.exp (h₁*d)
  let a := unitVolumeRadius d
  let B := {v : Path d | ¬ sparsePositions a H v N ∨ ∃ i < N, 1.05*a < dist (v i) (v (i+1))}
  have mB : MeasurableSet B := by
    apply (isClosed_sparsePositions _ _ _).measurableSet.compl.union
    change MeasurableSet {v : Path d | ∃ i < N, 1.05*a < dist (v i) (v (i+1))}
    simp only [Set.ofPred_exists,Set.ofPred_and]
    exact MeasurableSet.iUnion fun i => (by simp : MeasurableSet {v : Path d | i < N}).inter
      (measurableSet_lt measurable_const ((measurable_pi_apply i).dist (measurable_pi_apply (i+1))))
  have htrans : poissonGreedyLaw μ cfg x B ≤ poissonGreedyLaw μ cfg 0 B := by
    have shift : Measurable (fun (v : Path d) (n : ℕ) => x+v n) :=
      measurable_pi_lambda _ fun i => measurable_const.add (measurable_pi_apply i)
    rw [congrFun hp.poissonGreedyLaw_eq_translatedFreshLaw x,translatedFreshLaw,Measure.map_apply shift mB]
    apply measure_mono
    intro v hv
    rcases hv with h|⟨i,hi,h⟩
    · exact Or.inl fun hs => h (sparse_translate x hs)
    · exact Or.inr ⟨i,hi,by simpa only [dist_add_left] using h⟩
  apply le_trans ?_ (htrans.trans (hbase hp))
  rw [poissonGreedyLaw,Measure.map_apply_of_aemeasurable (hp.greedyPath_aemeasurable x)
    (measurableSet_overlapRegular _ _).compl,Measure.map_apply_of_aemeasurable (hp.greedyPath_aemeasurable x) mB]
  apply measure_mono_ae
  filter_upwards [hp.ae_infinite hd] with ω hi
  intro h
  by_contra hbad
  let v := greedyPath (cfg ω).1 x
  have hs : sparsePositions a H v N := of_not_not ((not_or.mp hbad).1)
  have hc (i) (hi : i < N) : dist (v i) (v (i+1)) ≤ 1.05*a :=
    le_of_not_gt fun hj => (not_or.mp hbad).2 ⟨i,hi,hj⟩
  apply h
  refine ⟨hs,hc,fun i _ => greedy_tip_outside_openHistory (cfg ω).2 hi x i,?_⟩
  intro i hin t ht
  have ho := hjump h₁ (hh.trans (min_le_right ..)) (cfg ω).2 hi x ht hin hs hc
  exact (cutOverlap_step_le v ht).trans (add_le_add le_rfl ho.le)

end Capacity.Paper62
