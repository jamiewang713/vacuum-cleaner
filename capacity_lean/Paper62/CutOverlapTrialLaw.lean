import Paper62.CutOverlapGeometry

/-! Conditional one-unit overlap on events of the observed ordinary
walk prefix. This permits testing a first-crossing event at each index. -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal Classical Topology

namespace Capacity.Paper62
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d}

theorem cut_overlap_trial_on_past (hp : UnitPoissonCountLaw μ cfg) (hd : 0 < d)
    (x : Space d) (a m : ℕ) {A : Set (Path d)} (mA : MeasurableSet A) (p : ℝ≥0∞)
    (trial : ∀ v ∈ A, (μ.map (fun ω => greedyPrefix (v a) m (restrictConfiguration
      (openSearchHistory v a)ᶜ (cfg ω)))) {w | 1 ≤ volume.real (openSearchHistory v a ∩ openSearchHistory w m)} ≤ p) :
    let law := poissonGreedyLaw μ cfg x
    law {v | freezePath a v ∈ A ∧ 1 ≤ cutOverlap v a (a+m)} ≤ p*(law.map (freezePath a)) A := by
  intro law
  let B : Set (Path d × Path d) := {s | s.1 ∈ A ∧ 1 ≤ volume.real (openSearchHistory s.1 a ∩ openSearchHistory s.2 m)}
  have mB : MeasurableSet B := (mA.preimage measurable_fst).inter (measurableSet_le measurable_const (measurable_pair_overlap a m))
  have mSet : MeasurableSet {v : Path d | freezePath a v ∈ A ∧ 1 ≤ cutOverlap v a (a+m)} :=
    (mA.preimage (measurable_freezePath a)).inter (measurableSet_le measurable_const (measurable_cutOverlap a (a+m)))
  change (μ.map (fun ω => greedyPath (cfg ω).1 x)) _ ≤ _
  rw [Measure.map_apply_of_aemeasurable (hp.greedyPath_aemeasurable x) mSet]
  have frozen (v : Path d) (n : ℕ) : openSearchHistory (freezePath n v) n = openSearchHistory v n :=
    openSearchHistory_congr fun i hi => by simp [freezePath,min_eq_left hi]
  have eq : (fun ω => greedyPath (cfg ω).1 x) ⁻¹' {v | freezePath a v ∈ A ∧ 1 ≤ cutOverlap v a (a+m)} =
      {ω | (greedyPrefix x a (cfg ω), fun i => greedyPath (cfg ω).1 x (a+min i m)) ∈ B} := by
    ext ω
    let v := greedyPath (cfg ω).1 x
    change (_ ∧ 1 ≤ cutOverlap v a (a+m)) ↔
      (freezePath a v ∈ A ∧ 1 ≤ volume.real (openSearchHistory (freezePath a v) a ∩
        openSearchHistory (freezePath m (fun i => v (a+i))) m))
    simp only [frozen,cutOverlap,Nat.add_sub_cancel_left]
    rfl
  rw [eq,deterministic_cut_likelihood hp hd x a m mB,← lintegral_indicator_const mA]
  apply lintegral_mono
  intro v
  change (∫⁻ w in (fun u => (v,u)) ⁻¹' B, cutLikelihood (openSearchHistory v a) m w
    ∂(poissonGreedyLaw μ cfg (v a)).map (freezePath m)) ≤ A.indicator (fun _ => p) v
  let F := openSearchHistory v a
  have mF : MeasurableSet F := (measurableSet_openSearchHistory a).preimage (measurable_const.prodMk measurable_id)
  by_cases hv : v ∈ A
  · rw [indicator_of_mem hv]
    let P : Set (Path d) := {w | 1 ≤ volume.real (F ∩ openSearchHistory w m)}
    have mP : MeasurableSet P := measurableSet_le measurable_const (measurable_overlapVolume mF m)
    rw [show (fun w => (v,w)) ⁻¹' B = P by ext w; exact and_iff_right hv]
    rw [← exterior_prefix_likelihood hp hd (v a) m (⟨F,mF,openSearchHistory_bounded v a⟩ : PoissonWindow d) mP]
    have hm : NullMeasurable (fun ω => greedyPrefix (v a) m (restrictConfiguration Fᶜ (cfg ω))) μ :=
      (measurable_greedyPrefix _ _).comp ((measurable_restrictConfiguration _ mF.compl).comp hp.configuration_measurable_completion)
    exact (Measure.map_apply_of_aemeasurable hm.aemeasurable mP).symm.le.trans (trial v hv)
  · have hem : (fun w => (v,w)) ⁻¹' B = ∅ := by ext w; simp [B,hv]
    simp only [hem,Measure.restrict_empty,lintegral_zero_measure,zero_le]

/-- The actual conditional trial estimate at every sparse prefix event,
with the geometric prefactor absorbed in an absolute exponential rate. -/
theorem sparse_overlap_on_past.{u} :
    ∃ c h₀ : ℝ, 0 < c ∧ 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α : ℝ, 0 < α → 20*α < h₁ → ∀ᶠ d : ℕ in atTop,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → ∀ (x : Space d) (a m : ℕ), m ≤ baseHorizon α d →
      ∀ {A : Set (Path d)}, MeasurableSet A →
      (∀ v ∈ A, sparsePositions (unitVolumeRadius d) (Real.exp (h₁*d)) v a ∧
        (∀ i < a, dist (v i) (v (i+1)) ≤ 1.05*unitVolumeRadius d) ∧ v a ∉ openSearchHistory v a) →
      let law := poissonGreedyLaw μ cfg x
      law {v | freezePath a v ∈ A ∧ 1 ≤ cutOverlap v a (a+m)} ≤
        ENNReal.ofReal (Real.exp (-c*d))*(law.map (freezePath a)) A := by
  obtain ⟨c,h₀,hc,hh,trial⟩ := sparse_history_trial_through_base.{u}
  refine ⟨c/2,h₀,by positivity,hh,?_⟩
  intro h₁ hp₁ hh₁ α hα ha
  obtain ⟨D,hD⟩ := exists_nat_ge (2/c)
  filter_upwards [trial h₁ hp₁ hh₁ α hα ha, eventually_ge_atTop D, eventually_ge_atTop 1] with d htrial hdD hd
  intro Ω _ μ cfg hp x a m hm A mA good
  apply cut_overlap_trial_on_past hp hd x a m mA
  intro v hv
  obtain ⟨hs,hj,hx⟩ := good v hv
  have h := (htrial hp v le_rfl hs hj (v a) hx m hm).2
  let z := (μ.map (fun ω => greedyPrefix (v a) m (restrictConfiguration (openSearchHistory v a)ᶜ (cfg ω))))
    {w | 1 ≤ volume.real (openSearchHistory v a ∩ openSearchHistory w m)}
  change (1-ENNReal.ofReal (Real.exp (-1)))*z ≤ _ at h
  have hhalf : 1/2 ≤ 1-Real.exp (-1) := by
    rw [Real.exp_neg]
    have := Real.add_one_le_exp 1
    have := inv_anti₀ (by norm_num : (0:ℝ)<2) (show 2 ≤ Real.exp 1 by linarith)
    linarith
  have hcost : (1:ℝ≥0∞) ≤ ENNReal.ofReal 2*(1-ENNReal.ofReal (Real.exp (-1))) := by
    rw [← ENNReal.ofReal_one,← ENNReal.ofReal_sub 1 (Real.exp_pos _).le,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hcd := (div_le_iff₀ hc).mp (hD.trans (Nat.cast_le.mpr hdD))
  have he : 2 ≤ Real.exp (c*d/2) := by linarith [Real.add_one_le_exp (c*d/2)]
  calc
    z ≤ (ENNReal.ofReal 2*(1-ENNReal.ofReal (Real.exp (-1))))*z := by simpa only [one_mul] using mul_le_mul_left hcost z
    _ ≤ ENNReal.ofReal 2*ENNReal.ofReal (Real.exp (-c*d)) := by rw [mul_assoc]; exact mul_le_mul_right h _
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ Real.exp (c*d/2)*Real.exp (-c*d) := mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Capacity.Paper62
