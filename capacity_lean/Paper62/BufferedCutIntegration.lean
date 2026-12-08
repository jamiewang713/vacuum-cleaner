import Paper62.BufferedCutProbability

/-! Integration of the deterministic-cut inequalities over the source in Proposition 6.1. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal Classical
namespace Capacity.Paper62

private theorem integrated_cell_tip {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg) (E : Set (Space d)) (t : ℕ)
    {C : Set (Space d)} (mc : MeasurableSet C) :
    (∫⁻ z in E, poissonGreedyLaw μ cfg z {y | y t ∈ C}) ≤ volume C := by
  let f := C.indicator (fun _ => (1:ℝ≥0∞))
  have tip := integrated_tip_le hp E t (measurable_const.indicator mc : Measurable f)
  have each (z : Space d) : (∫⁻ v, f (v t) ∂poissonGreedyLaw μ cfg z) =
      poissonGreedyLaw μ cfg z {y | y t ∈ C} := by
    change (∫⁻ v, ((fun y : Path d => y t) ⁻¹' C).indicator (fun _ => (1:ℝ≥0∞)) v ∂_) = _
    rw [lintegral_indicator_const (mc.preimage (measurable_pi_apply t)),one_mul]; rfl
  simpa only [each,f,lintegral_indicator_const mc,one_mul] using tip

theorem buffered_cut_integration {d : ℕ} {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg) {E : Set (Space d)} (mE : MeasurableSet E)
    (D U A : Set (Space d)) (x : Space d) (r : ℝ) (m H : ℕ)
    (T : Finset ℕ) (Y : Finset ι) (cell : ι → Set (Space d)) (mc : ∀ y ∈ Y, MeasurableSet (cell y))
    (anchor : ι → GridIndex d)
    (eligible : ∀ y ∈ Y, anchor y ∈ capacityGrid x r ∧ capacityGridPoint (anchor y) ∈ cthickening 1 A)
    (v : ℝ≥0∞) (grouped : ∀ k ∈ capacityGrid x r, (∑ y ∈ Y with anchor y=k, volume (cell y)) ≤ v)
    (G : ℕ → ι → Set (Path d)) (meas : ∀ t ∈ T, ∀ y ∈ Y, MeasurableSet (G t y))
    {p δ : ℝ≥0∞} (pf : p ≠ ∞)
    (pointwise : ∀ z ∈ E, ∀ t ∈ T, ∀ y ∈ Y, p*poissonGreedyLaw μ cfg z (G t y) ≤
      poissonGreedyLaw μ cfg z {w | w t ∈ cell y}*
        bufferedEscapeProbability μ cfg D U (ball x (3*r)) A m H (capacityGridPoint (anchor y))+δ) :
    p*(∫⁻ z in E, ∑ t ∈ T, ∑ y ∈ Y, poissonGreedyLaw μ cfg z (G t y)) ≤
      T.card*v*bufferedEscapeCapacity μ cfg D U x r A m H+
        T.card*Y.card*δ*volume E := by
  classical
  let q (k : GridIndex d) := bufferedEscapeProbability μ cfg D U (ball x (3*r)) A m H (capacityGridPoint k)
  let weight (k : GridIndex d) := if capacityGridPoint k ∈ cthickening 1 A then q k else 0
  have sum : (∑ y ∈ Y, volume (cell y)*q (anchor y)) ≤ v*bufferedEscapeCapacity μ cfg D U x r A m H := by
    calc
      _ = ∑ k ∈ capacityGrid x r, ∑ y ∈ Y with anchor y=k, volume (cell y)*q (anchor y) :=
        (Finset.sum_fiberwise_of_maps_to (fun y hy => (eligible y hy).1) _).symm
      _ ≤ ∑ k ∈ capacityGrid x r, v*weight k := by
        apply Finset.sum_le_sum; intro k hk
        calc
          _ = ∑ y ∈ Y with anchor y=k, volume (cell y)*weight k := by
            apply Finset.sum_congr rfl; intro y hy
            obtain ⟨hy,eq⟩ := Finset.mem_filter.mp hy
            have active := (eligible y hy).2
            rw [eq] at active ⊢
            simp only [weight,if_pos active]
          _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_left (grouped k hk) _
      _ = _ := (Finset.mul_sum ..).symm
  have each (t : ℕ) (ht : t ∈ T) (y : ι) (hy : y ∈ Y) :
      p*(∫⁻ z in E, poissonGreedyLaw μ cfg z (G t y)) ≤ volume (cell y)*q (anchor y)+δ*volume E := by
    rw [← lintegral_const_mul' _ _ pf]
    apply (setLIntegral_mono' mE fun z hz => pointwise z hz t ht y hy).trans
    have tip := integrated_cell_tip hp E t (mc y hy)
    have tipMeas : Measurable (fun z => poissonGreedyLaw μ cfg z {w | w t ∈ cell y}) :=
      measurable_fresh_event hp ((mc y hy).preimage (measurable_pi_apply t))
    rw [lintegral_add_right _ measurable_const,lintegral_mul_const'' _ tipMeas.aemeasurable,
      lintegral_const,Measure.restrict_apply_univ]
    exact add_le_add (mul_le_mul_left tip _) le_rfl
  have inner t (ht : t ∈ T) := Finset.sum_le_sum (s:=Y) fun y hy => each t ht y hy
  have total := Finset.sum_le_sum (s:=T) fun t ht => inner t ht
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at total
  have decomp : (∫⁻ z in E, ∑ t ∈ T, ∑ y ∈ Y, poissonGreedyLaw μ cfg z (G t y)) =
      ∑ t ∈ T, ∑ y ∈ Y, ∫⁻ z in E, poissonGreedyLaw μ cfg z (G t y) := by
    rw [lintegral_finsetSum T (fun t ht => Finset.measurable_fun_sum Y fun y hy => measurable_fresh_event hp (meas t ht y hy))]
    exact Finset.sum_congr rfl fun t ht => lintegral_finsetSum Y fun y hy => measurable_fresh_event hp (meas t ht y hy)
  rw [decomp]
  apply total.trans
  calc
    _ ≤ T.card*(v*bufferedEscapeCapacity μ cfg D U x r A m H)+δ*(Y.card*(T.card*volume E)) := add_le_add (mul_le_mul_right sum _) le_rfl
    _ = _ := by ring

end Capacity.Paper62
