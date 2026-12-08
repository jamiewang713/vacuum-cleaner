import Capacity.DemonConditionalJump

/-! Search-radius bounds at observed and selected times. These are valid at
all finite horizons and pay the actual unswept volume, with no finite iid
comparison error. Exterior teleportation distances are not bounded. -/

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped Classical ENNReal

namespace Capacity

theorem UnitPoissonCountLaw.demon_search_tail_past_le
    {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (ν : Measure E) [IsProbabilityMeasure ν]
    {D : Set (Space d)} (π : Demon.Policy d D E) (hD : MeasurableSet D)
    (start : Space d) (n : ℕ) (ρ a : ℝ)
    {B : Set (E × Ω)} (hB : MeasurableSet[Demon.processInformation config π start n] B)
    (hvolume : ∀ p ∈ B, a ≤ Demon.freshSearchVolume π n ρ (Demon.observation config π start n p)) :
    (ν.prod μ) (B ∩ {p | ρ ≤ Demon.searchRadius config π start n p}) ≤
      (ν.prod μ) B * ENNReal.ofReal (Real.exp (-a)) := by
  obtain ⟨P, hP, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB
  have ho := Demon.measurable_observation hc π hD start n
  change (ν.prod μ) {p | Demon.observation config π start n p ∈ P ∧
    ρ ≤ Demon.searchRadius config π start n p} ≤ _
  rw [hProcess.demon_conditional_search_tail hc hd ν π hD start n ρ hP]
  calc
    _ ≤ ∫⁻ p, P.indicator (fun _ => ENNReal.ofReal (Real.exp (-a)))
        (Demon.observation config π start n p) ∂ν.prod μ := by
      apply lintegral_mono
      intro p
      dsimp only
      by_cases hp : Demon.observation config π start n p ∈ P
      · simp only [indicator_of_mem hp]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg (hvolume p hp)))
      · simp only [indicator_of_notMem hp, le_refl]
    _ = _ := by rw [lintegral_indicator_const_comp ho hP, mul_comm]

theorem UnitPoissonCountLaw.demon_selected_search_tail_le
    {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (ν : Measure E) [IsProbabilityMeasure ν]
    {D : Set (Space d)} (π : Demon.Policy d D E) (hD : MeasurableSet D)
    (start : Space d) (τ : E × Ω → ℕ∞) (ρ a : ℝ) (B : Set (E × Ω))
    (hB : ∀ n : ℕ, MeasurableSet[Demon.processInformation config π start n]
      (B ∩ {p | τ p = (n : ℕ∞)}))
    (hvolume : ∀ (n : ℕ) (p : E × Ω), p ∈ B → τ p = (n : ℕ∞) →
      a ≤ Demon.freshSearchVolume π n ρ (Demon.observation config π start n p)) :
    (ν.prod μ) {p | p ∈ B ∧ ∃ n : ℕ, τ p = (n : ℕ∞) ∧
      ρ ≤ Demon.searchRadius config π start n p} ≤
      (ν.prod μ) (B ∩ {p | ∃ n : ℕ, τ p = (n : ℕ∞)}) * ENNReal.ofReal (Real.exp (-a)) := by
  let Q := fun n : ℕ => B ∩ {p | τ p = (n : ℕ∞)}
  let A := fun n : ℕ => Q n ∩ {p | ρ ≤ Demon.searchRadius config π start n p}
  have hQ (n : ℕ) : MeasurableSet (Q n) :=
    (Demon.measurable_observation hc π hD start n).comap_le _ (hB n)
  have hdj : Pairwise (fun n m : ℕ => Disjoint (Q n) (Q m)) := by
    intro n m hnm
    apply Set.disjoint_left.mpr
    intro p hn hm
    apply hnm
    exact_mod_cast hn.2.symm.trans hm.2
  have hl : {p | p ∈ B ∧ ∃ n : ℕ, τ p = (n : ℕ∞) ∧
      ρ ≤ Demon.searchRadius config π start n p} = ⋃ n, A n := by
    ext p
    simp only [A, Q, mem_iUnion, mem_ofPred_eq, mem_inter_iff]
    tauto
  have hr : B ∩ {p | ∃ n : ℕ, τ p = (n : ℕ∞)} = ⋃ n, Q n := by
    ext p
    simp only [Q, mem_iUnion, mem_ofPred_eq, mem_inter_iff]
    tauto
  rw [hl, hr, measure_iUnion hdj hQ]
  calc
    _ ≤ ∑' n, (ν.prod μ) (A n) := measure_iUnion_le _
    _ ≤ ∑' n, (ν.prod μ) (Q n) * ENNReal.ofReal (Real.exp (-a)) := by
      apply ENNReal.tsum_le_tsum
      intro n
      exact hProcess.demon_search_tail_past_le hc hd ν π hD start n ρ a (hB n)
        (fun p hp => hvolume n p hp.1 hp.2)
    _ = _ := ENNReal.tsum_mul_right

theorem UnitPoissonCountLaw.demon_fresh_volume_search_tail_le
    {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (ν : Measure E) [IsProbabilityMeasure ν]
    {D : Set (Space d)} (π : Demon.Policy d D E) (hD : MeasurableSet D)
    (start : Space d) (n : ℕ) (ρ a : ℝ) :
    (ν.prod μ) {p | a ≤ Demon.freshSearchVolume π n ρ (Demon.observation config π start n p) ∧
      ρ ≤ Demon.searchRadius config π start n p} ≤ ENNReal.ofReal (Real.exp (-a)) := by
  have : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  have hB : MeasurableSet[Demon.processInformation config π start n]
      {p | a ≤ Demon.freshSearchVolume π n ρ (Demon.observation config π start n p)} :=
    (measurableSet_le measurable_const (Demon.measurable_freshSearchVolume π hD n ρ)).preimage
      (Measurable.of_comap_le le_rfl)
  apply (hProcess.demon_search_tail_past_le hc hd ν π hD start n ρ a hB (fun _ hp => hp)).trans
  calc
    _ ≤ 1 * ENNReal.ofReal (Real.exp (-a)) := mul_le_mul' prob_le_one le_rfl
    _ = _ := one_mul _

/-- At any finite horizon, a long search requires either a shortage of fresh
volume at its center or one of N Poisson void events. -/
theorem UnitPoissonCountLaw.demon_search_window_tail_le
    {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (ν : Measure E) [IsProbabilityMeasure ν]
    {D : Set (Space d)} (π : Demon.Policy d D E) (hD : MeasurableSet D)
    (start : Space d) (b N : ℕ) (ρ a : ℝ) :
    (ν.prod μ) {p | ∃ i < N, ρ ≤ Demon.searchRadius config π start (b + i) p} ≤
      (ν.prod μ) {p | ∃ i < N,
        Demon.freshSearchVolume π (b + i) ρ (Demon.observation config π start (b + i) p) < a} +
      (N : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-a)) := by
  let A := {p : E × Ω | ∃ i < N,
    Demon.freshSearchVolume π (b + i) ρ (Demon.observation config π start (b + i) p) < a}
  let B := fun i : ℕ => {p : E × Ω |
    a ≤ Demon.freshSearchVolume π (b + i) ρ (Demon.observation config π start (b + i) p) ∧
      ρ ≤ Demon.searchRadius config π start (b + i) p}
  have hsub : {p | ∃ i < N, ρ ≤ Demon.searchRadius config π start (b + i) p} ⊆
      A ∪ ⋃ i ∈ Finset.range N, B i := by
    rintro p ⟨i, hi, hlong⟩
    by_cases hv : a ≤ Demon.freshSearchVolume π (b + i) ρ (Demon.observation config π start (b + i) p)
    · exact Or.inr (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨Finset.mem_range.mpr hi, hv, hlong⟩⟩)
    · exact Or.inl ⟨i, hi, lt_of_not_ge hv⟩
  have hsum : (ν.prod μ) (⋃ i ∈ Finset.range N, B i) ≤
      (N : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-a)) := by
    calc
      _ ≤ ∑ i ∈ Finset.range N, (ν.prod μ) (B i) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _i ∈ Finset.range N, ENNReal.ofReal (Real.exp (-a)) := by
        exact Finset.sum_le_sum (fun i _ =>
          hProcess.demon_fresh_volume_search_tail_le hc hd ν π hD start (b + i) ρ a)
      _ = _ := by simp [nsmul_eq_mul]
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl hsum))

end Capacity
