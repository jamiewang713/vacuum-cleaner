import Paper62.CutOverlapTrialLaw
import Paper62.OverlapRegularPrefix
import Paper62.OverlapCrossings

/-! Equation (4.1) of the manuscript, under the law of the ordinary
Poisson greedy walk from any deterministic starting point. -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal Classical Topology

namespace Capacity.Paper62
variable {d : ℕ}

private theorem crossing_prefix {H : ℝ} {v w : Path d} {t k a : ℕ} (eq : ∀ i ≤ a, v i = w i)
    (hw : w ∈ overlapCrossing (fun i u => cutOverlap u t i) (overlapRegular H) t k a) :
    v ∈ overlapCrossing (fun i u => cutOverlap u t i) (overlapRegular H) t k a := by
  refine ⟨hw.1,overlapRegular_of_prefix eq hw.2.1,?_,?_⟩
  · change 2*k ≤ cutOverlap v t a
    rw [cutOverlap_prefix_congr (t := t) eq]
    exact hw.2.2.1
  · intro j ht hj
    change cutOverlap v t j < 2*k
    rw [cutOverlap_prefix_congr (n := j) (fun i hi => eq i (hi.trans hj.le))]
    exact hw.2.2.2 j ht hj

private theorem regular_cut_overlap_tail (law : Measure (Path d)) [IsProbabilityMeasure law]
    (H : ℝ) (t S : ℕ) (ht : t ≤ S) (p : ℝ≥0∞)
    (trial : ∀ a ≤ S, ∀ {A : Set (Path d)}, MeasurableSet A → A ⊆ overlapRegular H a →
      law {v | freezePath a v ∈ A ∧ 1 ≤ cutOverlap v a S} ≤ p*(law.map (freezePath a)) A) (k : ℕ) :
    law {v | v ∈ overlapRegular H S ∧ 2*k ≤ cutOverlap v t S} ≤ p^k := by
  let V (i : ℕ) (v : Path d) := cutOverlap v t i
  apply overlap_crossing_tail law t S ht V (fun i => measurable_cutOverlap t i) (overlapRegular H)
    (measurableSet_overlapRegular H) (overlapRegular_antitone H) (fun v => cutOverlap_mono v t)
    (by intro v; simp [V,cutOverlap,openSearchHistory]) (fun i hi v hv => hv.2.2.2 i i.lt_succ_self t hi) p _ k
  intro j a hta has
  let A := overlapCrossing V (overlapRegular H) t j a
  have mA : MeasurableSet A := overlapCrossing_measurable (fun i => measurable_cutOverlap t i) (measurableSet_overlapRegular H) t j a
  have eq (v : Path d) (i : ℕ) (hi : i ≤ a) : freezePath a v i = v i := by simp [freezePath,min_eq_left hi]
  have inv : (freezePath a) ⁻¹' A = A := Set.ext fun v =>
    ⟨fun h => crossing_prefix (fun i hi => (eq v i hi).symm) h,fun h => crossing_prefix (eq v) h⟩
  have h := trial a has mA (fun _ hw => hw.2.1)
  rw [Measure.map_apply (measurable_freezePath _) mA,inv] at h
  apply (measure_mono ?_).trans h
  rintro v ⟨hv,high⟩
  refine ⟨crossing_prefix (eq v) hv,?_⟩
  change 1 ≤ cutOverlap v t S - cutOverlap v t a at high
  linarith [cutOverlap_split_le v hta has]

theorem base_overlap_bound_nat.{u} :
    ∃ c h₀ : ℝ, 0 < c ∧ 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α : ℝ, 0 < α → 20*α < h₁ → ∀ᶠ d : ℕ in atTop,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → ∀ (x : Space d) (T S k : ℕ), S ≤ baseHorizon α d →
      let N := baseHorizon α d
      poissonGreedyLaw μ cfg x {v | ∃ t ≤ T, 2*k < cutOverlap v t S} ≤
        ENNReal.ofReal (Real.exp (-(Real.log (4*N))^8) + (T+1)*Real.exp (-c*d*k)) := by
  obtain ⟨c,h₁₀,hc,hp₁,trial⟩ := sparse_overlap_on_past.{u}
  obtain ⟨h₂₀,hp₂,regular⟩ := overlap_regular_through_base.{u}
  refine ⟨c,min h₁₀ h₂₀,hc,lt_min hp₁ hp₂,?_⟩
  intro h₁ hp hh α hα ha
  filter_upwards [trial h₁ hp (hh.trans (min_le_left ..)) α hα ha,
    regular h₁ hp (hh.trans (min_le_right ..)) α hα ha] with d htrial hreg
  intro Ω _ μ cfg hμ x T S k hs N
  let H := Real.exp (h₁*d)
  let law := poissonGreedyLaw μ cfg x
  let := hμ.greedyLaw_isProbabilityMeasure x
  let p := ENNReal.ofReal (Real.exp (-c*d))
  let B (t : ℕ) := {v : Path d | v ∈ overlapRegular H S ∧ 2*k < cutOverlap v t S}
  have hB (t : ℕ) : law (B t) ≤ p^k := by
    by_cases ht : t ≤ S
    · apply (measure_mono (t := {v : Path d | v ∈ overlapRegular H S ∧ 2*k ≤ cutOverlap v t S})
        (fun v (hv : v ∈ B t) => ⟨hv.1,hv.2.le⟩)).trans
        (regular_cut_overlap_tail law H t S ht p ?_ k)
      intro a has A mA good
      have h := htrial hμ x a (S-a) (by omega) mA (fun v hv =>
        ⟨(good hv).1,(good hv).2.1,(good hv).2.2.1 a le_rfl⟩)
      simpa only [Nat.add_sub_of_le has] using h
    · have hem : B t = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro v ⟨_,h⟩
        simp only [cutOverlap,Nat.sub_eq_zero_of_le (by omega : S ≤ t),openSearchHistory,inter_empty,measureReal_empty] at h
        linarith [Nat.cast_nonneg (α := ℝ) k]
      rw [hem,measure_empty]; exact zero_le
  have sub : {v : Path d | ∃ t ≤ T, 2*k < cutOverlap v t S} ⊆
      (overlapRegular H N)ᶜ ∪ ⋃ t ∈ Finset.range (T+1), B t := by
    rintro v ⟨t,ht,h⟩
    by_cases g : v ∈ overlapRegular H N
    · exact Or.inr (mem_iUnion₂.mpr ⟨t,Finset.mem_range.mpr (by omega),overlapRegular_antitone H hs g,h⟩)
    · exact Or.inl g
  apply ((measure_mono sub).trans (measure_union_le _ _)).trans
  have hsum := (measure_biUnion_finset_le (μ := law) (Finset.range (T+1)) B).trans (Finset.sum_le_sum fun t _ => hB t)
  have mult : p^k = ENNReal.ofReal (Real.exp (-c*d*k)) := by
    rw [show -c*d*(k:ℝ) = k*(-c*d) by ring,Real.exp_nat_mul,ENNReal.ofReal_pow (Real.exp_pos _).le]
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mult] at hsum
  rw [ENNReal.ofReal_add (Real.exp_pos _).le (by positivity),ENNReal.ofReal_mul (by positivity : 0 ≤ (T:ℝ)+1)]
  exact add_le_add (hreg hμ x) (by simpa [law,ENNReal.ofReal_add (Nat.cast_nonneg (α := ℝ) T) (by norm_num : (0:ℝ) ≤ 1)] using hsum)

theorem base_overlap_bound.{u} :
    ∃ c h₀ : ℝ, 0 < c ∧ 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α : ℝ, 0 < α → 20*α < h₁ → ∀ᶠ d : ℕ in atTop,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → ∀ (x : Space d) (T S : ℕ), S ≤ baseHorizon α d → ∀ k : ℝ, 1 ≤ k →
      let N := baseHorizon α d
      poissonGreedyLaw μ cfg x {v | ∃ t ≤ T, 2*k < cutOverlap v t S} ≤
        ENNReal.ofReal (Real.exp (-(Real.log (4*N))^8) + (T+1)*Real.exp (-c*d*k)) := by
  obtain ⟨c,h₀,hc,hh,tail⟩ := base_overlap_bound_nat.{u}
  refine ⟨c/2,h₀,by positivity,hh,?_⟩
  intro h₁ hp h α hα ha
  filter_upwards [tail h₁ hp h α hα ha] with d hd
  intro Ω _ μ cfg hμ x T S hs k hk N
  have hfloor := Nat.floor_le (show 0 ≤ k by linarith)
  have half : k/2 ≤ (⌊k⌋₊:ℝ) := by
    have hOne : 1 ≤ ⌊k⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by simpa using hk)
    linarith [Nat.lt_floor_add_one k,(show (1:ℝ) ≤ ⌊k⌋₊ by exact_mod_cast hOne)]
  apply (le_trans (measure_mono ?_) (hd hμ x T S ⌊k⌋₊ hs)).trans
  · apply ENNReal.ofReal_le_ofReal
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left half (mul_nonneg hc.le (Nat.cast_nonneg (α := ℝ) d))]
  · rintro v ⟨t,ht,hv⟩
    exact ⟨t,ht,by linarith⟩

end Capacity.Paper62
