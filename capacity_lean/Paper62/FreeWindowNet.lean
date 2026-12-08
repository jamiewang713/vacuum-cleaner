import Paper62.FreeWindowTransfer
import Paper62.FreeVolumeTail
import Paper62.SpatialPacking

/-! Simultaneous full-space windows from a deterministic cover and the earlier protected estimate. -/
noncomputable section
open MeasureTheory Set Metric
open scoped Classical ENNReal
namespace Capacity.Paper62

/-- The gamma exception is paid once. Each deterministic core contributes one protected
failure probability, including all window starts and all short-radius tests. -/
theorem free_windows_net_bound {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg)
    (hd : 25 ≤ d) (start : Space d) {N n L : ℕ} {b s₀ δ : ℝ} (hb : 1 ≤ b) (hlen : n+L ≤ N)
    (budget : N ≤ ⌈b^2*(Real.log b)^3⌉₊) (growth : (N:ℝ)*2^d*(2*N+1)+N ≤ b^6)
    (p : ℝ≥0∞) (h₂ : ∀ (o : Space d) (π : ProtectedPolicy d (ball o (4*b)) (Configuration d))
      (ν : Measure (Configuration d)) [IsProbabilityMeasure ν],
      (ν.prod μ) {z | π.queryTrace z.1 (cfg z.2) ∈ failedCoreWindow o b s₀ δ L} ≤ p) :
    let R := (n:ℝ)*(unitVolumeRadius d*(2*(N:ℝ))^((d:ℝ)⁻¹))
    μ {z | ∃ u ≤ n, ¬ freeRelaxationWindow (greedyPath (cfg z).1 start) b s₀ δ u L} ≤
      ENNReal.ofReal (Real.exp (-((1-Real.log 2)*N))) + ENNReal.ofReal ((1+2*R/b)^d) * p := by
  intro R
  have dp : 0 < d := by omega
  have Rpos : 0 ≤ R := mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (unitVolumeRadius_pos d).le (Real.rpow_nonneg (by positivity) _))
  obtain ⟨G,_,cover,card⟩ := closed_ball_packing_cover dp start Rpos (lt_of_lt_of_le zero_lt_one hb)
  let bad (o : Space d) := {W : Path d | (fun i => (freeQuery W i).project (ball o (4*b))) ∈ failedCoreWindow o b s₀ δ L}
  let W (z : Ω) := greedyPath (cfg z).1 start
  have mb o : MeasurableSet (bad o) := (measurableSet_failedCoreWindow o b s₀ δ L).preimage
    (measurable_projected_trace _ measurableSet_ball)
  have core o : μ (W ⁻¹' bad o) ≤ p := by
    rw [← Measure.map_apply (measurable_greedyPath hc (measurable_const (a:=start))) (mb o)]
    exact free_core_of_h2 hp hc dp o start b s₀ δ L p (h₂ o)
  let exceptional := {z | 2*(N:ℝ) < freshVolumeSum (cfg z).1 start N}
  have sub : {z | ∃ u ≤ n, ¬ freeRelaxationWindow (W z) b s₀ δ u L} ⊆
      exceptional ∪ ⋃ o ∈ G, W ⁻¹' bad o := by
    rintro z ⟨u,hu,fail⟩
    by_cases he : z ∈ exceptional
    · exact Or.inl he
    have vol : freshVolumeSum (cfg z).1 start N ≤ 2*N := le_of_not_gt he
    have dist := displacement_le_freshVolumeSum dp (cfg z).1 start (show u ≤ N by omega)
    have fv : 0 ≤ freshVolumeSum (cfg z).1 start N := by rw [freshVolumeSum_eq dp]; exact measureReal_nonneg
    have loc : W z u ∈ closedBall start R := by
      rw [mem_closedBall,dist_comm]
      exact dist.trans (mul_le_mul (Nat.cast_le.mpr hu)
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow fv vol (by positivity)) (unitVolumeRadius_pos d).le)
        (mul_nonneg (unitVolumeRadius_pos d).le (Real.rpow_nonneg fv _)) (Nat.cast_nonneg _))
    obtain ⟨o,ho,inside⟩ := mem_iUnion₂.mp (cover loc)
    refine Or.inr (mem_iUnion₂.mpr ⟨o,ho,u,inside,?_,fun good => fail (free_window_of_projected start o hd hb (by omega) vol growth good)⟩)
    intro k hk
    exact lt_of_le_of_lt ((Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range k))
      (lt_of_lt_of_le (show k < N by omega) budget)
  apply (measure_mono sub).trans ((measure_union_le ..).trans (add_le_add (free_volume_tail hp hc dp start N) ?_))
  apply (measure_biUnion_finset_le ..).trans
  calc
    _ ≤ ∑ _o ∈ G, p := Finset.sum_le_sum fun o _ => core o
    _ = (G.card:ℝ≥0∞)*p := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_left (by simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal card) _

end Capacity.Paper62
