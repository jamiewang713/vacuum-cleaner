import Capacity.DemonBlockCoupling

/-! Corollary 3.7's multiblock reduction on the explicit shared-stream
coupling. Exact agreement on the first block provides the slack needed for
the inclusive K times error threshold. No geometric input is asserted. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal

namespace Capacity

theorem UnitPoissonCountLaw.demon_multiblock_uniform_error_le
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    {D : Set (Space d)} (hD : MeasurableSet D) (start : Space d)
    {cut : ℕ → ℕ} (hcut : Monotone cut) (hzero : cut 0 = 0)
    {K : ℕ} (hK : 1 ≤ K) {b : ℝ} (hb : 0 < b) (ε : ℝ≥0∞)
    (hbound : ∀ i < K, 1 ≤ cut i → Demon.cleanerPrefixCoupling μ config D start (cut i)
      (prefixDiscrepancy (cut i) (cut K) (fun _ => b)) ≤ ε) :
    Demon.cleanerBlockCoupling μ config D start cut
      {p | ∃ t ≤ cut K, (K : ℝ) * b ≤ dist (p.1 t) (blockJoin start cut p.2 K t)} ≤
        (K : ℝ≥0∞) * ε := by
  cases K with
  | zero => omega
  | succ K =>
      have h := hProcess.demon_cleanerBlockCoupling_error_le hc hd hD start hcut hzero (K + 1)
        (fun i => if i = 0 then 0 else b) (fun i _ => by split <;> positivity)
        (fun i => if i = 0 then 0 else ε) (by
          intro i hi
          by_cases hi0 : i = 0
          · subst i
            simp only [hzero]
            exact (hProcess.demon_cleanerPrefixCoupling_zero_error hc hd hD start (cut (K + 1)) le_rfl).le
          · simp only [if_neg hi0]
            by_cases hc0 : cut i = 0
            · rw [hc0, hProcess.demon_cleanerPrefixCoupling_zero_error hc hd hD start _ hb.le]
              exact zero_le
            · exact hbound i hi (by omega))
      simp [Finset.sum_range_succ', nsmul_eq_mul] at h
      apply (measure_mono (show {p | ∃ t ≤ cut (K + 1), ((K + 1 : ℕ) : ℝ) * b ≤
          dist (p.1 t) (blockJoin start cut p.2 (K + 1) t)} ⊆
          blockDiscrepancy start cut (K + 1) ((K : ℝ) * b) from ?_)).trans
        (h.trans ?_)
      · rintro p ⟨t, ht, he⟩
        refine ⟨t, ht, ?_⟩
        push_cast at he
        nlinarith
      · gcongr
        exact_mod_cast Nat.le_succ K

/-- The retry controls from Lemma 3.6's reduction imply the multiblock
stretched-log tail. Controls are needed only at positive split times. -/
theorem UnitPoissonCountLaw.demon_multiblock_of_retry_controls
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    {D : Set (Space d)} (hD : MeasurableSet D) (start : Space d)
    {cut : ℕ → ℕ} (hcut : Monotone cut) (hzero : cut 0 = 0)
    {K : ℕ} (hK : 1 ≤ K) (hH : 1 ≤ cut K) {ξ C c : ℝ}
    (hcontrol : ∀ i < K, 1 ≤ cut i → Nonempty
      (Demon.CleanerPrefixRetryControl μ config D start (cut i) (cut K - cut i) ξ C c)) :
    Demon.cleanerBlockCoupling μ config D start cut
      {p | ∃ t ≤ cut K, (K : ℝ) * (cut K : ℝ) ^ (2 * ξ) ≤
        dist (p.1 t) (blockJoin start cut p.2 K t)} ≤
      (K : ℝ≥0∞) * ENNReal.ofReal (C * Real.exp (-c * Real.log (cut K : ℝ) ^ 2)) := by
  have hpos : (0 : ℝ) < cut K := by exact_mod_cast (show 0 < cut K by omega)
  apply hProcess.demon_multiblock_uniform_error_le hc hd hD start hcut hzero hK
    (Real.rpow_pos_of_pos hpos _) _
  intro i hi hn
  obtain ⟨a⟩ := hcontrol i hi hn
  have hle : cut i ≤ cut K := hcut (by omega)
  simpa only [Nat.add_sub_of_le hle] using hProcess.demon_prefix_retry_bound hc hd hD a

end Capacity
