import Capacity.H2ConcatenationSharp
import Capacity.DemonMultiblockBound

/-! Concatenation at the induction horizon from strictly smaller hypotheses.

The first block agrees exactly. At every positive split `n`, the radial
hypothesis is used only through `H - n < H`; H2 is used at `H / 16 < H`.
The remaining suffix must be at least the fixed restart cutoff. In particular,
equal blocks of length at least the cutoff satisfy this condition.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Classical ENNReal Topology

namespace Capacity

/-- Radial H1 only at positive integer times strictly below the horizon. -/
def RadialH1Below {d : ℕ} (law : Parameters.FreshLaw d) (H : ℝ) : Prop :=
  ∀ t : ℕ, 1 ≤ t → (t : ℝ) < H →
    law 0 {w | ‖w t‖ ≤ (t : ℝ) ^ (1 / 4 : ℝ)} ≤
      ENNReal.ofReal ((t : ℝ) ^ (-10 : ℝ))

theorem RadialH1Below.at {d : ℕ} {law : Parameters.FreshLaw d} {H S : ℝ}
    (h : RadialH1Below law H) (hS : S < H) : RadialH1 law S :=
  fun t ht hts => h t ht (hts.trans_lt hS)

/-- H1(<H), H2(<H) give a joint coupling with genuinely independent fresh
blocks. The constant and the large-time threshold are uniform in the start,
the partition, and the induction horizon. No Brownian comparison is used. -/
theorem UnitPoissonCountLaw.multiblock_of_h1Below_h2Below
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config)
    {p : H2DensityParameters} {η : ℝ} (hp : H2ConcatenationConditions d p η) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ H : ℕ in atTop,
      RadialH1Below (poissonGreedyLaw μ config) H → H2DensityBelow μ config p H →
      ∀ (start : Space d) (cut : ℕ → ℕ) (K : ℕ),
      Monotone cut → cut 0 = 0 → 1 ≤ K → cut K = H →
      (∀ i < K, 1 ≤ cut i → p.cutoff ≤ H - cut i) →
      BlockConcatenationLaw (poissonGreedyLaw μ config) start cut
        (Demon.cleanerBlockCoupling μ config univ start cut) ∧
      Demon.cleanerBlockCoupling μ config univ start cut
        {q | ∃ t ≤ H,
          (K : ℝ) * (32 * B * (Real.log (H : ℝ) ^ 2 + 2) * (H : ℝ) ^ p.exponent) ≤
            dist (q.1 t) (blockJoin start cut q.2 K t)} ≤
        (K : ℝ≥0∞) *
          ENNReal.ofReal (7 * Real.exp (-p.concatenationRate * Real.log (H : ℝ) ^ 2)) := by
  obtain ⟨B, hB, hlarge⟩ := hProcess.h2_prefix_sharp_rate_eventually hc hp
  refine ⟨B, hB, ?_⟩
  filter_upwards [hlarge, eventually_ge_atTop 1,
    h2LocalScale_tendsto.eventually (eventually_ge_atTop p.minScale)]
    with H hH hHpos hscale hH1 hH2 start cut K hcut hzero hK hlast hroom
  have hd : 0 < d := by have := hp.dimension; omega
  refine ⟨hProcess.demon_cleanerBlockCoupling_law hc hd MeasurableSet.univ start hcut, ?_⟩
  have hHR : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hlocal : H2DensityAtScale μ config p (h2LocalScale H) :=
    hH2 _ hscale (by unfold h2LocalScale; linarith)
  have hbound := hProcess.demon_multiblock_uniform_error_le hc hd MeasurableSet.univ
    start hcut hzero hK
    (show 0 < 32 * B * (Real.log (H : ℝ) ^ 2 + 2) * (H : ℝ) ^ p.exponent by
      have := Real.rpow_pos_of_pos hHR p.exponent
      positivity)
    (ENNReal.ofReal (7 * Real.exp (-p.concatenationRate * Real.log (H : ℝ) ^ 2))) ?_
  · simpa only [hlast] using hbound
  · intro i hi hn
    have hin : cut i ≤ H := by rw [← hlast]; exact hcut (by omega)
    have hshort : ((H - cut i : ℕ) : ℝ) < H := by exact_mod_cast (show H - cut i < H by omega)
    have h := hH start (cut i) (H - cut i) (H - cut i : ℕ)
      (Nat.add_sub_of_le hin) (hH1.at hshort) (hroom i hi hn) le_rfl hlocal
    simpa only [hlast] using h

end Capacity
