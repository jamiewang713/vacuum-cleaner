import Capacity.Definitions
import Capacity.NoiseWindows

/-! Deterministic and probability bookkeeping for concatenating finitely many
origin-based paths. Each local coupling error is charged once, including at
block endpoints and in the presence of zero-length blocks. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal

namespace Capacity

def blockJoin {d : ℕ} (start : Space d) (cut : ℕ → ℕ) (B : ℕ → Path d) (K : ℕ) : Path d :=
  fun t => start + ∑ i ∈ Finset.range K, B i (min (t - cut i) (noiseWindowLength cut i))

theorem measurable_blockJoin {d : ℕ} (start : Space d) (cut : ℕ → ℕ) (K : ℕ) :
    Measurable (fun B : ℕ → Path d => blockJoin start cut B K) := by
  apply measurable_pi_lambda
  intro t
  exact measurable_const.add (Finset.measurable_sum _ (fun i _ =>
    (measurable_pi_apply _).comp (measurable_pi_apply i)))

theorem block_increments_telescope {d : ℕ} (W : Path d) (cut : ℕ → ℕ) (K t : ℕ) :
    (∑ i ∈ Finset.range K, (W (min t (cut (i + 1))) - W (min t (cut i)))) =
      W (min t (cut K)) - W (min t (cut 0)) := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ, ih]; abel

theorem blockJoin_error_le {d : ℕ} {start : Space d} {W : Path d} {B : ℕ → Path d}
    {cut : ℕ → ℕ} (hcut : Monotone cut) (hzero : cut 0 = 0) (hW : W 0 = start)
    (hB : ∀ i, B i 0 = 0) (K : ℕ) (δ : ℕ → ℝ) (hδ : ∀ i < K, 0 ≤ δ i)
    (hclose : ∀ i < K, ∀ s ≤ noiseWindowLength cut i,
      dist (W (cut i + s)) (W (cut i) + B i s) ≤ δ i)
    {t : ℕ} (ht : t ≤ cut K) :
    dist (W t) (blockJoin start cut B K t) ≤ ∑ i ∈ Finset.range K, δ i := by
  have hterm (i : ℕ) (hi : i ∈ Finset.range K) :
      ‖(W (min t (cut (i + 1))) - W (min t (cut i))) -
        B i (min (t - cut i) (noiseWindowLength cut i))‖ ≤ δ i := by
    have hiK := Finset.mem_range.mp hi
    have hinc : cut i ≤ cut (i + 1) := hcut (by omega)
    by_cases hti : t ≤ cut i
    · simpa only [min_eq_left hti, min_eq_left (hti.trans hinc),
        Nat.sub_eq_zero_of_le hti, zero_min, hB, sub_self, sub_zero, norm_zero] using hδ i hiK
    · let s := min (t - cut i) (noiseWindowLength cut i)
      have hs : s ≤ noiseWindowLength cut i := min_le_right _ _
      have heq : cut i + s = min t (cut (i + 1)) := by
        dsimp [s, noiseWindowLength]
        omega
      have h := hclose i hiK s hs
      rw [heq, dist_eq_norm] at h
      rw [min_eq_right (by omega : cut i ≤ t)]
      convert h using 1
      congr 1
      abel
  have hsum := block_increments_telescope W cut K t
  rw [min_eq_left ht, hzero, min_zero, hW] at hsum
  rw [dist_eq_norm, blockJoin]
  have heq : W t - (start + ∑ i ∈ Finset.range K,
      B i (min (t - cut i) (noiseWindowLength cut i))) =
      ∑ i ∈ Finset.range K, ((W (min t (cut (i + 1))) - W (min t (cut i))) -
        B i (min (t - cut i) (noiseWindowLength cut i))) := by
    rw [Finset.sum_sub_distrib, hsum]
    abel
  rw [heq]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)

theorem blockJoin_error_probability_le {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (P : Measure Ξ) (W : Ξ → Path d) (B : Ξ → ℕ → Path d) (start : Space d)
    {cut : ℕ → ℕ} (hcut : Monotone cut) (hzero : cut 0 = 0)
    (hW : ∀ ω, W ω 0 = start) (hB : ∀ ω i, B ω i 0 = 0)
    (K : ℕ) (δ : ℕ → ℝ) (hδ : ∀ i < K, 0 ≤ δ i) (ε : ℕ → ℝ≥0∞)
    (hbound : ∀ i < K, P {ω | ∃ s ≤ noiseWindowLength cut i,
      δ i < dist (W ω (cut i + s)) (W ω (cut i) + B ω i s)} ≤ ε i) :
    P {ω | ∃ t ≤ cut K, (∑ i ∈ Finset.range K, δ i) <
      dist (W ω t) (blockJoin start cut (B ω) K t)} ≤ ∑ i ∈ Finset.range K, ε i := by
  let E := fun i => {ω | ∃ s ≤ noiseWindowLength cut i,
    δ i < dist (W ω (cut i + s)) (W ω (cut i) + B ω i s)}
  have hsub : {ω | ∃ t ≤ cut K, (∑ i ∈ Finset.range K, δ i) <
      dist (W ω t) (blockJoin start cut (B ω) K t)} ⊆ ⋃ i ∈ Finset.range K, E i := by
    rintro ω ⟨t, ht, herr⟩
    by_contra h
    have hclose : ∀ i < K, ∀ s ≤ noiseWindowLength cut i,
        dist (W ω (cut i + s)) (W ω (cut i) + B ω i s) ≤ δ i := by
      intro i hi s hs
      by_contra he
      exact h (mem_iUnion.mpr ⟨i, mem_iUnion.mpr
        ⟨Finset.mem_range.mpr hi, s, hs, lt_of_not_ge he⟩⟩)
    exact (not_lt_of_ge (blockJoin_error_le hcut hzero (hW ω) (hB ω) K δ hδ hclose ht)) herr
  exact (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
    (Finset.sum_le_sum (fun i hi => hbound i (Finset.mem_range.mp hi))))

end Capacity
