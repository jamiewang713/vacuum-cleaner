import Capacity.BlockConcatenation

/-! The deterministic interpolation step in once.pdf, Lemma 4.6.
Endpoint approximation alone does not control a path: both block
oscillations are charged explicitly. Truncation and variance replacement
have separate error terms. All statements apply to arbitrary vector paths.
-/

noncomputable section
open MeasureTheory Set Metric
open scoped Classical ENNReal

namespace Capacity

/-- At a time in block i, only that block is unfinished. This includes
zero-length blocks and either convention at a shared endpoint. -/
theorem blockJoin_eq_partial_sum {d : ℕ} (start : Space d) {cut : ℕ → ℕ}
    (hcut : Monotone cut) {B : ℕ → Path d} (hB : ∀ j, B j 0 = 0)
    {i K t : ℕ} (hi : i < K) (hit : cut i ≤ t) (hti : t ≤ cut (i + 1)) :
    blockJoin start cut B K t =
      start + (∑ j ∈ Finset.range i, B j (noiseWindowLength cut j)) + B i (t - cut i) := by
  have hprefix : ∀ j < i, min (t - cut j) (noiseWindowLength cut j) =
      noiseWindowLength cut j := by
    intro j hj
    have hji := hcut (show j + 1 ≤ i by omega)
    have hjj := hcut (show j ≤ j + 1 by omega)
    unfold noiseWindowLength
    omega
  have hcurrent : min (t - cut i) (noiseWindowLength cut i) = t - cut i := by
    unfold noiseWindowLength
    omega
  have hsuffix : ∀ j, i < j → j < K →
      B j (min (t - cut j) (noiseWindowLength cut j)) = 0 := by
    intro j hij _
    have hji := hcut (show i + 1 ≤ j by omega)
    rw [Nat.sub_eq_zero_of_le (hti.trans hji), zero_min, hB]
  have hsum : (∑ j ∈ Finset.range K, B j (min (t - cut j) (noiseWindowLength cut j))) =
      ∑ j ∈ Finset.range (i + 1), B j (min (t - cut j) (noiseWindowLength cut j)) := by
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j hj hj'
    exact hsuffix j (by simpa using hj') (Finset.mem_range.mp hj)
  unfold blockJoin
  rw [hsum, Finset.sum_range_succ, hcurrent]
  have heq : (∑ j ∈ Finset.range i, B j (min (t - cut j) (noiseWindowLength cut j))) =
      ∑ j ∈ Finset.range i, B j (noiseWindowLength cut j) :=
    Finset.sum_congr rfl (fun j hj => by rw [hprefix j (Finset.mem_range.mp hj)])
  rw [heq]
  abel

theorem exists_block_at {cut : ℕ → ℕ} (hzero : cut 0 = 0)
    {K t : ℕ} (hK : 0 < K) (ht : t ≤ cut K) :
    ∃ i < K, cut i ≤ t ∧ t ≤ cut (i + 1) := by
  induction K with
  | zero => omega
  | succ K ih =>
      by_cases h : cut K ≤ t
      · exact ⟨K, by omega, h, ht⟩
      · by_cases hK0 : K = 0
        · subst K
          omega
        · exact (ih (by omega) (by omega)).imp fun i hi => ⟨by omega, hi.2⟩

/-- Endpoint sums may use truncated variables X. If no block is truncated,
endpoint error plus the two within-block oscillations controls every time. -/
theorem blockJoin_dist_le_of_endpoints {d : ℕ} {start : Space d} {cut : ℕ → ℕ}
    (hcut : Monotone cut) (hzero : cut 0 = 0) {K : ℕ} (hK : 0 < K)
    {B : ℕ → Path d} (hB : ∀ i, B i 0 = 0) {X : ℕ → Space d} {Z : Path d}
    {e r q : ℝ} (hX : ∀ i < K, X i = B i (noiseWindowLength cut i))
    (hend : ∀ i < K, dist (start + ∑ j ∈ Finset.range i, X j) (Z (cut i)) ≤ e)
    (hblock : ∀ i < K, ∀ s ≤ noiseWindowLength cut i, ‖B i s‖ ≤ r)
    (hosc : ∀ i < K, ∀ s ≤ noiseWindowLength cut i, dist (Z (cut i)) (Z (cut i + s)) ≤ q)
    {t : ℕ} (ht : t ≤ cut K) :
    dist (blockJoin start cut B K t) (Z t) ≤ e + r + q := by
  obtain ⟨i, hi, hit, hti⟩ := exists_block_at hzero hK ht
  have hs : t - cut i ≤ noiseWindowLength cut i := by unfold noiseWindowLength; omega
  have heq : (∑ j ∈ Finset.range i, X j) =
      ∑ j ∈ Finset.range i, B j (noiseWindowLength cut j) :=
    Finset.sum_congr rfl (fun j hj => hX j (by have := Finset.mem_range.mp hj; omega))
  rw [blockJoin_eq_partial_sum start hcut hB hi hit hti]
  have h1 := dist_triangle
    (start + (∑ j ∈ Finset.range i, B j (noiseWindowLength cut j)) + B i (t - cut i))
    (start + ∑ j ∈ Finset.range i, B j (noiseWindowLength cut j)) (Z (cut i))
  have h2 := dist_triangle
    (start + (∑ j ∈ Finset.range i, B j (noiseWindowLength cut j)) + B i (t - cut i))
    (Z (cut i)) (Z t)
  have he := hend i hi
  rw [heq] at he
  have ho := hosc i hi (t - cut i) hs
  rw [Nat.add_sub_of_le hit] at ho
  have hd : dist
      (start + (∑ j ∈ Finset.range i, B j (noiseWindowLength cut j)) + B i (t - cut i))
      (start + ∑ j ∈ Finset.range i, B j (noiseWindowLength cut j)) = ‖B i (t - cut i)‖ := by
    simp [dist_eq_norm]
  rw [hd] at h1
  have hb := hblock i hi (t - cut i) hs
  linarith

/-- Replacing the block variance by the common diffusivity costs exactly
the standard-deviation error times the Brownian path bound. -/
theorem dist_smul_le_of_variance_error {d : ℕ} (x b : Space d)
    {σ τ δ M e : ℝ} (hδ : |σ - τ| ≤ δ) (hM : ‖b‖ ≤ M)
    (he : dist x (τ • b) ≤ e) : dist x (σ • b) ≤ e + δ * M := by
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hδ
  calc
    _ ≤ dist x (τ • b) + dist (τ • b) (σ • b) := dist_triangle _ _ _
    _ = dist x (τ • b) + |σ - τ| * ‖b‖ := by
      rw [dist_eq_norm (τ • b) (σ • b), ← sub_smul, norm_smul,
        Real.norm_eq_abs, abs_sub_comm]
    _ ≤ _ := add_le_add he (mul_le_mul hδ hM (norm_nonneg _) hδ0)

end Capacity
