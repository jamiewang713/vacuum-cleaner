import Capacity.ConcatenationJumpTail
import Capacity.BrownianInitialJumpBound
import Capacity.LogSquareJumpTail
import Capacity.JumpComparisonScales

/-! Uniform short-jump control through the local diffusive time, derived
from the original Poisson model and the two explicit comparisons.
No H2, heaviness probability, or conditional coupling estimate is assumed. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal Classical
namespace Capacity
universe u

theorem poisson_long_jump_before_bound
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (hd : 0 < d) {Hb Hc K N : ℕ} {ξ Cb cb Cc cc varianceLo varianceHi a : ℝ}
    (hCb : 0 ≤ Cb) (hCc : 0 ≤ Cc) (hcc : 0 < cc)
    (hBrownian : BrownianCleanerEstimate.{u} (poissonGreedyLaw μ config) Hb ξ Cb cb varianceLo varianceHi)
    (hConcat : PrefixConcatenationEstimate (poissonGreedyLaw μ config) Hc ξ Cc cc)
    (hK : 2 ≤ K) (hKH : K ≤ Hb) (hKN : K ≤ N) (hNH : N ≤ Hc) (ha : 0 < a)
    (hcut : 4 ≤ cc * Real.log (K : ℝ))
    (hinitial : ∀ k : ℕ, k ≤ K → ((K : ℝ) + k) ^ (1 / 3 + 5 * ξ) ≤ a / 4)
    (hlate : ∀ n : ℕ, n < N → ((n : ℝ) + (n + 1 : ℕ)) ^ (3 * ξ) ≤ a / 2)
    (start : Space d) :
    (poissonGreedyLaw μ config start).real {v | ∃ n < N, a < dist (v n) (v (n + 1))} ≤
      16 * varianceHi * d * K / a ^ 2 + Cb * Real.exp (-cb * Real.log (K : ℝ) ^ 2) +
      N * Real.exp (-(volume (ball (0 : Space d) (a / 2))).toReal) +
      Cc * Real.exp (-(cc / 2) * Real.log (K : ℝ) ^ 2) := by
  let law := poissonGreedyLaw μ config
  let := hProcess.greedyLaw_isProbabilityMeasure start
  let := hProcess.greedyLaw_isProbabilityMeasure 0
  let fresh := Real.exp (-(volume (ball (0 : Space d) (a / 2))).toReal)
  let E (n : ℕ) : Set (Path d) := {v | a < dist (v n) (v (n + 1))}
  have hinitialBound := brownian_initial_long_jump_bound hBrownian hCb (by omega) hKH ha hinitial start
  have hstep (j : ℕ) (hj : j ∈ Finset.range (N - K)) :
      (law start).real (E (K + j)) ≤ fresh + Cc * Real.exp (-cc * Real.log ((K + j : ℕ) : ℝ) ^ 2) := by
    have hjN : K + j < N := by have := Finset.mem_range.mp hj; omega
    have h := hConcat.jump_tail start (n := K + j) (by omega)
      (by omega) (hlate _ hjN)
    rw [hProcess.fresh_first_jump_norm_tail hd (a / 2)] at h
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (mul_nonneg hCc (Real.exp_pos _).le)] at h
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rw [ENNReal.toReal_ofReal (by positivity)] at hh
    exact hh
  have hlateBound : (law start).real (⋃ j ∈ Finset.range (N - K), E (K + j)) ≤
      N * fresh + Cc * Real.exp (-(cc / 2) * Real.log (K : ℝ) ^ 2) := by
    apply (measureReal_biUnion_finset_le _ _).trans
    calc
      _ ≤ ∑ j ∈ Finset.range (N - K), (fresh + Cc * Real.exp (-cc * Real.log ((K + j : ℕ) : ℝ) ^ 2)) :=
        Finset.sum_le_sum hstep
      _ = (N - K : ℕ) * fresh + Cc *
          ∑ j ∈ Finset.range (N - K), Real.exp (-cc * Real.log ((K + j : ℕ) : ℝ) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le N K) (Real.exp_pos _).le)
        (mul_le_mul_of_nonneg_left (log_square_jump_tail_sum hcc hK hcut _) hCc)
  have hsub : {v : Path d | ∃ n < N, a < dist (v n) (v (n + 1))} ⊆
      {v | ∃ n < K, a < dist (v n) (v (n + 1))} ∪
        ⋃ j ∈ Finset.range (N - K), E (K + j) := by
    rintro v ⟨n, hn, he⟩
    by_cases hnk : n < K
    · exact Or.inl ⟨n, hnk, he⟩
    · apply Or.inr
      refine mem_iUnion₂.mpr ⟨n - K, Finset.mem_range.mpr (by omega), ?_⟩
      simpa only [E, Set.mem_ofPred_eq, Nat.add_sub_of_le (by omega : K ≤ n)] using he
  apply (measureReal_mono hsub).trans
  apply (measureReal_union_le _ _).trans
  have h := add_le_add hinitialBound hlateBound
  simpa only [add_assoc] using h

theorem Parameters.poisson_long_jump_local_time
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {config : Ω → Configuration d} (hProcess : UnitPoissonCountLaw μ config)
    (p : Parameters d) (hp : p.AdmissibleScales) (hd : 1000 ≤ d)
    (ha : p.a = p.L / (5 * (d : ℝ))) {Cb cb Cc cc varianceLo varianceHi : ℝ}
    (hCb : 0 ≤ Cb) (hCc : 0 ≤ Cc) (hcc : 0 < cc)
    (hdim : 48 / cc ≤ (d : ℝ))
    (hBrownian : BrownianCleanerEstimate.{u} (poissonGreedyLaw μ config) ⌊2 * p.R ^ 2⌋₊
      p.xi Cb cb varianceLo varianceHi)
    (hConcat : PrefixConcatenationEstimate (poissonGreedyLaw μ config) ⌊3 * p.R ^ 2⌋₊
      p.xi Cc cc)
    (start : Space d) :
    (poissonGreedyLaw μ config start).real
      {v | ∃ n < ⌊p.r ^ 2 / 2⌋₊, p.a < dist (v n) (v (n + 1))} ≤
      16 * varianceHi * d * ⌊p.L ^ (1 / 3 : ℝ)⌋₊ / p.a ^ 2 +
      Cb * Real.exp (-cb * Real.log (⌊p.L ^ (1 / 3 : ℝ)⌋₊ : ℝ) ^ 2) +
      (⌊p.r ^ 2 / 2⌋₊ : ℝ) * Real.exp (-(volume (ball (0 : Space d) (p.a / 2))).toReal) +
      Cc * Real.exp (-(cc / 2) * Real.log (⌊p.L ^ (1 / 3 : ℝ)⌋₊ : ℝ) ^ 2) := by
  obtain ⟨hKN, hNH, hi, hl⟩ := p.jump_comparison_scale_bounds hp hd ha
  obtain ⟨hK, hlog⟩ := p.jump_initial_time_log_bounds hp hd
  have hKH := (p.early_lastExit_brownian_scale_bounds hp hd ha).2.1
  have hdR : (1000 : ℝ) ≤ d := by exact_mod_cast hd
  have ha0 : 0 < p.a := by
    have hL : 0 < p.L := (Real.exp_pos _).trans_le (p.exp_half_dim_le_L hp)
    rw [ha]
    positivity
  have hlogL : (d : ℝ) / 2 ≤ Real.log p.L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) (p.exp_half_dim_le_L hp)
  have hcut : 4 ≤ cc * Real.log (⌊p.L ^ (1 / 3 : ℝ)⌋₊ : ℝ) := by
    have hdc := (div_le_iff₀ hcc).mp hdim
    nlinarith [mul_le_mul_of_nonneg_left hlog hcc.le,
      mul_le_mul_of_nonneg_left hlogL hcc.le]
  exact poisson_long_jump_before_bound hProcess (by omega) hCb hCc hcc hBrownian hConcat
    hK hKH hKN hNH ha0 hcut hi hl start

end Capacity
