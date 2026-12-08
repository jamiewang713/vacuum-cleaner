import Paper62.BlockGridComparison

/-! Brownian displacements between the random block clocks and deterministic times. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace Capacity.Paper62

/-- On the same coupling, compare each completed endpoint sum to the
Brownian position throughout the next deterministic block interval.
The window includes that whole interval and the clock error. -/
theorem physical_block_windows {d k n : ℕ} (hd : 0 < d) (np : 0 < n) (kn : k ≤ n)
    {Q : Measure (BrownianTrajectory d)} (hQ : StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q)
    {Z : Type*} [MeasurableSpace Z] {M : Measure Z} {W : Z → BrownianTrajectory d} (hW : HasLaw W Q M)
    (v : Z → Fin k → ℝ≥0) (X : Z → Fin k → Space d) (mean : ℝ≥0) {Δ : ℝ≥0} (hΔ : 0 < Δ)
    (endpoint : ∀ᵐ w ∂M, ∀ j : ℕ, exitPrefixSum (X w) j =
      (Real.sqrt d)⁻¹ • (W w) (exitPrefixSum (v w) j))
    {δ : ℝ≥0∞} (clock : M {w | (Δ:ℝ) < clockDeviation (fun i => (v w i:ℝ)) mean} ≤ δ)
    {p : ℝ} (p₂ : 2 ≤ p) (logs : 2*Real.log (2*n) ≤ p) :
    M {w | ∃ i ≤ k, ∃ t ∈ Icc ((i:ℝ≥0)*mean) ((i:ℝ≥0)*mean+mean),
      1024*Real.exp 1*Real.sqrt (((Δ+mean:ℝ≥0):ℝ)*p) <
        ‖exitPrefixSum (X w) i-(Real.sqrt d)⁻¹ • (W w) t‖} ≤ δ + ENNReal.ofReal (Real.exp (-p)) := by
  let S (w : Z) (i : ℕ) := exitPrefixSum (v w) i
  let u (i : ℕ) := (i:ℝ≥0)*mean
  let H := Δ+mean
  have hH : 0 < H := add_pos_of_pos_of_nonneg hΔ zero_le
  have incl : M {w | ∃ i ≤ k, S w i ∉ Icc (u i-H) (u i+H)} ≤ δ := by
    apply (measure_mono ?_).trans clock
    rintro w ⟨i,hi,bad⟩
    have time : (S w i : ℝ) = exitPrefixSum (fun j => (v w j : ℝ)) i := by
      simp only [S,exitPrefixSum,NNReal.coe_sum]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> rfl
    have gap : (Δ:ℝ) < ‖(S w i:ℝ)-(u i:ℝ)‖ := by
      by_contra! good
      rw [Real.norm_eq_abs,abs_le] at good
      have wide : (Δ:ℝ) ≤ H := by exact_mod_cast (le_add_of_nonneg_right zero_le : Δ ≤ H)
      apply bad
      constructor
      · apply tsub_le_iff_right.mpr
        change (u i:ℝ) ≤ (S w i:ℝ)+H
        linarith only [good.1,wide]
      · change (S w i:ℝ) ≤ (u i:ℝ)+H
        linarith only [good.2,wide]
    rw [time] at gap
    change _ < clockDeviation _ _
    exact gap.trans_le (Finset.le_sup' (fun j => ‖exitPrefixSum (fun a => (v w a:ℝ)) j-(j:ℝ)*mean‖)
      (Finset.mem_range.mpr (by omega : i < k+1)))
  have bound := brownian_grid_clock_comparison hQ hd hW np kn u S hH p₂ logs incl
  apply (measure_mono_ae ?_).trans bound
  filter_upwards [endpoint] with w endpoints
  rintro ⟨i,hi,t,inside,large⟩
  refine ⟨i,hi,t,⟨(tsub_le_self : u i-H ≤ u i).trans inside.1,inside.2.trans ?_⟩,?_⟩
  · exact add_le_add le_rfl (show mean ≤ H from le_add_of_nonneg_left (show 0 ≤ Δ from zero_le))
  · rw [smul_sub,← endpoints i]; exact large

end Capacity.Paper62
