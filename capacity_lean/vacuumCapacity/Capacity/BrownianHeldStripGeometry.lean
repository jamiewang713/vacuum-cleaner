import Capacity.BrownianTubeGeometry

/-! A two-phase tube event reaches the middle of the target interval and
then stays there. One such event works for every allowed remaining duration. -/

noncomputable section

open Set
open scoped NNReal

namespace Capacity

variable {Ω : Type*} {B : ℝ≥0 → Ω → ℝ}

/-- Zero-drift tube blocks control the whole path, with the endpoint error
budget plus one local displacement allowance. -/
theorem brownian_zero_tube_uniform_bound
    {n : ℕ} (hn : 0 < n) (T : ℝ≥0) {ε u : ℝ} (hε : 0 ≤ ε)
    {ω : Ω} (hzero : B 0 ω = 0)
    (hω : ω ∈ brownianTubeBlocks B (T / n) 0 (ε / n) u n)
    {s : ℝ≥0} (hs : s ≤ T) : |B s ω| < ε + u := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hnn : (0 : ℝ≥0) < n := by exact_mod_cast hn
  let Δ : ℝ≥0 := T / n
  have hT : (n : ℝ≥0) * Δ = T := mul_div_cancel₀ T hnn.ne'
  obtain ⟨j, hj, hl, hr⟩ := exists_time_block hn Δ s (hT.symm ▸ hs)
  have he := brownianTubeBlocks_endpoint_error Δ 0 (ε / n) u hzero hω hj.le
  simp only [mul_zero, sub_zero] at he
  have hbudget : (j : ℝ) * (ε / n) ≤ ε := by
    calc
      _ ≤ (n : ℝ) * (ε / n) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hj.le) (div_nonneg hε hnr.le)
      _ = _ := mul_div_cancel₀ _ hnr.ne'
  have hall := (brownianTubeBlocks_mem_iff Δ 0 (ε / n) u n ω).mp hω
  have hdt : s - (j : ℝ≥0) * Δ ∈ Icc 0 Δ := by
    refine ⟨zero_le, tsub_le_iff_right.mpr ?_⟩
    simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm] using hr
  have hc := (hall j hj).2 (s - (j : ℝ≥0) * Δ) hdt
  change |B ((j : ℝ≥0) * Δ + (s - (j : ℝ≥0) * Δ)) ω - B ((j : ℝ≥0) * Δ) ω| < u at hc
  rw [add_tsub_cancel_of_le hl] at hc
  have habs := abs_add_le (B ((j : ℝ≥0) * Δ) ω) (B s ω - B ((j : ℝ≥0) * Δ) ω)
  rw [add_sub_cancel] at habs
  linarith

/-- Stay in the strip through `hi`, and stay strictly in the terminal interval at
every time between `lo` and `hi`. -/
def brownianHeldStripEvent (B : ℝ≥0 → Ω → ℝ) (x : ℝ) (lo hi : ℝ≥0) : Set Ω :=
  {ω | (∀ s ∈ Icc 0 hi, x + B s ω ∈ Ioo 0 4) ∧
    ∀ s ∈ Icc lo hi, x + B s ω ∈ Ioo 2 3}

/-- Reach the middle by `S<=lo`, then use zero-drift blocks for duration
`hi`. The latter cover every possible remaining terminal time in `[lo,hi]`. -/
theorem brownian_two_phase_blocks_imply_held_strip
    {b x : ℝ} (hb : 0 < b) (hbx : b ≤ x) (hx : x ≤ 3 / 4)
    {n : ℕ} (hn : 0 < n) {S lo hi : ℝ≥0} (hSlo : S ≤ lo)
    {ω : Ω} (hzero : B 0 ω = 0)
    (hfirst : ω ∈ brownianTubeBlocks B (S / n)
      ((5 / 2 - x) / n) ((b / 8) / n) (b / 8) n)
    (hsecond : ω ∈ brownianTubeBlocks (fun s ω ↦ B (S + s) ω - B S ω)
      (hi / n) 0 ((b / 8) / n) (b / 8) n) :
    ω ∈ brownianHeldStripEvent B x lo hi := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hnn : (0 : ℝ≥0) < n := by exact_mod_cast hn
  have he := brownianTubeBlocks_endpoint_error (S / n) ((5 / 2 - x) / n)
    ((b / 8) / n) (b / 8) hzero hfirst (le_refl n)
  rw [mul_div_cancel₀ S hnn.ne', mul_div_cancel₀ _ hnr.ne', mul_div_cancel₀ _ hnr.ne'] at he
  have hendpoint : |x + B S ω - 5 / 2| ≤ b / 8 := by
    convert he using 1
    congr 1
    ring
  have hhold (s : ℝ≥0) (hSs : S ≤ s) (hs : s ≤ hi) : x + B s ω ∈ Ioo 2 3 := by
    have hz : (fun t ω ↦ B (S + t) ω - B S ω) 0 ω = 0 := by simp
    have h := brownian_zero_tube_uniform_bound hn hi (by linarith : 0 ≤ b / 8)
      hz hsecond ((tsub_le_self : s - S ≤ s).trans hs)
    change |B (S + (s - S)) ω - B S ω| < b / 8 + b / 8 at h
    rw [add_tsub_cancel_of_le hSs] at h
    have h1 := abs_le.mp hendpoint
    have h2 := abs_lt.mp h
    exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  constructor
  · intro s hs
    by_cases h : s ≤ S
    · exact (brownian_tube_blocks_imply_strip hb hbx hx hn S hzero hfirst).1 s ⟨zero_le, h⟩
    · have hh := hhold s (le_of_not_ge h) hs.2
      exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
  · intro s hs
    exact hhold s (hSlo.trans hs.1) hs.2

end Capacity
