import Capacity.BrownianTubeBlocks

/-! The short tube events force a continuous-time strip crossing. These
facts are deterministic and require no further assumptions about the law. -/

noncomputable section

open Set
open scoped NNReal

namespace Capacity

variable {Ω : Type*} {B : ℝ≥0 → Ω → ℝ}

theorem brownianTubeBlocks_mem_iff (Δ : ℝ≥0) (a r u : ℝ) (n : ℕ) (ω : Ω) :
    ω ∈ brownianTubeBlocks B Δ a r u n ↔
      ∀ j < n, ω ∈ brownianTubeStepEvent
        (fun s ω ↦ B ((j : ℝ≥0) * Δ + s) ω - B ((j : ℝ≥0) * Δ) ω) Δ a r u := by
  induction n with
  | zero => simp [brownianTubeBlocks]
  | succ n ih =>
    simp only [brownianTubeBlocks, mem_inter_iff, ih, Nat.lt_succ_iff_lt_or_eq,
      or_imp, forall_and, forall_eq]

/-- The endpoint error accumulated through `k` blocks is at most `k*r`. -/
theorem brownianTubeBlocks_endpoint_error
    (Δ : ℝ≥0) (a r u : ℝ) {n : ℕ} {ω : Ω}
    (hzero : B 0 ω = 0) (hω : ω ∈ brownianTubeBlocks B Δ a r u n)
    {k : ℕ} (hk : k ≤ n) :
    |B ((k : ℝ≥0) * Δ) ω - (k : ℝ) * a| ≤ (k : ℝ) * r := by
  have hall := (brownianTubeBlocks_mem_iff Δ a r u n ω).mp hω
  induction k with
  | zero => simp [hzero]
  | succ k ih =>
    have hp := ih (Nat.le_trans (Nat.le_succ k) hk)
    have hstep := (hall k (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk)).1
    change a - r ≤ B ((k : ℝ≥0) * Δ + Δ) ω - B ((k : ℝ≥0) * Δ) ω ∧
      B ((k : ℝ≥0) * Δ + Δ) ω - B ((k : ℝ≥0) * Δ) ω ≤ a + r at hstep
    have hs : |B ((k : ℝ≥0) * Δ + Δ) ω - B ((k : ℝ≥0) * Δ) ω - a| ≤ r :=
      abs_le.mpr ⟨by linarith [hstep.1], by linarith [hstep.2]⟩
    have heq : B (((k + 1 : ℕ) : ℝ≥0) * Δ) ω - ((k + 1 : ℕ) : ℝ) * a =
        (B ((k : ℝ≥0) * Δ) ω - (k : ℝ) * a) +
        (B ((k : ℝ≥0) * Δ + Δ) ω - B ((k : ℝ≥0) * Δ) ω - a) := by
      push_cast
      rw [add_mul, one_mul]
      ring
    rw [heq]
    calc
      _ ≤ |B ((k : ℝ≥0) * Δ) ω - (k : ℝ) * a| +
          |B ((k : ℝ≥0) * Δ + Δ) ω - B ((k : ℝ≥0) * Δ) ω - a| := abs_add_le _ _
      _ ≤ (k : ℝ) * r + r := add_le_add hp hs
      _ = _ := by push_cast; ring

/-- Every time in a finite equal-block interval belongs to a block,
including the final endpoint. -/
theorem exists_time_block {n : ℕ} (hn : 0 < n) (Δ s : ℝ≥0)
    (hs : s ≤ (n : ℝ≥0) * Δ) :
    ∃ j < n, (j : ℝ≥0) * Δ ≤ s ∧ s ≤ ((j + 1 : ℕ) : ℝ≥0) * Δ := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn0 : n = 0
    · subst n
      exact ⟨0, by omega, by simp, hs⟩
    · by_cases hsn : s ≤ (n : ℝ≥0) * Δ
      · obtain ⟨j, hj, hl, hr⟩ := ih (Nat.pos_of_ne_zero hn0) hsn
        exact ⟨j, Nat.lt_succ_of_lt hj, hl, hr⟩
      · exact ⟨n, Nat.lt_succ_self n, le_of_not_ge hsn, hs⟩

/-- Stay in `(0,4)` throughout and finish in `[2,3]`. -/
def brownianStripEvent (B : ℝ≥0 → Ω → ℝ) (x : ℝ) (T : ℝ≥0) : Set Ω :=
  {ω | (∀ s ∈ Icc 0 T, x + B s ω ∈ Ioo 0 4) ∧ x + B T ω ∈ Icc 2 3}

/-- Small endpoint errors and a fixed local margin imply the entire
strip event. The center moves linearly from `x` toward `5/2`. -/
theorem brownian_tube_blocks_imply_strip
    {b x : ℝ} (hb : 0 < b) (hbx : b ≤ x) (hx : x ≤ 3 / 4)
    {n : ℕ} (hn : 0 < n) (T : ℝ≥0) {ω : Ω} (hzero : B 0 ω = 0)
    (hω : ω ∈ brownianTubeBlocks B (T / n)
      ((5 / 2 - x) / n) ((b / 8) / n) (b / 8) n) :
    ω ∈ brownianStripEvent B x T := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hnn : (0 : ℝ≥0) < n := by exact_mod_cast hn
  let Δ : ℝ≥0 := T / n
  let a : ℝ := (5 / 2 - x) / n
  let r : ℝ := (b / 8) / n
  have hT : (n : ℝ≥0) * Δ = T := mul_div_cancel₀ T hnn.ne'
  have har : 0 ≤ a := div_nonneg (by linarith : 0 ≤ 5 / 2 - x) hnr.le
  have hrr : 0 ≤ r := by dsimp [r]; positivity
  have hna : (n : ℝ) * a = 5 / 2 - x := mul_div_cancel₀ _ hnr.ne'
  have hnr' : (n : ℝ) * r = b / 8 := mul_div_cancel₀ _ hnr.ne'
  have hall := (brownianTubeBlocks_mem_iff Δ a r (b / 8) n ω).mp hω
  have hend k (hk : k ≤ n) : |B ((k : ℝ≥0) * Δ) ω - (k : ℝ) * a| ≤ b / 8 := by
    calc
      _ ≤ (k : ℝ) * r := brownianTubeBlocks_endpoint_error Δ a r (b / 8) hzero hω hk
      _ ≤ (n : ℝ) * r := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hrr
      _ = _ := hnr'
  constructor
  · intro s hs
    obtain ⟨j, hj, hjl, hjr⟩ := exists_time_block hn Δ s (hT.symm ▸ hs.2)
    have hlocal := (hall j hj).2 (s - (j : ℝ≥0) * Δ)
    have hdt : s - (j : ℝ≥0) * Δ ∈ Icc 0 Δ := by
      refine ⟨zero_le, ?_⟩
      apply tsub_le_iff_right.mpr
      simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm] using hjr
    have hclose := hlocal hdt
    change |B ((j : ℝ≥0) * Δ + (s - (j : ℝ≥0) * Δ)) ω - B ((j : ℝ≥0) * Δ) ω| < b / 8 at hclose
    rw [add_tsub_cancel_of_le hjl] at hclose
    have he := abs_le.mp (hend j hj.le)
    have hh := abs_lt.mp hclose
    have hja0 : 0 ≤ (j : ℝ) * a := mul_nonneg (Nat.cast_nonneg _) har
    have hja1 : (j : ℝ) * a ≤ 5 / 2 - x := by
      rw [← hna]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj.le) har
    exact ⟨by linarith, by linarith⟩
  · have he := abs_le.mp (hend n le_rfl)
    rw [hT, hna] at he
    exact ⟨by linarith [he.1], by linarith [he.2]⟩

end Capacity
