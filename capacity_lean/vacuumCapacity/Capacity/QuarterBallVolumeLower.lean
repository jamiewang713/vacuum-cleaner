import Capacity.ShortOldHistoryScales
import Capacity.UniformBallVolume
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-! The quarter-radius Euclidean ball has exponentially growing volume. -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal Classical Topology

namespace Capacity

private theorem factorial_upper (n : ℕ) (hn : 0 < n) :
    (↑(Nat.factorial n) : ℝ) ≤ Real.exp 1 * Real.sqrt (2 * n) *
      ((n : ℝ) / Real.exp 1) ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have h := Stirling.stirlingSeq'_antitone (Nat.zero_le k)
  change Stirling.stirlingSeq (k + 1) ≤ Stirling.stirlingSeq (0 + 1) at h
  rw [Stirling.stirlingSeq_one, Stirling.stirlingSeq] at h
  have hs : 0 < Real.sqrt (2 * (↑(k + 1) : ℝ)) *
      ((↑(k + 1) : ℝ) / Real.exp 1) ^ (k + 1) := by positivity
  have h' := (div_le_iff₀ hs).mp h
  have hsqrt : 1 ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_nonneg (2 : ℝ)]
  calc
    _ ≤ (Real.exp 1 / Real.sqrt 2) *
        (Real.sqrt (2 * (↑(k + 1) : ℝ)) *
          ((↑(k + 1) : ℝ) / Real.exp 1) ^ (k + 1)) := h'
    _ ≤ Real.exp 1 *
        (Real.sqrt (2 * (↑(k + 1) : ℝ)) *
          ((↑(k + 1) : ℝ) / Real.exp 1) ^ (k + 1)) := by
      gcongr
      exact div_le_self (Real.exp_pos _).le hsqrt
    _ = _ := by simp only [Nat.succ_eq_add_one]; ring

private theorem quarter_base_gt :
    (103 / 100 : ℝ) < 39 * Real.pi * Real.exp 1 / 320 := by
  have hp := Real.pi_gt_d2
  have he := Real.exp_one_gt_d9
  have h₁ : (3.14 : ℝ) * Real.exp 1 < Real.pi * Real.exp 1 :=
    mul_lt_mul_of_pos_right hp (Real.exp_pos _)
  have h₂ : (3.14 : ℝ) * 2.7182818283 < 3.14 * Real.exp 1 := by
    nlinarith
  nlinarith

private theorem quarter_real_lower {d : ℕ} (hd : 39 ≤ d) :
    (103 / 100 : ℝ) ^ ((d + 1) / 2) /
      (8 * ((↑((d + 1) / 2) : ℝ) + 1) ^ 2) ≤
      (((1 / 4 : ℝ) * Real.sqrt d) * Real.sqrt Real.pi) ^ d /
        Real.Gamma ((d : ℝ) / 2 + 1) := by
  let n : ℕ := (d + 1) / 2
  let B : ℝ := ((1 / 4 : ℝ) * Real.sqrt d) * Real.sqrt Real.pi
  have hn : 20 ≤ n := by dsimp [n]; omega
  have hn0 : 0 < n := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hpar : d = 2 * n ∨ d + 1 = 2 * n := by dsimp [n]; omega
  have hdn : d ≤ 2 * n := by omega
  have hnd : (39 / 20 : ℝ) * n ≤ d := by
    have h : 2 * n ≤ d + 1 := by omega
    have hn20 : (20 : ℝ) ≤ n := by exact_mod_cast hn
    have hR : (2 : ℝ) * n ≤ d + 1 := by exact_mod_cast h
    nlinarith
  have hBpos : 0 < B := by dsimp [B]; positivity
  have hBsq : B ^ 2 = Real.pi * d / 16 := by
    dsimp [B]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ d),
      Real.sq_sqrt Real.pi_nonneg]
    ring
  have hBone : 1 ≤ B := by
    have hp := Real.pi_gt_three
    have hd39 : (39 : ℝ) ≤ d := by exact_mod_cast hd
    have hmul := mul_lt_mul_of_pos_right hp hdR
    rw [← sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) hBpos.le]
    rw [hBsq]
    nlinarith
  have hBn : B ≤ n := by
    have hp := Real.pi_lt_four
    have hdnR : (d : ℝ) ≤ 2 * n := by exact_mod_cast hdn
    rw [← sq_le_sq₀ hBpos.le hnR.le, hBsq]
    nlinarith [sq_nonneg ((n : ℝ) - 1)]
  have hpow : (B ^ 2) ^ n ≤ (n : ℝ) * B ^ d := by
    rcases hpar with he | ho
    · rw [he, pow_mul]
      exact le_mul_of_one_le_left (pow_nonneg (sq_nonneg B) _) (by exact_mod_cast hn0)
    · have he : 2 * n = d + 1 := by omega
      rw [← pow_mul, he, pow_succ]
      simpa only [mul_comm] using
        mul_le_mul_of_nonneg_left hBn (pow_nonneg hBpos.le _)
  have hΓpos : 0 < Real.Gamma ((d : ℝ) / 2 + 1) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hΓ : Real.Gamma ((d : ℝ) / 2 + 1) ≤ (Nat.factorial n : ℝ) := by
    have h₁ : ((d : ℝ) / 2 + 1) ∈ Set.Ici (2 : ℝ) := by
      simp only [Set.mem_Ici]
      have hd39 : (39 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have h₂ : ((n : ℝ) + 1) ∈ Set.Ici (2 : ℝ) := by
      simp only [Set.mem_Ici]
      have hn1 : 1 ≤ n := by omega
      exact_mod_cast (show 2 ≤ n + 1 by omega)
    have h₃ : (d : ℝ) / 2 + 1 ≤ (n : ℝ) + 1 := by
      have hdnR : (d : ℝ) ≤ 2 * n := by exact_mod_cast hdn
      linarith
    have h := Real.Gamma_strictMonoOn_Ici.monotoneOn h₁ h₂ h₃
    simpa only [← Nat.cast_add, Real.Gamma_nat_eq_factorial] using h
  have hnum : (103 / 100 : ℝ) * ((n : ℝ) / Real.exp 1) ≤ B ^ 2 := by
    rw [hBsq]
    have hb := quarter_base_gt.le
    have hβ : (103 / 100 : ℝ) / Real.exp 1 ≤ 39 * Real.pi / 320 := by
      apply (div_le_iff₀ (Real.exp_pos 1)).2
      convert hb using 1 <;> ring
    calc
      _ = ((103 / 100 : ℝ) / Real.exp 1) * n := by ring
      _ ≤ (39 * Real.pi / 320) * n :=
        mul_le_mul_of_nonneg_right hβ hnR.le
      _ ≤ Real.pi * d / 16 := by
        have h := mul_le_mul_of_nonneg_left hnd Real.pi_pos.le
        nlinarith
  have hpoly : Real.exp 1 * Real.sqrt (2 * n) * n ≤
      8 * ((n : ℝ) + 1) ^ 2 := by
    have he := Real.exp_one_lt_three
    have hs : Real.sqrt (2 * n) ≤ 2 * n := by
      rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)]
      rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * n)]
      nlinarith [sq_nonneg ((n : ℝ) - 1)]
    nlinarith [mul_nonneg (Real.sqrt_nonneg (2 * n)) hnR.le]
  have hfac := factorial_upper n hn0
  have hmain : (103 / 100 : ℝ) ^ n * Real.Gamma ((d : ℝ) / 2 + 1) ≤
      (8 * ((n : ℝ) + 1) ^ 2) * B ^ d := by
    calc
      _ ≤ (103 / 100 : ℝ) ^ n * (Nat.factorial n : ℝ) := by gcongr
      _ ≤ (103 / 100 : ℝ) ^ n *
          (Real.exp 1 * Real.sqrt (2 * n) * ((n : ℝ) / Real.exp 1) ^ n) := by gcongr
      _ = (Real.exp 1 * Real.sqrt (2 * n)) *
          (((103 / 100 : ℝ) * ((n : ℝ) / Real.exp 1)) ^ n) := by rw [mul_pow]; ring
      _ ≤ (Real.exp 1 * Real.sqrt (2 * n)) * (B ^ 2) ^ n := by gcongr
      _ ≤ (Real.exp 1 * Real.sqrt (2 * n)) * ((n : ℝ) * B ^ d) := by gcongr
      _ ≤ _ := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hpoly (pow_nonneg hBpos.le d)
  change (103 / 100 : ℝ) ^ n / (8 * ((n : ℝ) + 1) ^ 2) ≤
    B ^ d / Real.Gamma ((d : ℝ) / 2 + 1)
  apply (div_le_div_iff₀ (by positivity) hΓpos).2
  nlinarith [hmain]

theorem quarter_ball_volume_exp_lower {d : ℕ} (hd : 39 ≤ d) :
    ENNReal.ofReal ((103 / 100 : ℝ) ^ ((d + 1) / 2) /
      (8 * ((↑((d + 1) / 2) : ℝ) + 1) ^ 2)) ≤
      volume (ball (0 : Space d) ((1 / 4 : ℝ) * Real.sqrt d)) := by
  letI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hr : 0 ≤ (1 / 4 : ℝ) * Real.sqrt d := by positivity
  have hreal := quarter_real_lower hd
  apply (ENNReal.ofReal_le_ofReal hreal).trans_eq
  rw [EuclideanSpace.volume_ball, Fintype.card_fin,
    ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr d)]
  congr 1
  rw [mul_pow]
  ring

/-- For sufficiently large dimension, a ball of radius `sqrt d / 4` already
has volume larger than the sublinear old-history threshold. -/
theorem quarter_ball_volume_above_short_history_eventually :
    ∀ᶠ d : ℕ in atTop,
      ENNReal.ofReal (shortOldHistoryVolume d) <
        volume (ball (0 : Space d) ((1 / 4 : ℝ) * Real.sqrt d)) := by
  let q : ℝ := (100 / 103 : ℝ)
  have hq0 : 0 < q := by dsimp [q]; norm_num
  have hq1 : q < 1 := by dsimp [q]; norm_num
  have hsmall : Tendsto (fun n : ℕ =>
      32 * ((n : ℝ) ^ 2 * Real.exp (2 * (n : ℝ) ^ (3 / 4 : ℝ)) * q ^ n))
      atTop (𝓝 0) := by
    simpa using (sublinear_exponential_geometric_tendsto 2 2 hq0 hq1).const_mul 32
  have hdiv : Tendsto (fun d : ℕ => (d + 1) / 2) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (2 * b)] with d hd
    omega
  have hev : ∀ᶠ d : ℕ in atTop,
      32 * ((((d + 1) / 2 : ℕ) : ℝ) ^ 2 *
        Real.exp (2 * ((((d + 1) / 2 : ℕ) : ℝ) ^ (3 / 4 : ℝ))) *
        q ^ ((d + 1) / 2)) < 1 :=
    hdiv.eventually (hsmall.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  filter_upwards [hev, eventually_ge_atTop 39] with d hsmall_d hd
  let n : ℕ := (d + 1) / 2
  have hn : 20 ≤ n := by dsimp [n]; omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hdn : d ≤ 2 * n := by dsimp [n]; omega
  have hdnR : (d : ℝ) ≤ 2 * n := by exact_mod_cast hdn
  have hrpow : (d : ℝ) ^ (3 / 4 : ℝ) ≤
      2 * (n : ℝ) ^ (3 / 4 : ℝ) := by
    calc
      _ ≤ (2 * (n : ℝ)) ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hdnR (by norm_num)
      _ = (2 : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hnR.le]
      _ ≤ 2 * (n : ℝ) ^ (3 / 4 : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa only [Real.rpow_one] using
          (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (by norm_num : (3 / 4 : ℝ) ≤ 1))
  have hexp : Real.exp ((d : ℝ) ^ (3 / 4 : ℝ)) ≤
      Real.exp (2 * (n : ℝ) ^ (3 / 4 : ℝ)) := Real.exp_le_exp.mpr hrpow
  have hpoly : 8 * ((n : ℝ) + 1) ^ 2 ≤ 32 * (n : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have h2 : (n : ℝ) + 1 ≤ 2 * n := by linarith
    calc
      _ ≤ 8 * (2 * (n : ℝ)) ^ 2 := by gcongr
      _ = _ := by ring
  have hA : (8 * ((n : ℝ) + 1) ^ 2) *
      Real.exp ((d : ℝ) ^ (3 / 4 : ℝ)) * q ^ n < 1 := by
    have hbound : (8 * ((n : ℝ) + 1) ^ 2) *
        Real.exp ((d : ℝ) ^ (3 / 4 : ℝ)) * q ^ n ≤
        32 * ((n : ℝ) ^ 2 * Real.exp (2 * (n : ℝ) ^ (3 / 4 : ℝ)) * q ^ n) := by
      calc
        _ ≤ (32 * (n : ℝ) ^ 2) * Real.exp ((d : ℝ) ^ (3 / 4 : ℝ)) * q ^ n := by
          gcongr
        _ ≤ (32 * (n : ℝ) ^ 2) * Real.exp (2 * (n : ℝ) ^ (3 / 4 : ℝ)) * q ^ n := by
          gcongr
        _ = _ := by ring
    exact hbound.trans_lt (by simpa only [n] using hsmall_d)
  have hqpow : 1 / q ^ n = (103 / 100 : ℝ) ^ n := by
    rw [one_div, ← inv_pow]
    congr 1
    dsimp [q]
    norm_num
  have hreal : Real.exp ((d : ℝ) ^ (3 / 4 : ℝ)) <
      (103 / 100 : ℝ) ^ n / (8 * ((n : ℝ) + 1) ^ 2) := by
    have hA' : Real.exp ((d : ℝ) ^ (3 / 4 : ℝ)) *
        (8 * ((n : ℝ) + 1) ^ 2) * q ^ n < 1 := by
      simpa only [mul_comm, mul_left_comm, mul_assoc] using hA
    have hB := (lt_div_iff₀ (pow_pos hq0 n)).2 hA'
    rw [hqpow] at hB
    exact (lt_div_iff₀ (by positivity)).2 hB
  have hvol := quarter_ball_volume_exp_lower hd
  change ENNReal.ofReal (Real.exp ((d : ℝ) ^ (3 / 4 : ℝ))) <
    volume (ball (0 : Space d) ((1 / 4 : ℝ) * Real.sqrt d))
  exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hreal).trans_le hvol

end Capacity
