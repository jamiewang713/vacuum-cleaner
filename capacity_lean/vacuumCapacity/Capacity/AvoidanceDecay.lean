import Capacity.NonHeavyAvoidance
import Capacity.KernelCrowdingBound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The corrected non-heavy avoidance error tends to zero for each fixed d >= 5.
Constants here are explicit and dimension-dependent. No uniform-in-d smallness is claimed.
-/

noncomputable section

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology

namespace Capacity

def avoidanceScaleExponent (d : ℕ) : ℝ :=
  2 - (d : ℝ) / 2 + 2 / (100 * (d : ℝ)) + 2 / 25

def avoidanceScaleConstant (d : ℕ) : ℝ :=
  thickeningKernelConstant d * (8 : ℝ) ^ ((d : ℝ) / 2) *
    (1 / 4 : ℝ) ^ (1 - avoidanceExponent d) / (avoidanceExponent d - 1)

theorem avoidanceScaleExponent_neg {d : ℕ} (hd : 5 ≤ d) :
    avoidanceScaleExponent d < 0 := by
  have hd5 : (5 : ℝ) ≤ d := by exact_mod_cast hd
  have hsmall : 2 / (100 * (d : ℝ)) ≤ (1 / 250 : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < 100 * (d : ℝ))).2
    linarith
  unfold avoidanceScaleExponent
  linarith

theorem thickened_mass_times_tail_le {d N : ℕ} (hd : 3 < d)
    {r : ℝ} (hr : 0 < r) (hN : r ^ 2 / 4 ≤ (N : ℝ)) :
    thickeningKernelConstant d * (8 * r) ^ ((d : ℝ) / 2) *
      ((N : ℝ) ^ (1 - avoidanceExponent d) / (avoidanceExponent d - 1)) ≤
        avoidanceScaleConstant d * r ^ avoidanceScaleExponent d := by
  have hβ := avoidanceExponent_gt_one hd
  have hNpow : (N : ℝ) ^ (1 - avoidanceExponent d) ≤
      (r ^ 2 / 4) ^ (1 - avoidanceExponent d) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hN (by linarith)
  have hfactor : 0 ≤ thickeningKernelConstant d * (8 * r) ^ ((d : ℝ) / 2) := by
    unfold thickeningKernelConstant
    positivity
  calc
    _ ≤ thickeningKernelConstant d * (8 * r) ^ ((d : ℝ) / 2) *
        ((r ^ 2 / 4) ^ (1 - avoidanceExponent d) / (avoidanceExponent d - 1)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hNpow (by linarith)) hfactor
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) hr.le,
        show r ^ 2 / 4 = (1 / 4 : ℝ) * r ^ 2 by ring,
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 4) (sq_nonneg r),
        ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
      have hexp : avoidanceScaleExponent d = (d : ℝ) / 2 + 2 * (1 - avoidanceExponent d) := by
        unfold avoidanceScaleExponent avoidanceExponent
        ring
      rw [hexp, Real.rpow_add hr]
      unfold avoidanceScaleConstant
      ring_nf

theorem avoidance_error_tendsto_zero {d : ℕ} (hd : 5 ≤ d) (C : ℝ) :
    Tendsto (fun r : ℝ => C * avoidanceScaleConstant d * r ^ avoidanceScaleExponent d)
      atTop (𝓝 0) := by
  have h := tendsto_rpow_neg_atTop (neg_pos.mpr (avoidanceScaleExponent_neg hd))
  simpa only [neg_neg, mul_zero] using h.const_mul (C * avoidanceScaleConstant d)

namespace Parameters

def lateClearanceFailure {d : ℕ} (p : Parameters d) (A : Set (Space d)) : Set (Path d) :=
  {v | ∃ n : ℕ, p.r ^ 2 / 2 ≤ (n : ℝ) ∧ (n : ℝ) < p.T ∧
    v n ∈ cthickening ((n : ℝ) ^ (4 * p.xi)) A}

theorem lateClearanceFailure_measurable {d : ℕ} (p : Parameters d) (A : Set (Space d)) :
    MeasurableSet (p.lateClearanceFailure A) := by
  classical
  have heq : p.lateClearanceFailure A = ⋃ n : ℕ,
      if p.r ^ 2 / 2 ≤ (n : ℝ) ∧ (n : ℝ) < p.T then
        (fun v : Path d => v n) ⁻¹' cthickening ((n : ℝ) ^ (4 * p.xi)) A else ∅ := by
    ext v
    simp only [lateClearanceFailure, mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨n, hlo, hhi, hmem⟩
      refine ⟨n, ?_⟩
      rw [if_pos (show p.r ^ 2 / 2 ≤ (n : ℝ) ∧ (n : ℝ) < p.T from ⟨hlo, hhi⟩)]
      exact hmem
    · rintro ⟨n, hn⟩
      split_ifs at hn with htime
      · exact ⟨n, htime.1, htime.2, hn⟩
      · exact False.elim hn
  rw [heq]
  apply MeasurableSet.iUnion
  intro n
  split_ifs
  · exact isClosed_cthickening.measurableSet.preimage (measurable_pi_apply n)
  · exact MeasurableSet.empty

theorem late_nonheavy_clearance_failure_decay {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) {law : FreshLaw d} {C : ℝ} (hH1 : H1 law p.T C)
    (u : Space d) [IsProbabilityMeasure (law u)] {A : Set (Space d)}
    (hA : A ⊆ p.enlargedBall)
    (hn : ¬ HeavyIn (inductionHeavyThreshold d) A p.x (4 * p.r))
    {N M : ℕ} (hN : 0 < N) (hNr : p.r ^ 2 / 4 ≤ (N : ℝ))
    (hT : ((N + M : ℕ) : ℝ) < p.T) :
    law u {v | ∃ i ∈ Finset.range M,
      v (i + N + 1) ∈ cthickening (((i + N + 1 : ℕ) : ℝ) ^ (4 * p.xi)) A} ≤
      ENNReal.ofReal C * ENNReal.ofReal
        (avoidanceScaleConstant d * p.r ^ avoidanceScaleExponent d) := by
  have hr : 0 < p.r := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
    (p.admissible_scale_bounds hp).1
  have hD : 0 ≤ thickeningKernelConstant d := by unfold thickeningKernelConstant; positivity
  have hmass : 0 ≤ (8 * p.r) ^ ((d : ℝ) / 2) := by positivity
  calc
    _ ≤ ENNReal.ofReal (thickeningKernelConstant d) * ENNReal.ofReal C *
        ENNReal.ofReal ((8 * p.r) ^ ((d : ℝ) / 2)) *
          ENNReal.ofReal ((N : ℝ) ^ (1 - avoidanceExponent d) / (avoidanceExponent d - 1)) :=
      p.late_nonheavy_clearance_failure_le hp hH1 u hA hn hN hT
    _ = ENNReal.ofReal C * ENNReal.ofReal
        (thickeningKernelConstant d * (8 * p.r) ^ ((d : ℝ) / 2) *
          ((N : ℝ) ^ (1 - avoidanceExponent d) / (avoidanceExponent d - 1))) := by
      rw [ENNReal.ofReal_mul (mul_nonneg hD hmass), ENNReal.ofReal_mul hD]
      ring
    _ ≤ _ := mul_le_mul_right (ENNReal.ofReal_le_ofReal
      (thickened_mass_times_tail_le hp.1 hr hNr)) (ENNReal.ofReal C)

/-- Quantitative Lemma 9 on its original integer time window, with the enlargement cost.
Together with `avoidance_error_tendsto_zero`, this gives the claimed fixed-d o_r(1) for d >= 5. -/
theorem nonheavy_avoidance_bound {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) {law : FreshLaw d} {C : ℝ} (hH1 : H1 law p.T C)
    (u : Space d) [IsProbabilityMeasure (law u)] {A : Set (Space d)}
    (hA : A ⊆ p.enlargedBall)
    (hn : ¬ HeavyIn (inductionHeavyThreshold d) A p.x (4 * p.r)) :
    law u (p.lateClearanceFailure A) ≤ ENNReal.ofReal C * ENNReal.ofReal
      (avoidanceScaleConstant d * p.r ^ avoidanceScaleExponent d) := by
  let N : ℕ := ⌈p.r ^ 2 / 4⌉₊
  let H : ℕ := ⌈p.T⌉₊ - 1
  let M : ℕ := H - N
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hp.1
  have hr2 : 2 ≤ p.r := by
    have h := Real.add_one_le_exp ((d : ℝ) ^ 2)
    nlinarith [hp.2.2.1]
  have hrpos : 0 < p.r := by linarith
  have hN : 0 < N := Nat.ceil_pos.mpr (by positivity)
  have hNr : p.r ^ 2 / 4 ≤ (N : ℝ) := Nat.le_ceil _
  have hNlate : (N : ℝ) < p.r ^ 2 / 2 := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ p.r ^ 2 / 4 by positivity)
    change (⌈p.r ^ 2 / 4⌉₊ : ℝ) < _
    nlinarith
  have hNceil : N < ⌈p.T⌉₊ := Nat.lt_ceil.mpr (hNlate.trans (p.r_sq_half_lt_T hp))
  have hNH : N ≤ H := by dsimp [H]; omega
  have hNM : N + M = H := Nat.add_sub_of_le hNH
  have hceilpos : 1 ≤ ⌈p.T⌉₊ := by omega
  have hHT : (H : ℝ) < p.T := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ p.T from (Real.exp_pos _).trans hp.2.1 |>.le)
    dsimp [H]
    rw [Nat.cast_sub hceilpos, Nat.cast_one]
    linarith
  have hT : ((N + M : ℕ) : ℝ) < p.T := by simpa only [hNM] using hHT
  have hsub : p.lateClearanceFailure A ⊆ {v | ∃ i ∈ Finset.range M,
      v (i + N + 1) ∈ cthickening (((i + N + 1 : ℕ) : ℝ) ^ (4 * p.xi)) A} := by
    intro v hv
    obtain ⟨n, hnlate, hnT, hnA⟩ := hv
    have hNn : N < n := by exact_mod_cast hNlate.trans_le hnlate
    have hnceil : n < ⌈p.T⌉₊ := Nat.lt_ceil.mpr hnT
    have hnH : n ≤ H := by dsimp [H]; omega
    refine ⟨n - N - 1, Finset.mem_range.mpr ?_, ?_⟩
    · dsimp [M]
      omega
    · simpa only [show n - N - 1 + N + 1 = n by omega] using hnA
  exact (measure_mono hsub).trans
    (p.late_nonheavy_clearance_failure_decay hp hH1 u hA hn hN hNr hT)

theorem nonheavy_avoidance_probability {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) {law : FreshLaw d} {C : ℝ} (hH1 : H1 law p.T C)
    (u : Space d) [IsProbabilityMeasure (law u)] {A : Set (Space d)}
    (hA : A ⊆ p.enlargedBall)
    (hn : ¬ HeavyIn (inductionHeavyThreshold d) A p.x (4 * p.r)) :
    1 - ENNReal.ofReal C * ENNReal.ofReal
      (avoidanceScaleConstant d * p.r ^ avoidanceScaleExponent d) ≤
    law u {v | ∀ n : ℕ, p.r ^ 2 / 2 ≤ (n : ℝ) → (n : ℝ) < p.T →
      ENNReal.ofReal ((n : ℝ) ^ (4 * p.xi)) < infEDist (v n) A} := by
  have heq : {v : Path d | ∀ n : ℕ, p.r ^ 2 / 2 ≤ (n : ℝ) → (n : ℝ) < p.T →
      ENNReal.ofReal ((n : ℝ) ^ (4 * p.xi)) < infEDist (v n) A} =
      (p.lateClearanceFailure A)ᶜ := by
    ext v
    simp [lateClearanceFailure, mem_cthickening_iff]
  rw [heq, prob_compl_eq_one_sub (p.lateClearanceFailure_measurable A)]
  exact tsub_le_tsub_left (p.nonheavy_avoidance_bound hp hH1 u hA hn) 1

end Parameters
end Capacity
