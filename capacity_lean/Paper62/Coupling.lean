import Capacity.BrownianCleanerCoupling
import Capacity.GreedyPathLaw
import Capacity.SparseSetAvoidance928
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! The statement of Theorem 1.1 and the almost-sure consequence of (1.1)
on its joint law. `Paper62.TheoremOneOne` proves the statement for the Poisson walk. -/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Capacity.Paper62

/-- The maximal comparison at horizon `n` uses a single threshold for all its prefixes. -/
def maximalTail {d : ℕ} {law : Parameters.FreshLaw d}
    (w : BrownianCleanerCoupling law 0) (c C : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    w.μ (w.bad n (fun _ => C * unitVolumeRadius d * (n : ℝ) ^ (0.48 : ℝ))) ≤
      ENNReal.ofReal (C * Real.exp (-c * Real.log (2 * (n : ℝ)) ^ 2))

/-- The coefficient depends only on the dimension. One joint law
with the original walk marginal must serve all observation times. -/
def brownianCouplingTheorem : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀,
    ∃ σ : ℝ, 0 < σ ∧
      |d * σ ^ 2 / (unitVolumeRadius d ^ 2 * Real.Gamma (1 + 2 / (d : ℝ))) - 1| ≤
        C * Real.exp (-c * d) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (config : Ω → Configuration d),
        UnitPoissonCountLaw μ config →
        ∃ w : BrownianCleanerCoupling.{0} (poissonGreedyLaw μ config) 0,
          w.σ = σ ∧ maximalTail w c C

/-- The exceptions in (1.1) are summable for every strictly positive exponent. -/
theorem summable_logSquareTail {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ => Real.exp (-c * Real.log (2 * (n : ℝ)) ^ 2)) := by
  apply Summable.of_norm_bounded_eventually_nat
    (Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1))
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop (2 / c), eventually_ge_atTop 1] with n hn hn1
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn1
  have hpos : (0 : ℝ) < n := by linarith
  have h₁ := Real.log_nonneg hn'
  have h₂ : Real.log (n : ℝ) ≤ Real.log (2 * (n : ℝ)) :=
    Real.log_le_log hpos (by linarith)
  change 2 / c ≤ Real.log (n : ℝ) at hn
  have h₃ := (div_le_iff₀ hc).mp hn
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.rpow_def_of_pos hpos]
  apply Real.exp_le_exp.mpr
  calc
    -c * Real.log (2 * (n : ℝ)) ^ 2 ≤ -c * Real.log (n : ℝ) ^ 2 := by
      exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ h₁ h₂ 2) (neg_nonpos.mpr hc.le)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right h₃ h₁]

/-- Section 8, Borel–Cantelli, conditional only on (1.1) for the same coupling. -/
theorem ae_maximal_error_of_tail {d : ℕ} {law : Parameters.FreshLaw d}
    (w : BrownianCleanerCoupling law 0) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (h : maximalTail w c C) :
    ∀ᵐ ω ∂w.μ, ∀ᶠ n : ℕ in atTop, ∀ j ≤ n,
      dist (w.W ω j) (w.σ • w.B j ω) ≤ C * unitVolumeRadius d * (n : ℝ) ^ (0.48 : ℝ) := by
  let E (n : ℕ) := w.bad n (fun _ => C * unitVolumeRadius d * (n : ℝ) ^ (0.48 : ℝ))
  let := w.probability
  have hsum : Summable (fun n => w.μ.real (E n)) := by
    apply Summable.of_norm_bounded_eventually_nat ((summable_logSquareTail hc).mul_left C)
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    simpa only [Measure.real, ENNReal.toReal_ofReal (mul_nonneg hC (Real.exp_pos _).le)]
      using ENNReal.toReal_mono ENNReal.ofReal_ne_top (h n hn)
  have hf : (∑' n, w.μ (E n)) ≠ ∞ := by
    have := hsum.tsum_ofReal_ne_top
    simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] using this
  filter_upwards [ae_eventually_notMem hf] with ω hω
  filter_upwards [hω] with n hn
  intro j hj
  by_contra! hbad
  apply hn
  exact ⟨j, hj, by simpa using hbad⟩

end Capacity.Paper62
