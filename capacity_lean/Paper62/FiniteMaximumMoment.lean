import Paper62.HilbertSumMoment
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Order.Lattice

/-! Passing from a fixed-time moment bound to the maximum on a finite slab. -/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace Capacity.Paper62

/-- The cost of a simultaneous maximum of a finite family in a real moment
of positive order. No independence between the observations is required. -/
theorem finite_maximum_Lp {Ω E ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (s : Finset ι) (hs : s.Nonempty) (F : ι → Ω → E) (hm : ∀ i ∈ s, Measurable (F i))
    {R p : ℝ} (hR : 0 ≤ R) (hp : 0 < p)
    (h : ∀ i ∈ s, eLpNorm (F i) (.ofReal p) μ ≤ .ofReal R) :
    eLpNorm (fun w => s.sup' hs (fun i => ‖F i w‖)) (.ofReal p) μ ≤
      .ofReal (R*(s.card : ℝ)^p⁻¹) := by
  let M (w : Ω) := s.sup' hs (fun i => ‖F i w‖)
  have hex (w : Ω) : ∃ i ∈ s, M w = ‖F i w‖ := Finset.exists_mem_eq_sup' hs _
  have hmeas : Measurable M := by
    have h' := Finset.measurable_sup' hs (f := fun i w => ‖F i w‖) (fun i hi => (hm i hi).norm)
    change Measurable (fun w => (s.sup' hs (fun i w => ‖F i w‖)) w) at h'
    simpa only [Finset.sup'_apply,M] using h'
  have hmem (i : ι) (hi : i ∈ s) : MemLp (F i) (.ofReal p) μ :=
    ⟨(hm i hi).aestronglyMeasurable,(h i hi).trans_lt ENNReal.ofReal_lt_top⟩
  have hM : MemLp M (.ofReal p) μ := by
    apply (memLp_finsetSum s (fun i hi => (hmem i hi).norm)).mono' hmeas.aestronglyMeasurable
    filter_upwards with w
    obtain ⟨i,hi,he⟩ := hex w
    rw [he,Real.norm_of_nonneg (norm_nonneg _)]
    exact Finset.single_le_sum (fun j _ => norm_nonneg (F j w)) hi
  have hint (i : ι) (hi : i ∈ s) := integrable_moment hp (hmem i hi)
  have hsum := integral_mono (integrable_moment hp hM) (integrable_finsetSum s hint) (fun w => by
    obtain ⟨i,hi,he⟩ := hex w
    rw [he,Real.norm_of_nonneg (norm_nonneg _)]
    exact Finset.single_le_sum (fun j _ => Real.rpow_nonneg (norm_nonneg (F j w)) p) hi)
  rw [← lpNorm_pow_eq_moment hp hM.1] at hsum
  change _ ≤ ∫ w, ∑ i ∈ s, ‖F i w‖^p ∂μ at hsum
  rw [integral_finsetSum s hint] at hsum
  have hi (i : ι) (hi : i ∈ s) : (∫ w, ‖F i w‖^p ∂μ) ≤ R^p := by
    rw [← lpNorm_pow_eq_moment hp (hmem i hi).1]
    apply Real.rpow_le_rpow lpNorm_nonneg _ hp.le
    rw [← toReal_eLpNorm (hmem i hi).1]
    simpa [hR] using ENNReal.toReal_mono ENNReal.ofReal_ne_top (h i hi)
  have htot : lpNorm M (.ofReal p) μ ^ p ≤ s.card*R^p := by
    simpa using hsum.trans (Finset.sum_le_sum hi)
  change eLpNorm M _ _ ≤ _
  rw [← ofReal_lpNorm hM]
  apply ENNReal.ofReal_le_ofReal
  apply (Real.rpow_le_rpow_iff lpNorm_nonneg (mul_nonneg hR (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hp).mp
  rwa [Real.mul_rpow hR (by positivity),← Real.rpow_mul (Nat.cast_nonneg _),
    inv_mul_cancel₀ hp.ne',Real.rpow_one,mul_comm]

/-- In the slab range of Section 2.3, a maximum over at most twice its
length costs a factor of at most two. -/
theorem finite_maximum_factor {m n : ℕ} (hm : 1 ≤ m) (hn : n ≤ 2*m) {p : ℝ}
    (hp : 0 < p) (hlog : 2*Real.log (2*m) ≤ p) : (n : ℝ)^p⁻¹ ≤ 2 := by
  have hm₀ : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have h := Real.rpow_le_rpow (Nat.cast_nonneg n) (show (n : ℝ) ≤ 2*m by exact_mod_cast hn) (inv_nonneg.mpr hp.le)
  apply h.trans
  rw [Real.rpow_def_of_pos (by positivity)]
  have hh : Real.log (2*m)*p⁻¹ ≤ 1/2 := by
    rw [← div_eq_mul_inv,div_le_iff₀ hp]
    linarith only [hlog]
  apply (Real.exp_le_exp.mpr hh).trans
  apply (Real.le_log_iff_exp_le (by norm_num : 0 < (2 : ℝ))).mp
  linarith only [Real.log_two_gt_d9]

end Capacity.Paper62
