import Capacity.BrownianExitMoments

/-! A continuous-time Brownian maximal bound for the short blocks in the
strip continuation argument. The bound is derived from the already proved
bounded stopping moments. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal

namespace Capacity

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The event that a path reaches absolute distance `a` by time `T`. -/
def brownianMaxEvent (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (a : ℝ) : Set Ω :=
  {ω | ∃ t ∈ Icc 0 T, a ≤ |B t ω|}

theorem brownianMaxEvent_measurable
    (hcont : ∀ ω, Continuous (fun t ↦ B t ω))
    (T : ℝ≥0) (hBm : ∀ t ≤ T, Measurable (B t)) (a : ℝ) :
    MeasurableSet (brownianMaxEvent B T a) := by
  let : Nonempty (Icc (0 : ℝ≥0) T) := ⟨⟨0, le_rfl, zero_le⟩⟩
  have h := measurable_exists_ge_compact (K := Icc (0 : ℝ≥0) T)
    (fun t ω ↦ |B t ω|)
    (fun ω ↦ ((hcont ω).comp continuous_subtype_val).abs)
    (fun t ↦ (hBm t t.property.2).abs) a
  simpa only [brownianMaxEvent, Subtype.exists, exists_prop] using h

/-- Brownian motion reaches distance `a>0` before `T` with probability at
most `T/a^2`. This includes a first hit exactly at the terminal time. -/
theorem brownian_maximal_bound
    (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (hcont : ∀ ω, Continuous (fun t ↦ B t ω))
    (T : ℝ≥0) {a : ℝ} (ha : 0 < a) :
    P.real (brownianMaxEvent B T a) ≤ (T : ℝ) / a ^ 2 := by
  have : IsProbabilityMeasure P := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  let τ := brownianIntervalExit B a (2 * a) T
  let A := brownianMaxEvent B T a
  have hA : MeasurableSet A := brownianMaxEvent_measurable hcont T (fun t _ ↦ hBm t) a
  have hτ : IsStoppingTime (brownianFiltration hBm)
      (fun ω ↦ (τ ω : WithTop ℝ≥0)) := by
    intro t
    change MeasurableSet[brownianPast B t]
      {ω | (brownianIntervalExit B a (2 * a) T ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)}
    simpa only [WithTop.coe_le_coe] using brownianIntervalExit_stopping hcont a (2 * a) T t
  obtain ⟨hτi, _, hsqi, _, hsq⟩ := brownian_bounded_stopping_moments hB hBm τ hτ
    ⌈T⌉₊ (fun ω ↦ (brownianIntervalExit_le a (2 * a) T ω).trans (Nat.le_ceil T))
  have hAi : Integrable (A.indicator (fun _ : Ω ↦ a ^ 2)) P :=
    (integrable_const _).indicator hA
  have hpoint : ∀ᵐ ω ∂P, A.indicator (fun _ ↦ a ^ 2) ω ≤ (B (τ ω) ω) ^ 2 := by
    filter_upwards [hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hzero
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem hω]
      have hstart : a + B 0 ω ∈ Ioo 0 (2 * a) := by
        rw [hzero, add_zero]
        exact ⟨ha, by linarith⟩
      by_cases hlt : τ ω < T
      · obtain hl | hr := brownianIntervalExit_terminal_boundary hcont a (2 * a) T ω hstart hlt
        · change a + B (τ ω) ω = 0 at hl
          nlinarith [sq_nonneg (B (τ ω) ω + a)]
        · change a + B (τ ω) ω = 2 * a at hr
          nlinarith [sq_nonneg (B (τ ω) ω - a)]
      · have heq : τ ω = T := le_antisymm (brownianIntervalExit_le a (2 * a) T ω)
          (le_of_not_gt hlt)
        obtain ⟨s, hs, hsa⟩ := hω
        have hout : a + B s ω ∉ Ioo 0 (2 * a) := by
          intro hin
          have habs : |B s ω| < a := abs_lt.mpr ⟨by linarith [hin.1], by linarith [hin.2]⟩
          exact (not_lt_of_ge hsa) habs
        have hle : τ ω ≤ s := hittingBtwn_le_of_mem hs.1 hs.2 hout
        have hsT : s = T := le_antisymm hs.2 (heq ▸ hle)
        rw [hsT] at hsa
        rw [heq]
        nlinarith [sq_abs (B T ω)]
    · rw [indicator_of_notMem hω]
      exact sq_nonneg _
  have hi := integral_mono_ae hAi hsqi hpoint
  rw [integral_indicator_const _ hA, smul_eq_mul, hsq] at hi
  have ht : (∫ ω, (τ ω : ℝ) ∂P) ≤ (T : ℝ) := by
    calc
      _ ≤ ∫ _ : Ω, (T : ℝ) ∂P := integral_mono hτi (integrable_const _)
        (fun ω ↦ by exact_mod_cast brownianIntervalExit_le (B := B) a (2 * a) T ω)
      _ = _ := by simp
  exact (le_div_iff₀ (sq_pos_of_pos ha)).mpr (hi.trans ht)

/-- The same maximal bound for the original almost-surely continuous
Brownian version, with no pathwise regularity assumption. -/
theorem brownian_maximal_bound_ae
    (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (T : ℝ≥0) {a : ℝ} (ha : 0 < a) :
    P.real (brownianMaxEvent B T a) ≤ (T : ℝ) / a ^ 2 := by
  obtain ⟨C, hC, hCm, hCc, heq⟩ := brownian_continuous_version hB hBm
  have hevents : brownianMaxEvent C T a =ᵐ[P] brownianMaxEvent B T a := by
    filter_upwards [heq] with ω hω
    change (∃ t ∈ Icc 0 T, a ≤ |C t ω|) = (∃ t ∈ Icc 0 T, a ≤ |B t ω|)
    simp only [hω]
  rw [← measureReal_congr hevents]
  exact brownian_maximal_bound hC hCm hCc T ha

end Capacity
