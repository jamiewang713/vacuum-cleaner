import Capacity.AdaptedTrialBound
import Mathlib.MeasureTheory.Measure.WithDensity

/-! A maximal bound for products of nonnegative adapted factors. The
conditional integral premise is an abstract probability input here; the
marked exploration application discharges it from the Poisson model. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace Capacity

theorem lintegral_mul_le_of_setLIntegral_le {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {F : Ω → ℝ≥0∞} (hF : Measurable[m₀] F)
    (hbound : ∀ B, MeasurableSet[m] B → ∫⁻ ω in B, F ω ∂μ ≤ μ B)
    {Z : Ω → ℝ≥0∞} (hZ : Measurable[m] Z) :
    ∫⁻ ω, Z ω * F ω ∂μ ≤ ∫⁻ ω, Z ω ∂μ := by
  have hmeasure : (μ.withDensity F).trim hm ≤ μ.trim hm := by
    apply Measure.le_iff.mpr
    intro B hB
    rw [trim_measurableSet_eq hm hB, withDensity_apply _ (hm B hB),
      trim_measurableSet_eq hm hB]
    exact hbound B hB
  calc
    _ = ∫⁻ ω, Z ω ∂μ.withDensity F := by
      rw [lintegral_withDensity_eq_lintegral_mul μ hF (hZ.mono hm le_rfl)]
      simp only [Pi.mul_apply, mul_comm]
    _ = ∫⁻ ω, Z ω ∂(μ.withDensity F).trim hm := (lintegral_trim hm hZ).symm
    _ ≤ ∫⁻ ω, Z ω ∂μ.trim hm := lintegral_mono' hmeasure le_rfl
    _ = _ := lintegral_trim hm hZ

def factorProduct {Ω : Type*} (F : ℕ → Ω → ℝ≥0∞) : ℕ → Ω → ℝ≥0∞
  | 0, _ => 1
  | n + 1, ω => factorProduct F n ω * F n ω

def thresholdProduct {Ω : Type*} (F : ℕ → Ω → ℝ≥0∞) (c : ℝ≥0∞) : ℕ → Ω → ℝ≥0∞
  | 0, _ => 1
  | n + 1, ω => if c ≤ thresholdProduct F c n ω then thresholdProduct F c n ω
      else thresholdProduct F c n ω * F n ω

theorem measurable_factorProduct {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (f : Filtration ℕ m₀) (F : ℕ → Ω → ℝ≥0∞)
    (hF : ∀ n, Measurable[f (n + 1)] (F n)) (n : ℕ) :
    Measurable[f n] (factorProduct F n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact (ih.mono (f.mono (Nat.le_succ n)) le_rfl).mul (hF n)

theorem measurableSet_factorProduct_crossing {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (f : Filtration ℕ m₀) (F : ℕ → Ω → ℝ≥0∞)
    (hF : ∀ n, Measurable[f (n + 1)] (F n)) (c : ℝ≥0∞) :
    MeasurableSet {ω | ∃ n, c ≤ factorProduct F n ω} := by
  have heq : {ω | ∃ n, c ≤ factorProduct F n ω} =
      ⋃ n, {ω | c ≤ factorProduct F n ω} := by
    ext ω
    simp only [mem_iUnion, mem_ofPred_eq]
  rw [heq]
  exact MeasurableSet.iUnion (fun n => measurableSet_le measurable_const
    ((measurable_factorProduct f F hF n).mono (f.le n) le_rfl))

theorem measurable_thresholdProduct {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (f : Filtration ℕ m₀) (F : ℕ → Ω → ℝ≥0∞)
    (hF : ∀ n, Measurable[f (n + 1)] (F n)) (c : ℝ≥0∞) (n : ℕ) :
    Measurable[f n] (thresholdProduct F c n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    let : MeasurableSpace Ω := f (n + 1)
    have hm := ih.mono (f.mono (Nat.le_succ n)) le_rfl
    exact Measurable.ite (measurableSet_le measurable_const hm) hm (hm.mul (hF n))

theorem thresholdProduct_lintegral_le_mass {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) (f : Filtration ℕ m₀)
    (F : ℕ → Ω → ℝ≥0∞) (hF : ∀ n, Measurable[f (n + 1)] (F n))
    (hbound : ∀ n B, MeasurableSet[f n] B → ∫⁻ ω in B, F n ω ∂μ ≤ μ B)
    (c : ℝ≥0∞) (n : ℕ) : ∫⁻ ω, thresholdProduct F c n ω ∂μ ≤ μ univ := by
  induction n with
  | zero => simp [thresholdProduct]
  | succ n ih =>
    let Z := thresholdProduct F c n
    let A := {ω | c ≤ Z ω}
    have hZ : Measurable[f n] Z := measurable_thresholdProduct f F hF c n
    have hA : MeasurableSet[f n] A := measurableSet_le measurable_const hZ
    have hA₀ := f.le n A hA
    have hmF := (hF n).mono (f.le (n + 1)) le_rfl
    have hstep := lintegral_mul_le_of_setLIntegral_le μ (f.le n) hmF (hbound n)
      (hZ.indicator hA.compl)
    have he (ω : Ω) : thresholdProduct F c (n + 1) ω =
        A.indicator Z ω + Aᶜ.indicator Z ω * F n ω := by
      change (if c ≤ Z ω then Z ω else Z ω * F n ω) = _
      by_cases hω : c ≤ Z ω <;> simp [A, hω]
    calc
      _ = (∫⁻ ω, A.indicator Z ω ∂μ) + ∫⁻ ω, Aᶜ.indicator Z ω * F n ω ∂μ := by
        simp_rw [he]
        exact lintegral_add_left ((hZ.mono (f.le n) le_rfl).indicator hA₀) _
      _ ≤ (∫⁻ ω, A.indicator Z ω ∂μ) + ∫⁻ ω, Aᶜ.indicator Z ω ∂μ := add_le_add le_rfl hstep
      _ = ∫⁻ ω, Z ω ∂μ := by
        rw [← lintegral_add_left ((hZ.mono (f.le n) le_rfl).indicator hA₀)]
        apply lintegral_congr
        intro ω
        by_cases hω : ω ∈ A <;> simp [hω]
      _ ≤ μ univ := ih

theorem thresholdProduct_lintegral_le_one {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Filtration ℕ m₀)
    (F : ℕ → Ω → ℝ≥0∞) (hF : ∀ n, Measurable[f (n + 1)] (F n))
    (hbound : ∀ n B, MeasurableSet[f n] B → ∫⁻ ω in B, F n ω ∂μ ≤ μ B)
    (c : ℝ≥0∞) (n : ℕ) : ∫⁻ ω, thresholdProduct F c n ω ∂μ ≤ 1 := by
  simpa only [measure_univ] using thresholdProduct_lintegral_le_mass μ f F hF hbound c n

theorem thresholdProduct_eq_of_lt {Ω : Type*} (F : ℕ → Ω → ℝ≥0∞)
    (c : ℝ≥0∞) (n : ℕ) (ω : Ω) (h : thresholdProduct F c n ω < c) :
    thresholdProduct F c n ω = factorProduct F n ω := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn : ¬ c ≤ thresholdProduct F c n ω := by
      intro hn
      simp only [thresholdProduct, if_pos hn] at h
      exact (not_lt_of_ge hn) h
    simp only [thresholdProduct, if_neg hn, factorProduct]
    rw [ih (lt_of_not_ge hn)]

theorem thresholdProduct_ge_of_crossing {Ω : Type*} (F : ℕ → Ω → ℝ≥0∞)
    (c : ℝ≥0∞) (N : ℕ) (ω : Ω)
    (h : ∃ k ≤ N, c ≤ factorProduct F k ω) : c ≤ thresholdProduct F c N ω := by
  induction N with
  | zero =>
    obtain ⟨k, hk, hh⟩ := h
    have : k = 0 := by omega
    subst k
    exact hh
  | succ N ih =>
    obtain ⟨k, hk, hh⟩ := h
    by_cases hkN : k ≤ N
    · have hp := ih ⟨k, hkN, hh⟩
      simpa only [thresholdProduct, if_pos hp] using hp
    · have hk' : k = N + 1 := by omega
      subst k
      by_contra hn
      have he := thresholdProduct_eq_of_lt F c (N + 1) ω (lt_of_not_ge hn)
      exact hn (he.symm ▸ hh)

/-- Ville's bound, including all finite horizons in a single event. -/
theorem factorProduct_maximal_bound_mass {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) (f : Filtration ℕ m₀)
    (F : ℕ → Ω → ℝ≥0∞) (hF : ∀ n, Measurable[f (n + 1)] (F n))
    (hbound : ∀ n B, MeasurableSet[f n] B → ∫⁻ ω in B, F n ω ∂μ ≤ μ B)
    {c : ℝ≥0∞} (hc : c ≠ 0) (hct : c ≠ ∞) :
    μ {ω | ∃ n, c ≤ factorProduct F n ω} ≤ μ univ / c := by
  let A := fun N => {ω | ∃ k ≤ N, c ≤ factorProduct F k ω}
  have hmono : Monotone A := fun i j hij ω ⟨k, hk, hh⟩ => ⟨k, hk.trans hij, hh⟩
  have he : {ω | ∃ n, c ≤ factorProduct F n ω} = ⋃ N, A N := by
    ext ω
    simp only [A, mem_iUnion, mem_ofPred_eq]
    exact ⟨fun ⟨n, hn⟩ => ⟨n, n, le_rfl, hn⟩, fun ⟨_, k, _, hk⟩ => ⟨k, hk⟩⟩
  rw [he, hmono.measure_iUnion]
  apply iSup_le
  intro N
  calc
    μ (A N) ≤ μ {ω | c ≤ thresholdProduct F c N ω} :=
      measure_mono (fun ω hω => thresholdProduct_ge_of_crossing F c N ω hω)
    _ ≤ (∫⁻ ω, thresholdProduct F c N ω ∂μ) / c :=
      meas_ge_le_lintegral_div
        ((measurable_thresholdProduct f F hF c N).mono (f.le N) le_rfl).aemeasurable hc hct
    _ ≤ μ univ / c := by
      gcongr
      exact thresholdProduct_lintegral_le_mass μ f F hF hbound c N

/-- The probability-measure specialization of the mass-preserving bound. -/
theorem factorProduct_maximal_bound {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Filtration ℕ m₀)
    (F : ℕ → Ω → ℝ≥0∞) (hF : ∀ n, Measurable[f (n + 1)] (F n))
    (hbound : ∀ n B, MeasurableSet[f n] B → ∫⁻ ω in B, F n ω ∂μ ≤ μ B)
    {c : ℝ≥0∞} (hc : c ≠ 0) (hct : c ≠ ∞) :
    μ {ω | ∃ n, c ≤ factorProduct F n ω} ≤ 1 / c := by
  simpa only [measure_univ] using factorProduct_maximal_bound_mass μ f F hF hbound hc hct

/-- Ville's inequality on every event known initially. No conditioning on a
future entrance event or normalization of a subprobability law is needed. -/
theorem factorProduct_conditional_maximal_bound {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) (f : Filtration ℕ m₀)
    (F : ℕ → Ω → ℝ≥0∞) (hF : ∀ n, Measurable[f (n + 1)] (F n))
    (hbound : ∀ n C, MeasurableSet[f n] C → ∫⁻ ω in C, F n ω ∂μ ≤ μ C)
    {B : Set Ω} (hB : MeasurableSet[f 0] B)
    {c : ℝ≥0∞} (hc : c ≠ 0) (hct : c ≠ ∞) :
    μ (B ∩ {ω | ∃ n, c ≤ factorProduct F n ω}) ≤ μ B / c := by
  have hB₀ : MeasurableSet B := f.le 0 B hB
  have hr : ∀ n C, MeasurableSet[f n] C →
      ∫⁻ ω in C, F n ω ∂μ.restrict B ≤ (μ.restrict B) C := by
    intro n C hC
    rw [Measure.restrict_restrict (f.le n C hC), Measure.restrict_apply (f.le n C hC)]
    exact hbound n (C ∩ B) (hC.inter (f.mono (Nat.zero_le n) B hB))
  have h := factorProduct_maximal_bound_mass (μ.restrict B) f F hF hr hc hct
  rw [Measure.restrict_apply (measurableSet_factorProduct_crossing f F hF c),
    Measure.restrict_apply MeasurableSet.univ, univ_inter, inter_comm] at h
  exact h

end Capacity
