import Capacity.BrownianMartingale
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

/-! Standard Brownian motion in finitely many coordinates. The predicate
below records its Gaussian finite-dimensional distributions, zero mean,
identity spatial covariance, and path continuity. Independence is derived
from these defining Gaussian data, never inserted as an extra field.
No theorem in this file asserts a coupling with the cleaner model. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace Capacity

variable {ι Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- The coordinate description of standard vector Brownian motion. -/
structure IsBrownianFamily [DecidableEq ι] (B : ι → ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) : Prop where
  gaussian : IsGaussianProcess (fun q : ι × ℝ≥0 ↦ B q.1 q.2) P
  mean : ∀ i t, (∫ ω, B i t ω ∂P) = 0
  covariance : ∀ i j s t, cov[B i s, B j t; P] = if i = j then (min s t : ℝ≥0) else 0
  cont : ∀ i, ∀ᵐ ω ∂P, Continuous (fun s ↦ B i s ω)

variable [DecidableEq ι] {B : ι → ℝ≥0 → Ω → ℝ}

/-- Each coordinate is the existing Mathlib real Brownian motion. -/
theorem IsBrownianFamily.coordinate (hB : IsBrownianFamily B P) (i : ι) :
    IsBrownianReal (B i) P where
  toIsPreBrownianReal := (hB.gaussian.comp_right (fun s ↦ (i, s))).isPreBrownianReal_of_covariance
    (hB.mean i) (fun s t hst ↦ by simpa [min_eq_left hst] using hB.covariance i i s t)
  cont := hB.cont i

/-- Entire coordinate paths, not just their single-time values, are independent. -/
theorem IsBrownianFamily.independent_coordinates (hB : IsBrownianFamily B P) :
    iIndepFun (fun i ω s ↦ B i s ω) P := by
  have hg := hB.gaussian.comp_right (fun q : (i : ι) × ℝ≥0 ↦ (q.1, q.2))
  exact hg.iIndepFun_of_covariance_eq_zero
    (fun i s ↦ (hB.coordinate i).toIsPreBrownianReal.aemeasurable s)
    (fun i j hij s t ↦ by simpa [hij] using hB.covariance i j s t)

/-- Selecting distinct coordinates preserves the standard Brownian law. -/
theorem IsBrownianFamily.reindex {κ : Type*} [DecidableEq κ]
    (hB : IsBrownianFamily B P) (f : κ → ι) (hf : Function.Injective f) :
    IsBrownianFamily (fun j s ↦ B (f j) s) P where
  gaussian := hB.gaussian.comp_right (fun q : κ × ℝ≥0 ↦ (f q.1, q.2))
  mean j s := hB.mean (f j) s
  covariance i j s t := by simpa only [hf.eq_iff] using hB.covariance (f i) (f j) s t
  cont j := hB.cont (f j)

/-- One scalar coordinate is independent of the entire complementary
vector path. This is the independence used in the radial decomposition. -/
theorem IsBrownianFamily.indep_coordinate_complement
    (hB : IsBrownianFamily B P) (i₀ : ι) :
    IndepFun (fun ω s ↦ B i₀ s ω)
      (fun ω (q : {j : ι // j ≠ i₀} × ℝ≥0) ↦ B q.1 q.2 ω) P := by
  let f : ℝ≥0 ⊕ ({j : ι // j ≠ i₀} × ℝ≥0) → ι × ℝ≥0 :=
    Sum.elim (fun s ↦ (i₀, s)) (fun q ↦ (q.1, q.2))
  have hg : IsGaussianProcess (Sum.elim (B i₀)
      (fun q : {j : ι // j ≠ i₀} × ℝ≥0 ↦ B q.1 q.2)) P := by
    have hh := hB.gaussian.comp_right f
    have he : ((fun q : ι × ℝ≥0 ↦ B q.1 q.2) ∘ f) =
        Sum.elim (B i₀) (fun q : {j : ι // j ≠ i₀} × ℝ≥0 ↦ B q.1 q.2) := by
      funext q
      cases q <;> rfl
    rw [he] at hh
    exact hh
  apply hg.indepFun_of_covariance_eq_zero
    (fun s ↦ (hB.coordinate i₀).toIsPreBrownianReal.aemeasurable s)
    (fun q ↦ (hB.coordinate q.1).toIsPreBrownianReal.aemeasurable q.2)
  intro s q
  simpa [Ne.symm q.1.2] using hB.covariance i₀ q.1 s q.2

/-- The joint observations in all coordinates through a deterministic time. -/
@[instance_reducible]
def brownianFamilyPast (B : ι → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (q : ι × Iic t) ↦ B q.1 q.2 ω) inferInstance

omit mΩ [DecidableEq ι] in
theorem brownianFamilyPast_eval {s t : ℝ≥0} (hst : s ≤ t) (i : ι) :
    @Measurable Ω ℝ (brownianFamilyPast B t) _ (B i s) :=
  (measurable_pi_apply (i, (⟨s, hst⟩ : Iic t))).comp
    (comap_measurable (fun ω (q : ι × Iic t) ↦ B q.1 q.2 ω))

omit [DecidableEq ι] in
theorem brownianFamilyPast_le (hBm : ∀ i t, Measurable (B i t)) (t : ℝ≥0) :
    brownianFamilyPast B t ≤ mΩ := by
  have h : Measurable (fun ω (q : ι × Iic t) ↦ B q.1 q.2 ω) :=
    measurable_pi_lambda _ fun q ↦ hBm q.1 q.2
  exact h.comap_le

omit mΩ [DecidableEq ι] in
theorem brownianFamilyPast_mono {s t : ℝ≥0} (hst : s ≤ t) :
    brownianFamilyPast B s ≤ brownianFamilyPast B t := by
  let : MeasurableSpace Ω := brownianFamilyPast B t
  have h : @Measurable Ω (ι × Iic s → ℝ) (brownianFamilyPast B t) _
      (fun ω q ↦ B q.1 q.2 ω) :=
    measurable_pi_lambda _ fun q ↦ brownianFamilyPast_eval (q.2.2.trans hst) q.1
  exact h.comap_le

def brownianFamilyFiltration (hBm : ∀ i t, Measurable (B i t)) :
    Filtration ℝ≥0 mΩ where
  seq := brownianFamilyPast B
  mono' := fun _ _ h ↦ brownianFamilyPast_mono h
  le' := brownianFamilyPast_le hBm

/-- The whole fresh vector future is independent of the entire vector prefix.
The joint Gaussianity and vanishing cross-covariances are proved explicitly. -/
theorem IsBrownianFamily.indep_future_past (hB : IsBrownianFamily B P) (t₀ : ℝ≥0) :
    IndepFun (fun ω (q : ι × ℝ≥0) ↦ B q.1 (t₀ + q.2) ω - B q.1 t₀ ω)
      (fun ω (q : ι × Iic t₀) ↦ B q.1 q.2 ω) P := by
  classical
  let X : (ι × ℝ≥0) → Ω → ℝ := fun q ω ↦ B q.1 (t₀ + q.2) ω - B q.1 t₀ ω
  let Y : (ι × Iic t₀) → Ω → ℝ := fun q ω ↦ B q.1 q.2 ω
  have hg : IsGaussianProcess (Sum.elim X Y) P := by
    apply hB.gaussian.of_isGaussianProcess
    intro q
    cases q with
    | inl q =>
      refine ⟨{(q.1, t₀ + q.2), (q.1, t₀)},
        { toFun z := z ⟨(q.1, t₀ + q.2), by simp⟩ - z ⟨(q.1, t₀), by simp⟩
          map_add' z w := by simp; ring
          map_smul' c z := by simp; ring }, ?_⟩
      intro ω
      rfl
    | inr q =>
      refine ⟨{(q.1, (q.2 : ℝ≥0))},
        { toFun z := z ⟨(q.1, q.2), by simp⟩
          map_add' z w := rfl
          map_smul' c z := rfl }, ?_⟩
      intro ω
      rfl
  apply hg.indepFun_of_covariance_eq_zero
    (fun q ↦ ((hB.coordinate q.1).toIsPreBrownianReal.aemeasurable _).sub
      ((hB.coordinate q.1).toIsPreBrownianReal.aemeasurable _))
    (fun q ↦ (hB.coordinate q.1).toIsPreBrownianReal.aemeasurable _)
  intro q r
  have : IsProbabilityMeasure P := hB.gaussian.isProbabilityMeasure
  change cov[fun ω ↦ B q.1 (t₀ + q.2) ω - B q.1 t₀ ω, B r.1 r.2; P] = 0
  rw [covariance_fun_sub_left
    (hB.gaussian.hasGaussianLaw_eval (q.1, t₀ + q.2)).memLp_two
    (hB.gaussian.hasGaussianLaw_eval (q.1, t₀)).memLp_two
    (hB.gaussian.hasGaussianLaw_eval (r.1, r.2)).memLp_two,
    hB.covariance, hB.covariance]
  have hrt : (r.2 : ℝ≥0) ≤ t₀ + q.2 := r.2.2.trans (le_add_of_nonneg_right zero_le)
  have hr : (r.2 : ℝ≥0) ≤ t₀ := r.2.2
  simp [min_eq_right hrt, min_eq_right hr]

/-- Indistinguishable coordinate versions preserve the joint Brownian law. -/
theorem IsBrownianFamily.congr (hB : IsBrownianFamily B P)
    {C : ι → ℝ≥0 → Ω → ℝ} (heq : ∀ i, ∀ᵐ ω ∂P, ∀ s, C i s ω = B i s ω) :
    IsBrownianFamily C P where
  gaussian := hB.gaussian.congr (fun q ↦ (heq q.1).mono fun ω hω ↦ (hω q.2).symm)
  mean i t := (integral_congr_ae ((heq i).mono fun ω hω ↦ hω t)).trans (hB.mean i t)
  covariance i j s t := by
    have hi := (heq i).mono fun ω hω ↦ hω s
    have hj := (heq j).mono fun ω hω ↦ hω t
    rw [← hB.covariance i j s t]
    simp only [ProbabilityTheory.covariance, integral_congr_ae hi, integral_congr_ae hj]
    apply integral_congr_ae
    filter_upwards [hi, hj] with ω hω hω'
    rw [hω, hω']
  cont i := by
    filter_upwards [heq i, hB.cont i] with ω he hc
    have hfun : (fun s ↦ C i s ω) = (fun s ↦ B i s ω) := funext he
    rwa [hfun]

/-- The finite family admits an indistinguishable, coordinate-measurable
version continuous on every path. This is a derived regularity reduction. -/
theorem brownian_family_continuous_version [Fintype ι]
    (hB : IsBrownianFamily B P) (hBm : ∀ i s, Measurable (B i s)) :
    ∃ C : ι → ℝ≥0 → Ω → ℝ, IsBrownianFamily C P ∧
      (∀ i s, Measurable (C i s)) ∧ (∀ i ω, Continuous (fun s ↦ C i s ω)) ∧
      ∀ᵐ ω ∂P, ∀ i s, C i s ω = B i s ω := by
  choose C hC hCm hCc heq using fun i ↦ brownian_continuous_version (hB.coordinate i) (hBm i)
  exact ⟨C, hB.congr heq, hCm, hCc, ae_all_iff.mpr heq⟩

end Capacity
