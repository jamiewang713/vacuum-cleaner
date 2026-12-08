import Capacity.BrownianRadialProbability
import Capacity.BrownianRotation

/-! The dimension-uniform Brownian radial block estimate at every initial
point in the prescribed annulus. The coordinate alignment is constructed
by reflection and its effect on the Brownian law is proved. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace Capacity

/-- The continuous-time protected radial block for the actual vector path. -/
def brownianRadialEvent {ι Ω : Type*} [Fintype ι]
    (V : ℝ≥0 → Ω → EuclideanSpace ℝ ι) (z : EuclideanSpace ℝ ι)
    (σ L δ h : ℝ) (T : ℝ≥0) : Set Ω :=
  {ω | (∀ s ∈ Icc 0 T, ‖z + σ • V s ω‖ < L - δ / 4) ∧
    ‖z + σ • V T ω‖ < L - 2 * h}

universe u v

/-- For any fixed positive loss exponent and compact normalized time range,
the Brownian radial block has probability c*(delta/h)^(1+eta), uniformly in
dimension above D, variance, scales, and the initial direction.
Only the usual Gaussian Brownian data and coordinate-free path measurability
are stochastic hypotheses. This is not yet the cleaner entrance theorem. -/
theorem brownian_radial_entrance_lower {η : ℝ} (hη : 0 < η)
    {lo hi : ℝ≥0} (hlo : 0 < lo) (hlohi : lo ≤ hi) :
    ∃ D c : ℝ, 9 ≤ D ∧ 0 < c ∧
      ∀ {ι : Type u} {Ω : Type v} [Fintype ι] [DecidableEq ι]
        [MeasurableSpace Ω] {P : Measure Ω} {V : ℝ≥0 → Ω → EuclideanSpace ℝ ι},
      IsGaussianProcess V P → (∀ t, (∫ ω, V t ω ∂P) = 0) →
      (∀ i j s t, cov[fun ω ↦ V s ω i, fun ω ↦ V t ω j; P] =
        if i = j then (min s t : ℝ≥0) else 0) →
      (∀ᵐ ω ∂P, Continuous (fun t ↦ V t ω)) → (∀ t, Measurable (V t)) →
      ∀ (z : EuclideanSpace ℝ ι) {σ L δ h : ℝ}, 0 < σ → 0 < L → 0 < δ → 0 < h →
        δ ≤ h → D ≤ Fintype.card ι → (Fintype.card ι : ℝ) * h ≤ L →
        L / 2 ≤ ‖z‖ → ‖z‖ ≤ L - δ → ∀ {T : ℝ≥0},
        (lo : ℝ) * h ^ 2 / σ ^ 2 ≤ T → (T : ℝ) ≤ hi * h ^ 2 / σ ^ 2 →
        c * (δ / h) ^ (1 + η) ≤ P.real (brownianRadialEvent V z σ L δ h T) := by
  obtain ⟨D, c, hD, hc, haxis⟩ := brownian_axis_radial_lower hη hlo hlohi
  refine ⟨D, c, hD, hc, ?_⟩
  intro ι Ω _ _ _ P V hG hmean hcov hcont hVm z σ L δ h hσ hL hδ hh hδh hd hdh hz hzδ T hloT hThi
  have hcard : 0 < Fintype.card ι := by
    have hd9 := hD.trans hd
    exact_mod_cast (show (0 : ℝ) < Fintype.card ι by linarith)
  let : Nonempty ι := Fintype.card_pos_iff.mp hcard
  let i₀ : ι := Classical.arbitrary ι
  obtain ⟨e, hez⟩ := exists_isometry_to_axis z i₀
  let B : ι → ℝ≥0 → Ω → ℝ := fun i t ω ↦ e (V t ω) i
  have hB : IsBrownianFamily B P := brownian_family_after_isometry hG hmean hcov hcont e
  have hBm i t : Measurable (B i t) :=
    (EuclideanSpace.proj i).continuous.measurable.comp (e.continuous.measurable.comp (hVm t))
  have hprob := haxis hB hBm i₀ hσ hL hδ hh hδh hd hdh hz hzδ hloT hThi
  have hpos (s : ℝ≥0) (ω : Ω) :
      brownianAxisPosition B i₀ σ ‖z‖ s ω = e (z + σ • V s ω) := by
    rw [map_add, map_smul, hez]
    ext i
    simp [brownianAxisPosition, B]
  have hevent : brownianAxisRadialEvent B i₀ σ ‖z‖ L δ h T =
      brownianRadialEvent V z σ L δ h T := by
    ext ω
    change ((∀ s ∈ Icc 0 T, ‖brownianAxisPosition B i₀ σ ‖z‖ s ω‖ < L - δ / 4) ∧
      ‖brownianAxisPosition B i₀ σ ‖z‖ T ω‖ < L - 2 * h) ↔
      ((∀ s ∈ Icc 0 T, ‖z + σ • V s ω‖ < L - δ / 4) ∧
      ‖z + σ • V T ω‖ < L - 2 * h)
    simp only [hpos, e.norm_map]
  rwa [hevent] at hprob

/-- A start in the inner half-ball succeeds with probability at least 1/2.
This covers the deep endpoints that may occur in the multiscale recursion. -/
theorem brownian_deep_radial_lower {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} {V : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
    (hG : IsGaussianProcess V P) (hmean : ∀ t, (∫ ω, V t ω ∂P) = 0)
    (hcov : ∀ i j s t, cov[fun ω ↦ V s ω i, fun ω ↦ V t ω j; P] =
      if i = j then (min s t : ℝ≥0) else 0)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ V t ω)) (hVm : ∀ t, Measurable (V t))
    (z : EuclideanSpace ℝ ι) {σ L δ h H : ℝ} {T : ℝ≥0}
    (hσ : 0 < σ) (hL : 0 < L) (_hδ : 0 < δ) (hh : 0 < h) (_hH : 0 ≤ H)
    (hδh : δ ≤ h) (hd16 : (16 : ℝ) ≤ Fintype.card ι)
    (hdH : 32 * H ≤ Fintype.card ι) (hdh : (Fintype.card ι : ℝ) * h ≤ L)
    (hz : ‖z‖ ≤ L / 2) (hT : (T : ℝ) ≤ H * h ^ 2 / σ ^ 2) :
    (1 / 2 : ℝ) ≤ P.real (brownianRadialEvent V z σ L δ h T) := by
  have : IsProbabilityMeasure P := hG.isProbabilityMeasure
  let d : ℝ := Fintype.card ι
  let u := L / (4 * σ)
  have hu : 0 < u := by dsimp [u]; positivity
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have htime : σ ^ 2 * (T : ℝ) ≤ H * h ^ 2 := by
    have ht := (le_div_iff₀ (sq_pos_of_pos hσ)).mp hT
    nlinarith
  have htime' := mul_le_mul_of_nonneg_left htime hd0
  have hdim := mul_le_mul_of_nonneg_right hdH (mul_nonneg hd0 (sq_nonneg h))
  have hspace : (d * h) ^ 2 ≤ L ^ 2 := (sq_le_sq₀ (by positivity) hL.le).mpr hdh
  have hbudget : d * (T : ℝ) / u ^ 2 ≤ 1 / 2 := by
    have hu2 : u ^ 2 * (16 * σ ^ 2) = L ^ 2 := by dsimp [u]; field_simp; norm_num
    apply (div_le_iff₀ (sq_pos_of_pos hu)).mpr
    have hn : 32 * σ ^ 2 * d * (T : ℝ) ≤ L ^ 2 := by nlinarith
    nlinarith [sq_pos_of_pos hσ]
  let E : Set Ω := {ω | ∃ s ∈ Icc 0 T, u ≤ ‖V s ω‖}
  have hmax : P.real E ≤ d * (T : ℝ) / u ^ 2 :=
    euclidean_brownian_maximal_bound hG hmean hcov hcont hVm T hu
  have hgood : (1 / 2 : ℝ) ≤ P.real Eᶜ := by
    calc
      _ ≤ 1 - P.real E := by linarith
      _ = P.real univ - P.real E := by simp
      _ ≤ P.real (univ \ E) := le_measureReal_sdiff
      _ = _ := by congr 1; ext ω; simp
  have hhL : 16 * h ≤ L := (mul_le_mul_of_nonneg_right hd16 hh.le).trans hdh
  have hσu : σ * u = L / 4 := by dsimp [u]; field_simp
  have hsub : Eᶜ ⊆ brownianRadialEvent V z σ L δ h T := by
    intro ω hω
    have hnorm (s : ℝ≥0) (hs : s ≤ T) : ‖z + σ • V s ω‖ < 3 * L / 4 := by
      have hv : ‖V s ω‖ < u := lt_of_not_ge (fun hn ↦ hω ⟨s, ⟨zero_le, hs⟩, hn⟩)
      have hv' := mul_lt_mul_of_pos_left hv hσ
      rw [hσu] at hv'
      have hn := norm_add_le z (σ • V s ω)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hσ] at hn
      linarith
    constructor
    · intro s hs
      have hn := hnorm s hs.2
      linarith
    · have hn := hnorm T le_rfl
      linarith
  exact hgood.trans (measureReal_mono hsub)

/-- The fresh Brownian block bound for EVERY start in the inner ball.
The annular and deep-start arguments are both discharged, as required for
the successful-prefix sections of the cleaner recursion. -/
theorem brownian_fresh_radial_lower {η : ℝ} (hη : 0 < η)
    {lo hi : ℝ≥0} (hlo : 0 < lo) (hlohi : lo ≤ hi) :
    ∃ D c : ℝ, 16 ≤ D ∧ 0 < c ∧
      ∀ {ι : Type u} {Ω : Type v} [Fintype ι] [DecidableEq ι]
        [MeasurableSpace Ω] {P : Measure Ω} {V : ℝ≥0 → Ω → EuclideanSpace ℝ ι},
      IsGaussianProcess V P → (∀ t, (∫ ω, V t ω ∂P) = 0) →
      (∀ i j s t, cov[fun ω ↦ V s ω i, fun ω ↦ V t ω j; P] =
        if i = j then (min s t : ℝ≥0) else 0) →
      (∀ᵐ ω ∂P, Continuous (fun t ↦ V t ω)) → (∀ t, Measurable (V t)) →
      ∀ (z : EuclideanSpace ℝ ι) {σ L δ h : ℝ}, 0 < σ → 0 < L → 0 < δ → 0 < h →
        δ ≤ h → D ≤ Fintype.card ι → (Fintype.card ι : ℝ) * h ≤ L →
        ‖z‖ ≤ L - δ → ∀ {T : ℝ≥0},
        (lo : ℝ) * h ^ 2 / σ ^ 2 ≤ T → (T : ℝ) ≤ hi * h ^ 2 / σ ^ 2 →
        c * (δ / h) ^ (1 + η) ≤ P.real (brownianRadialEvent V z σ L δ h T) := by
  obtain ⟨D₀, c₀, _, hc₀, hann⟩ := brownian_radial_entrance_lower hη hlo hlohi
  let D := max D₀ (max 16 (32 * (hi : ℝ)))
  let c := min c₀ (1 / 2)
  refine ⟨D, c, (le_max_left _ _).trans (le_max_right _ _),
    lt_min hc₀ (by norm_num), ?_⟩
  intro ι Ω _ _ _ P V hG hmean hcov hcont hVm z σ L δ h hσ hL hδ hh hδh hd hdh hz T hloT hThi
  have hc0 : c ≤ c₀ := min_le_left _ _
  have hc12 : c ≤ 1 / 2 := min_le_right _ _
  have hdp : D₀ ≤ Fintype.card ι := (le_max_left _ _).trans hd
  have hp0 : 0 ≤ (δ / h) ^ (1 + η) := Real.rpow_nonneg (div_pos hδ hh).le _
  by_cases hzhalf : L / 2 ≤ ‖z‖
  · exact (mul_le_mul_of_nonneg_right hc0 hp0).trans
      (hann hG hmean hcov hcont hVm z hσ hL hδ hh hδh hdp hdh hzhalf hz hloT hThi)
  · have hdeep := brownian_deep_radial_lower hG hmean hcov hcont hVm z hσ hL hδ hh
      hi.coe_nonneg hδh ((le_max_left _ _).trans ((le_max_right _ _).trans hd))
      ((le_max_right _ _).trans ((le_max_right _ _).trans hd)) hdh (le_of_not_ge hzhalf) hThi
    have hp1 : (δ / h) ^ (1 + η) ≤ 1 :=
      Real.rpow_le_one (div_pos hδ hh).le ((div_le_one hh).mpr hδh) (by linarith)
    calc
      _ ≤ (1 / 2) * (δ / h) ^ (1 + η) := mul_le_mul_of_nonneg_right hc12 hp0
      _ ≤ 1 / 2 := by linarith
      _ ≤ _ := hdeep

end Capacity
