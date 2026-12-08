import Capacity.RadialShell928
import Capacity.PoissonFirstJumpIsotropy
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Exact integrals for the radial density of a fresh nearest Poisson point.
These are analytic identities, without a spatial induction hypothesis.
The identification with the actual first-jump law is proved separately below.
-/

noncomputable section
open MeasureTheory Set Metric
open Filter
open scoped ENNReal Topology

namespace Capacity

def firstJumpDensity928 (d : ℕ) (x : Space d) : ℝ :=
  Real.exp (-(unitBallCoefficient d * ‖x‖ ^ d))

theorem firstJumpDensity928_pos (d : ℕ) (x : Space d) :
    0 < firstJumpDensity928 d x := Real.exp_pos _

theorem continuous_firstJumpDensity928 (d : ℕ) :
    Continuous (firstJumpDensity928 d) := by
  unfold firstJumpDensity928
  fun_prop

theorem firstJumpDensity928_le_one (d : ℕ) (x : Space d) :
    firstJumpDensity928 d x ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  exact neg_nonpos.mpr (mul_nonneg (unitBallCoefficient_nonneg d) (by positivity))

theorem integrable_exp_unitBall_norm_pow928 {d : ℕ} (hd : 0 < d)
    {q : ℝ} (hq : 0 < q) :
    Integrable (fun x : Space d => Real.exp (-(q * unitBallCoefficient d) * ‖x‖ ^ d)) := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  apply (integrable_fun_norm_addHaar (volume : Measure (Space d))
    (f := fun r : ℝ => Real.exp (-(q * unitBallCoefficient d) * r ^ d))).mpr
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow
    (show -1 < (d : ℝ) - 1 by linarith) hdR
    (mul_pos hq (unitBallCoefficient_pos d))
  simpa only [finrank_euclideanSpace_fin, smul_eq_mul,
    ← Real.rpow_natCast, Nat.cast_sub hd, Nat.cast_one] using hi

theorem integral_exp_unitBall_norm_pow928 {d : ℕ} (hd : 0 < d)
    {q : ℝ} (hq : 0 < q) :
    (∫ x : Space d, Real.exp (-(q * unitBallCoefficient d) * ‖x‖ ^ d)) = 1 / q := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hκ : 0 < unitBallCoefficient d := unitBallCoefficient_pos d
  have hv : volume.real (ball (0 : Space d) 1) = unitBallCoefficient d := by
    rw [Measure.real, EuclideanSpace.volume_ball, Fintype.card_fin]
    simp only [ENNReal.ofReal_one, one_pow, one_mul]
    exact ENNReal.toReal_ofReal hκ.le
  rw [integral_fun_norm_addHaar (volume : Measure (Space d))
    (fun r : ℝ => Real.exp (-(q * unitBallCoefficient d) * r ^ d))]
  simp only [finrank_euclideanSpace_fin, smul_eq_mul, nsmul_eq_mul, hv]
  have hi := integral_rpow_mul_exp_neg_mul_rpow hdR
    (show -1 < (d : ℝ) - 1 by linarith) (mul_pos hq hκ)
  have he : (∫ r in Ioi (0 : ℝ),
      r ^ (d - 1) * Real.exp (-(q * unitBallCoefficient d) * r ^ d)) =
      (q * unitBallCoefficient d)⁻¹ * (1 / d) := by
    have heq : ((d : ℝ) - 1 + 1) / d = 1 := by field_simp; ring
    have hneg : -((d : ℝ) - 1 + 1) / d = -1 := by field_simp; ring
    rw [heq, hneg, Real.Gamma_one, Real.rpow_neg_one, mul_one] at hi
    simpa only [← Real.rpow_natCast, Nat.cast_sub hd, Nat.cast_one] using hi
  rw [he]
  field_simp

theorem firstJumpDensity928_rpow {d : ℕ} (q : ℝ) (x : Space d) :
    firstJumpDensity928 d x ^ q =
      Real.exp (-(q * unitBallCoefficient d) * ‖x‖ ^ d) := by
  rw [firstJumpDensity928, ← Real.exp_mul]
  congr 1
  ring

theorem integrable_firstJumpDensity928_rpow {d : ℕ} (hd : 0 < d)
    {q : ℝ} (hq : 0 < q) : Integrable (fun x : Space d => firstJumpDensity928 d x ^ q) := by
  simpa only [firstJumpDensity928_rpow] using integrable_exp_unitBall_norm_pow928 hd hq

/-- In particular the fresh density has mass one and every positive power has
mass exactly the reciprocal exponent. -/
theorem integral_firstJumpDensity928_rpow {d : ℕ} (hd : 0 < d)
    {q : ℝ} (hq : 0 < q) :
    (∫ x : Space d, firstJumpDensity928 d x ^ q) = 1 / q := by
  simpa only [firstJumpDensity928_rpow] using integral_exp_unitBall_norm_pow928 hd hq

theorem lintegral_firstJumpDensity928_rpow {d : ℕ} (hd : 0 < d)
    {q : ℝ} (hq : 0 < q) :
    (∫⁻ x : Space d, ENNReal.ofReal (firstJumpDensity928 d x ^ q)) =
      ENNReal.ofReal (1 / q) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_firstJumpDensity928_rpow hd hq)
    (Filter.Eventually.of_forall (fun x => Real.rpow_nonneg (firstJumpDensity928_pos d x).le q)),
    integral_firstJumpDensity928_rpow hd hq]

theorem integral_firstJumpDensity928 {d : ℕ} (hd : 0 < d) :
    (∫ x : Space d, firstJumpDensity928 d x) = 1 := by
  simpa using integral_firstJumpDensity928_rpow hd (q := 1) (by norm_num)

theorem integrable_firstJumpDensity928 {d : ℕ} (hd : 0 < d) :
    Integrable (firstJumpDensity928 d) := by
  simpa using integrable_firstJumpDensity928_rpow hd (q := 1) (by norm_num)

theorem lintegral_firstJumpDensity928 {d : ℕ} (hd : 0 < d) :
    (∫⁻ x : Space d, ENNReal.ofReal (firstJumpDensity928 d x)) = 1 := by
  simpa using lintegral_firstJumpDensity928_rpow hd (q := 1) (by norm_num)

/-- Pushforward commutes with multiplication by a density depending only
on the pushed-forward coordinate. -/
theorem map_withDensity_comp928 {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {g : α → β} (hg : Measurable g)
    {f : β → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity (fun x => f (g x))).map g = (μ.map g).withDensity f := by
  ext S hS
  rw [Measure.map_apply hg hS, withDensity_apply _ (hS.preimage hg),
    withDensity_apply _ hS, setLIntegral_map hS hf hg]

/-- For radial densities, equality of the norm distributions determines
the full measures. This is a measure-theoretic identification lemma. -/
theorem radial_withDensity_eq_of_map_norm928 {d : ℕ} {f g : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g)
    (hfinite : (volume.withDensity (fun x : Space d => f ‖x‖)) univ ≠ ∞)
    (hmap : (volume.withDensity (fun x : Space d => f ‖x‖)).map norm =
      (volume.withDensity (fun x : Space d => g ‖x‖)).map norm) :
    volume.withDensity (fun x : Space d => f ‖x‖) =
      volume.withDensity (fun x : Space d => g ‖x‖) := by
  rw [map_withDensity_comp928 volume measurable_norm hf,
    map_withDensity_comp928 volume measurable_norm hg] at hmap
  have hfi : (∫⁻ r, f r ∂(volume : Measure (Space d)).map norm) ≠ ∞ := by
    rw [lintegral_map hf measurable_norm]
    simpa only [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] using hfinite
  have ha := (withDensity_eq_iff hf.aemeasurable hg.aemeasurable hfi).mp hmap
  exact withDensity_congr_ae (ae_of_ae_map measurable_norm.aemeasurable ha)

theorem OrthogonallyInvariant.eq_radial_withDensity_of_map_norm928
    {d : ℕ} (hd : 0 < d) {ν : Measure (Space d)} [IsFiniteMeasure ν]
    (hν : OrthogonallyInvariant ν) (hac : ν ≪ volume)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    (hmap : ν.map norm =
      (volume.withDensity (fun x : Space d => g ‖x‖)).map norm) :
    ν = volume.withDensity (fun x : Space d => g ‖x‖) := by
  let e : Space d := EuclideanSpace.single ⟨0, hd⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  let f : ℝ → ℝ≥0∞ := fun r => radialDensity928 ν (r • e)
  have hf : Measurable f := (measurable_radialDensity928 ν).comp (by fun_prop)
  have hrad : (fun x : Space d => f ‖x‖) = radialDensity928 ν := by
    funext x
    apply hν.radialDensity928_eq
    simp [norm_smul, he]
  have hνf : ν = volume.withDensity (fun x : Space d => f ‖x‖) := by
    rw [hrad, withDensity_radialDensity928 ν hac]
  rw [hνf] at hmap ⊢
  exact radial_withDensity_eq_of_map_norm928 hf hg (by rw [← hνf]; exact measure_ne_top _ _) hmap

theorem firstJumpDensity928_radial_tail_integral {d : ℕ} (hd : 0 < d)
    {R : ℝ} (hR : 0 ≤ R) :
    (∫ r in Ioi R, r ^ (d - 1) * Real.exp (-(unitBallCoefficient d) * r ^ d)) =
      Real.exp (-(unitBallCoefficient d) * R ^ d) / (d * unitBallCoefficient d) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hκ : 0 < unitBallCoefficient d := unitBallCoefficient_pos d
  have hi : IntegrableOn (fun r : ℝ =>
      r ^ (d - 1) * Real.exp (-(unitBallCoefficient d) * r ^ d)) (Ioi R) := by
    have hh := integrableOn_rpow_mul_exp_neg_mul_rpow
      (show -1 < (d : ℝ) - 1 by linarith) hdR hκ
    have hi0 : IntegrableOn (fun r : ℝ =>
        r ^ (d - 1) * Real.exp (-(unitBallCoefficient d) * r ^ d)) (Ioi 0) := by
      simpa only [← Real.rpow_natCast, Nat.cast_sub hd, Nat.cast_one] using hh
    exact hi0.mono_set (Ioi_subset_Ioi hR)
  have hder (r : ℝ) : HasDerivAt
      (fun r : ℝ => Real.exp (-(unitBallCoefficient d) * r ^ d))
      (-(d * unitBallCoefficient d) *
        (r ^ (d - 1) * Real.exp (-(unitBallCoefficient d) * r ^ d))) r := by
    convert (((hasDerivAt_id r).pow d).const_mul (-(unitBallCoefficient d))).exp using 1 <;>
      simp only [Pi.pow_apply, id_eq] <;> ring
  have ht : Tendsto (fun r : ℝ => Real.exp (-(unitBallCoefficient d) * r ^ d))
      atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    exact (tendsto_pow_atTop hd.ne').const_mul_atTop_of_neg (neg_neg_of_pos hκ)
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun r (_ : r ∈ Ici R) => hder r) (hi.const_mul (-(d * unitBallCoefficient d))) ht
  rw [integral_const_mul] at hh
  apply (eq_div_iff (mul_pos hdR hκ).ne').mpr
  nlinarith

def firstJumpDensityLaw928 (d : ℕ) : Measure (Space d) :=
  volume.withDensity (fun x => ENNReal.ofReal (firstJumpDensity928 d x))

theorem firstJumpDensityLaw928_probability {d : ℕ} (hd : 0 < d) :
    IsProbabilityMeasure (firstJumpDensityLaw928 d) := by
  constructor
  rw [firstJumpDensityLaw928, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    lintegral_firstJumpDensity928 hd]

end Capacity
