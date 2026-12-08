import Capacity.UniformBallVolume
import Capacity.TransitionLaw
import Capacity.HeavinessDiagnostic
import Capacity.KernelSeries
import Capacity.InitialThickenedHistory
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The unit-volume radius and the dimension-scaled spatial exponents used in
the sparse-set avoidance lemma of `vacuum_draft_928.tex`.
The proof below is kept separate from the
older `H1` interface, whose radius and exponent occur throughout the capacity
development. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace Capacity

def unitVolumeRadius (d : ℕ) : ℝ :=
  (unitBallCoefficient d) ^ (-(1 / (d : ℝ)))

def sparseEta (d : ℕ) : ℝ := Real.sqrt d / (10 : ℝ) ^ 10

def sparseTimeDecay (d n : ℕ) : ℝ :=
  (n : ℝ) ^ (-(d : ℝ) / 2 + (d : ℝ) / 100)

def sparseSpatialExponent (d : ℕ) : ℝ := -(d : ℝ) + (d : ℝ) / 50

/-- The unnormalized auxiliary spatial clause: unit-volume balls, losses
`0.01*d` in time and `0.02*d` in space, and prefactor one. The manuscript
uses `H1NormalizedAfter`, with normalized distance and prefactor `exp(c*d)`. -/
def H1UnitVolume {d : ℕ} (law : Parameters.FreshLaw d) (T : ℝ) : Prop :=
  ∀ (n : ℕ), 1 ≤ n → (n : ℝ) ≤ T → ∀ u v : Space d,
    law u ((fun w => w n) ⁻¹' ball v (unitVolumeRadius d)) ≤
      min (ENNReal.ofReal (sparseTimeDecay d n))
        ((ENNReal.ofReal (dist v u)) ^ sparseSpatialExponent d)

theorem unitVolumeRadius_pos (d : ℕ) : 0 < unitVolumeRadius d := by
  unfold unitVolumeRadius
  exact Real.rpow_pos_of_pos (by unfold unitBallCoefficient; positivity) _

theorem unitBallCoefficient_pos (d : ℕ) : 0 < unitBallCoefficient d := by
  unfold unitBallCoefficient
  positivity

theorem unitBallCoefficient_eq_gamma (d : ℕ) :
    unitBallCoefficient d =
      Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1) := by
  unfold unitBallCoefficient
  rw [Real.sqrt_eq_rpow,
    ← Real.rpow_natCast (Real.pi ^ (1 / 2 : ℝ)) d,
    ← Real.rpow_mul Real.pi_nonneg]
  congr 1
  ring_nf

theorem unitVolumeRadius_pow {d : ℕ} (hd : 0 < d) :
    unitVolumeRadius d ^ d = (unitBallCoefficient d)⁻¹ := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hκ := unitBallCoefficient_pos d
  unfold unitVolumeRadius
  rw [← Real.rpow_natCast ((unitBallCoefficient d) ^ (-(1 / (d : ℝ)))) d,
    ← Real.rpow_mul hκ.le]
  have he : -(1 / (d : ℝ)) * (d : ℝ) = -1 := by
    field_simp
  rw [he, Real.rpow_neg_one]

theorem volume_ball_unitVolumeRadius {d : ℕ} (hd : 0 < d)
    (u : Space d) : volume (ball u (unitVolumeRadius d)) = 1 := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [EuclideanSpace.volume_ball, Fintype.card_fin]
  change ENNReal.ofReal (unitVolumeRadius d) ^ d *
    ENNReal.ofReal (unitBallCoefficient d) = 1
  rw [← ENNReal.ofReal_pow (unitVolumeRadius_pos d).le,
    ← ENNReal.ofReal_mul (pow_nonneg (unitVolumeRadius_pos d).le d),
    unitVolumeRadius_pow hd]
  have hκ := unitBallCoefficient_pos d
  rw [inv_mul_cancel₀ hκ.ne', ENNReal.ofReal_one]

theorem unitVolumeRadius_ge_sqrt_div_five {d : ℕ} (hd : 0 < d) :
    Real.sqrt d / 5 ≤ unitVolumeRadius d := by
  have hκ := unitBallCoefficient_pos d
  have hsqrt : 0 ≤ Real.sqrt (d : ℝ) := Real.sqrt_nonneg _
  have hscaled := scaled_unitBallCoefficient_le_five_pow d
  have hsmall : (Real.sqrt (d : ℝ) / 5) ^ d * unitBallCoefficient d ≤ 1 := by
    calc
      _ = (Real.sqrt (d : ℝ) ^ d * unitBallCoefficient d) / (5 : ℝ) ^ d := by
        rw [div_pow]
        ring
      _ ≤ 1 := (div_le_iff₀ (by positivity : (0 : ℝ) < (5 : ℝ) ^ d)).mpr
        (by simpa using hscaled)
  have hunit : unitVolumeRadius d ^ d * unitBallCoefficient d = 1 := by
    rw [unitVolumeRadius_pow hd]
    exact inv_mul_cancel₀ hκ.ne'
  have hp : (Real.sqrt (d : ℝ) / 5) ^ d ≤ unitVolumeRadius d ^ d := by
    nlinarith
  exact le_of_pow_le_pow_left₀ (by omega) (unitVolumeRadius_pos d).le hp

theorem sparseEta_le_unitVolumeRadius {d : ℕ} (hd : 0 < d) :
    sparseEta d ≤ unitVolumeRadius d := by
  apply le_trans (b := Real.sqrt d / 5)
  · unfold sparseEta
    have hs := Real.sqrt_nonneg (d : ℝ)
    norm_num
    nlinarith
  · exact unitVolumeRadius_ge_sqrt_div_five hd

theorem sparseEta_pos {d : ℕ} (hd : 0 < d) : 0 < sparseEta d := by
  unfold sparseEta
  positivity

/-- Tonelli's covering bound with a non-unit amount of Lebesgue mass around
each point of the event. -/
theorem measure_set_mul_le_lintegral_ball {d : ℕ}
    (ν : Measure (Space d)) [SFinite ν] {E : Set (Space d)}
    (hE : MeasurableSet E) (F : Set (Space d)) (R : ℝ) (m : ℝ≥0∞)
    (hmass : ∀ z ∈ E, m ≤ volume (F ∩ ball z R)) :
    m * ν E ≤ ∫⁻ u in F, ν (ball u R) := by
  classical
  have hinner (z : Space d) :
      (∫⁻ u in F, (ball z R).indicator (1 : Space d → ℝ≥0∞) u) =
      volume (F ∩ ball z R) := by
    rw [lintegral_indicator_one measurableSet_ball, Measure.restrict_apply measurableSet_ball,
      inter_comm]
  have hmeas : Measurable (fun p : Space d × Space d =>
      (ball p.1 R).indicator (1 : Space d → ℝ≥0∞) p.2) := by
    change Measurable ({p : Space d × Space d | dist p.2 p.1 < R}.indicator 1)
    exact measurable_const.indicator (measurableSet_lt (by fun_prop) measurable_const)
  calc
    _ = ∫⁻ z, E.indicator (fun _ => m) z ∂ν := by
      rw [lintegral_indicator hE]
      simp
    _ ≤ ∫⁻ z, (∫⁻ u in F, (ball z R).indicator (1 : Space d → ℝ≥0∞) u) ∂ν := by
      apply lintegral_mono
      intro z
      change E.indicator (fun _ => m) z ≤
        ∫⁻ u in F, (ball z R).indicator (1 : Space d → ℝ≥0∞) u
      rw [hinner z]
      by_cases hz : z ∈ E
      · simpa only [indicator_of_mem hz] using hmass z hz
      · simp only [indicator_of_notMem hz, zero_le]
    _ = ∫⁻ u in F, ∫⁻ z, (ball z R).indicator (1 : Space d → ℝ≥0∞) u ∂ν :=
      lintegral_lintegral_swap hmeas.aemeasurable
    _ = ∫⁻ u in F, ν (ball u R) := by
      apply lintegral_congr
      intro u
      rw [← lintegral_indicator_one measurableSet_ball]
      apply lintegral_congr
      intro z
      simp only [indicator_apply, Pi.one_apply, mem_ball, dist_comm]

def sparseKernel (d n : ℕ) (u w : Space d) : ℝ≥0∞ :=
  min (ENNReal.ofReal (sparseTimeDecay d n))
    ((ENNReal.ofReal (dist w u)) ^ sparseSpatialExponent d)

theorem sparseSpatialExponent_neg {d : ℕ} (hd : 1 ≤ d) :
    sparseSpatialExponent d ≤ 0 := by
  unfold sparseSpatialExponent
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  linarith

theorem sparseKernel_le_of_dist {d n : ℕ} (hd : 1 ≤ d)
    (u w : Space d) {b : ℝ} (hb : 0 < b) (hsep : b ≤ dist w u) :
    sparseKernel d n u w ≤
      (ENNReal.ofReal b) ^ sparseSpatialExponent d := by
  unfold sparseKernel
  apply (min_le_right _ _).trans
  rw [ENNReal.ofReal_rpow_of_pos (hb.trans_le hsep), ENNReal.ofReal_rpow_of_pos hb]
  exact ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow_of_nonpos hb hsep (sparseSpatialExponent_neg hd))

/-- A direct dyadic split of the integral of the fixed-parameter H1 kernel. -/
theorem sparseKernel_integral_le_dyadic {d n : ℕ} (hd : 1 ≤ d)
    (u : Space d) (F : Set (Space d)) {R : ℝ} (hR : 0 < R) :
    (∫⁻ w in F, sparseKernel d n u w) ≤
      ENNReal.ofReal (sparseTimeDecay d n) * volume (F ∩ ball u R) +
      ∑' j : ℕ,
        (ENNReal.ofReal ((2 : ℝ) ^ j * R)) ^ sparseSpatialExponent d *
          volume (F ∩ ball u ((2 : ℝ) ^ (j + 1) * R)) := by
  let near := F ∩ ball u R
  let shell (j : ℕ) := (F ∩ ball u ((2 : ℝ) ^ (j + 1) * R)) \
    ball u ((2 : ℝ) ^ j * R)
  have hcover : F ⊆ near ∪ ⋃ j : ℕ, shell j := by
    intro w hw
    by_cases hnear : dist w u < R
    · exact Or.inl ⟨hw, hnear⟩
    · have hratio : 1 ≤ dist w u / R := by
        apply (le_div_iff₀ hR).mpr
        simpa only [one_mul] using le_of_not_gt hnear
      obtain ⟨j, hjlo, hjhi⟩ := exists_nat_pow_near hratio (by norm_num : (1 : ℝ) < 2)
      have hlo := (le_div_iff₀ hR).mp hjlo
      have hhi := (div_lt_iff₀ hR).mp hjhi
      apply Or.inr (mem_iUnion.mpr ⟨j, ?_⟩)
      refine ⟨⟨hw, ?_⟩, ?_⟩
      · change dist w u < (2 : ℝ) ^ (j + 1) * R
        simpa only [pow_succ, mul_assoc] using hhi
      · change ¬ dist w u < (2 : ℝ) ^ j * R
        exact not_lt.mpr hlo
  have hnear : (∫⁻ w in near, sparseKernel d n u w) ≤
      ENNReal.ofReal (sparseTimeDecay d n) * volume near := by
    calc
      _ ≤ ∫⁻ _w in near, ENNReal.ofReal (sparseTimeDecay d n) := by
        apply lintegral_mono
        intro w
        exact min_le_left _ _
      _ = _ := by simp
  have hshell (j : ℕ) : (∫⁻ w in shell j, sparseKernel d n u w) ≤
      (ENNReal.ofReal ((2 : ℝ) ^ j * R)) ^ sparseSpatialExponent d *
        volume (F ∩ ball u ((2 : ℝ) ^ (j + 1) * R)) := by
    let K := (ENNReal.ofReal ((2 : ℝ) ^ j * R)) ^ sparseSpatialExponent d
    calc
      _ ≤ ∫⁻ _w in shell j, K := by
        apply setLIntegral_mono measurable_const
        intro w hw
        have hdist : (2 : ℝ) ^ j * R ≤ dist w u := le_of_not_gt hw.2
        exact sparseKernel_le_of_dist hd u w (by positivity) hdist
      _ = K * volume (shell j) := by simp
      _ ≤ _ := mul_le_mul_right (measure_mono sdiff_subset) K
  calc
    _ ≤ ∫⁻ w in near ∪ ⋃ j : ℕ, shell j, sparseKernel d n u w :=
      lintegral_mono' (Measure.restrict_mono hcover le_rfl) le_rfl
    _ ≤ (∫⁻ w in near, sparseKernel d n u w) +
        ∫⁻ w in ⋃ j : ℕ, shell j, sparseKernel d n u w := lintegral_union_le _ _ _
    _ ≤ (∫⁻ w in near, sparseKernel d n u w) +
        ∑' j : ℕ, ∫⁻ w in shell j, sparseKernel d n u w :=
      add_le_add le_rfl (lintegral_iUnion_le _ _)
    _ ≤ _ := add_le_add hnear (ENNReal.tsum_le_tsum hshell)

def sparseRadialExponent (d : ℕ) : ℝ := -(d : ℝ) / 2 + (d : ℝ) / 50

theorem sparse_dyadic_mass_term_le {d : ℕ} (hd : 6 ≤ d)
    {R : ℝ} (hR : 0 < R) (j : ℕ) :
    ((2 : ℝ) ^ j * R) ^ sparseSpatialExponent d *
        ((2 : ℝ) ^ (j + 1) * R) ^ ((d : ℝ) / 2) ≤
      ((2 : ℝ) ^ ((d : ℝ) / 2) * R ^ sparseRadialExponent d) *
        ((1 : ℝ) / 2) ^ j := by
  let e := sparseSpatialExponent d
  let q := (d : ℝ) / 2
  have hdR : (6 : ℝ) ≤ d := by exact_mod_cast hd
  have heq : e + q ≤ -1 := by dsimp [e, q, sparseSpatialExponent]; linarith
  have hpow : 1 ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have houter : (2 : ℝ) ^ (j + 1) * R = (2 : ℝ) ^ j * (2 * R) := by
    rw [pow_succ]
    ring
  have hr : e + q = sparseRadialExponent d := by
    dsimp [e, q, sparseSpatialExponent, sparseRadialExponent]
    ring
  rw [← hr]
  change ((2 : ℝ) ^ j * R) ^ e * ((2 : ℝ) ^ (j + 1) * R) ^ q ≤
    ((2 : ℝ) ^ q * R ^ (e + q)) * ((1 : ℝ) / 2) ^ j
  calc
    _ = ((2 : ℝ) ^ q * R ^ (e + q)) * ((2 : ℝ) ^ j) ^ (e + q) := by
      rw [houter, Real.mul_rpow (by positivity : 0 ≤ (2 : ℝ) ^ j) hR.le,
        Real.mul_rpow (by positivity : 0 ≤ (2 : ℝ) ^ j) (by positivity : 0 ≤ 2 * R),
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hR.le]
      calc
        _ = (((2 : ℝ) ^ j) ^ e * ((2 : ℝ) ^ j) ^ q) *
            (R ^ e * R ^ q) * 2 ^ q := by ring
        _ = _ := by
          rw [← Real.rpow_add (by positivity : 0 < (2 : ℝ) ^ j),
            ← Real.rpow_add hR]
          ring
    _ ≤ ((2 : ℝ) ^ q * R ^ (e + q)) * ((2 : ℝ) ^ j) ^ (-1 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hpow heq)
        (by positivity)
    _ = _ := by
      rw [Real.rpow_neg_one, ← inv_pow]
      norm_num

/-- Summing the remote annuli uses the geometric majorant with sum `2`. -/
theorem sparse_dyadic_tail_le {d : ℕ} (hd : 6 ≤ d)
    (u : Space d) (F : Set (Space d)) {R M : ℝ}
    (hR : 0 < R) (hM : 0 ≤ M)
    (hmass : ∀ r : ℝ, R ≤ r →
      volume (F ∩ ball u r) ≤ ENNReal.ofReal (M * r ^ ((d : ℝ) / 2))) :
    (∑' j : ℕ,
      (ENNReal.ofReal ((2 : ℝ) ^ j * R)) ^ sparseSpatialExponent d *
        volume (F ∩ ball u ((2 : ℝ) ^ (j + 1) * R))) ≤
      ENNReal.ofReal M *
        ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) / 2) * R ^ sparseRadialExponent d) *
          (2 : ℝ≥0∞) := by
  let D := (2 : ℝ) ^ ((d : ℝ) / 2) * R ^ sparseRadialExponent d
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hfar (j : ℕ) :
      (ENNReal.ofReal ((2 : ℝ) ^ j * R)) ^ sparseSpatialExponent d *
        volume (F ∩ ball u ((2 : ℝ) ^ (j + 1) * R)) ≤
          (ENNReal.ofReal M * ENNReal.ofReal D) * ((1 : ℝ≥0∞) / 2) ^ j := by
    have hpow : 1 ≤ (2 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
    have hr : R ≤ (2 : ℝ) ^ (j + 1) * R := by nlinarith
    calc
      _ ≤ (ENNReal.ofReal ((2 : ℝ) ^ j * R)) ^ sparseSpatialExponent d *
          ENNReal.ofReal (M * ((2 : ℝ) ^ (j + 1) * R) ^ ((d : ℝ) / 2)) :=
        mul_le_mul_right (hmass _ hr) _
      _ = ENNReal.ofReal M * ENNReal.ofReal
          (((2 : ℝ) ^ j * R) ^ sparseSpatialExponent d *
            ((2 : ℝ) ^ (j + 1) * R) ^ ((d : ℝ) / 2)) := by
        rw [ENNReal.ofReal_rpow_of_pos (by positivity : 0 < (2 : ℝ) ^ j * R),
          ENNReal.ofReal_mul hM,
          ENNReal.ofReal_mul (by positivity : 0 ≤
            ((2 : ℝ) ^ j * R) ^ sparseSpatialExponent d)]
        ring
      _ ≤ ENNReal.ofReal M * ENNReal.ofReal (D * ((1 : ℝ) / 2) ^ j) :=
        mul_le_mul_right (ENNReal.ofReal_le_ofReal (sparse_dyadic_mass_term_le hd hR j)) _
      _ = _ := by
        rw [ENNReal.ofReal_mul hD, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        norm_num [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
        ring
  have hsum : (∑' j : ℕ,
      (ENNReal.ofReal M * ENNReal.ofReal D) * ((1 : ℝ≥0∞) / 2) ^ j) =
      ENNReal.ofReal M * ENNReal.ofReal D * (2 : ℝ≥0∞) := by
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    norm_num
  exact (ENNReal.tsum_le_tsum hfar).trans_eq hsum

theorem sparseKernel_integral_le_growth {d n : ℕ} (hd : 6 ≤ d)
    (u : Space d) (F : Set (Space d)) {R M : ℝ}
    (hR : 0 < R) (hM : 0 ≤ M)
    (hmass : ∀ r : ℝ, R ≤ r →
      volume (F ∩ ball u r) ≤ ENNReal.ofReal (M * r ^ ((d : ℝ) / 2))) :
    (∫⁻ w in F, sparseKernel d n u w) ≤
      ENNReal.ofReal M *
        (ENNReal.ofReal (R ^ ((d : ℝ) / 2) * sparseTimeDecay d n) +
          2 * ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) / 2) *
            R ^ sparseRadialExponent d)) := by
  have hnear : ENNReal.ofReal (sparseTimeDecay d n) * volume (F ∩ ball u R) ≤
      ENNReal.ofReal M *
        ENNReal.ofReal (R ^ ((d : ℝ) / 2) * sparseTimeDecay d n) := by
    calc
      _ ≤ ENNReal.ofReal (sparseTimeDecay d n) *
          ENNReal.ofReal (M * R ^ ((d : ℝ) / 2)) :=
        mul_le_mul_right (hmass R le_rfl) _
      _ = _ := by
        rw [ENNReal.ofReal_mul hM,
          ENNReal.ofReal_mul (by positivity : 0 ≤ R ^ ((d : ℝ) / 2))]
        ring
  apply (sparseKernel_integral_le_dyadic (by omega) u F hR).trans
  calc
    _ ≤ ENNReal.ofReal M *
          ENNReal.ofReal (R ^ ((d : ℝ) / 2) * sparseTimeDecay d n) +
        ENNReal.ofReal M *
          ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) / 2) * R ^ sparseRadialExponent d) * 2 :=
      add_le_add hnear (sparse_dyadic_tail_le hd u F hR hM hmass)
    _ = _ := by ring

/-- A ball of radius `η` around every obstacle point supplies the mass used
to average the H1 unit-volume ball estimate over `cthickening η A`. -/
theorem sparse_ball_average_bound {d : ℕ}
    (ν : Measure (Space d)) [SFinite ν] (A : Set (Space d))
    (hA : MeasurableSet A) {η ρ : ℝ} (hηρ : η ≤ ρ) :
    volume (ball (0 : Space d) η) * ν A ≤
      ∫⁻ w in cthickening η A, ν (ball w ρ) := by
  apply measure_set_mul_le_lintegral_ball ν hA (cthickening η A) ρ
    (volume (ball (0 : Space d) η))
  intro z hz
  have hsub : ball z η ⊆ cthickening η A ∩ ball z ρ := by
    intro w hw
    refine ⟨mem_cthickening_of_dist_le w z _ A hz (mem_ball.mp hw).le, ?_⟩
    exact (mem_ball.mp hw).trans_le hηρ
  exact (volume_ball_center_eq z η).symm.le.trans (measure_mono hsub)

theorem H1UnitVolume.transition_ball_le {d : ℕ}
    {law : Parameters.FreshLaw d} {T : ℝ} (hH1 : H1UnitVolume law T)
    {n : ℕ} (hn : 1 ≤ n) (hT : (n : ℝ) ≤ T) (u w : Space d) :
    transitionLaw law n u (ball w (unitVolumeRadius d)) ≤
      sparseKernel d n u w := by
  rw [transitionLaw_apply _ _ _ measurableSet_ball]
  exact hH1 n hn hT u w

theorem H1UnitVolume.sparse_one_time_bound {d n : ℕ} (hd : 6 ≤ d)
    {law : Parameters.FreshLaw d} {T : ℝ} (hH1 : H1UnitVolume law T)
    (hn : 1 ≤ n) (hT : (n : ℝ) ≤ T) (u : Space d)
    [IsProbabilityMeasure (law u)]
    (A : Set (Space d)) (hA : MeasurableSet A)
    (hηρ : sparseEta d ≤ unitVolumeRadius d)
    {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (hmass : ∀ r : ℝ, R ≤ r →
      volume (cthickening (sparseEta d) A ∩ ball u r) ≤
        ENNReal.ofReal (M * r ^ ((d : ℝ) / 2))) :
    volume (ball (0 : Space d) (sparseEta d)) * transitionLaw law n u A ≤
      ENNReal.ofReal M *
        (ENNReal.ofReal (R ^ ((d : ℝ) / 2) * sparseTimeDecay d n) +
          2 * ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) / 2) *
            R ^ sparseRadialExponent d)) := by
  let : IsProbabilityMeasure (transitionLaw law n u) :=
    Measure.isProbabilityMeasure_map (measurable_pi_apply n).aemeasurable
  calc
    _ ≤ ∫⁻ w in cthickening (sparseEta d) A,
          transitionLaw law n u (ball w (unitVolumeRadius d)) :=
      sparse_ball_average_bound _ A hA hηρ
    _ ≤ ∫⁻ w in cthickening (sparseEta d) A, sparseKernel d n u w :=
      lintegral_mono (fun w => hH1.transition_ball_le hn hT u w)
    _ ≤ _ := sparseKernel_integral_le_growth hd u _ hR hM hmass

def sparseTimeExponent (d : ℕ) : ℝ := -(d : ℝ) / 4 + (d : ℝ) / 100

theorem sparse_sqrt_time_term {d n : ℕ} (hn : 1 ≤ n) :
    (Real.sqrt n) ^ ((d : ℝ) / 2) * sparseTimeDecay d n =
      (n : ℝ) ^ sparseTimeExponent d := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  unfold sparseTimeDecay sparseTimeExponent
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hnpos.le,
    ← Real.rpow_add hnpos]
  congr 1
  ring

theorem sparse_sqrt_radial_term {d n : ℕ} (hn : 1 ≤ n) :
    (Real.sqrt n) ^ sparseRadialExponent d =
      (n : ℝ) ^ sparseTimeExponent d := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hnpos.le]
  congr 1
  unfold sparseRadialExponent sparseTimeExponent
  ring

def sparseOneTimeFactor (d : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt (unitBallCoefficient d)) *
    (1 + 2 * ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) / 2)))

theorem H1UnitVolume.sparse_one_time_explicit {d n : ℕ} (hd : 6 ≤ d)
    {law : Parameters.FreshLaw d} {T : ℝ} (hH1 : H1UnitVolume law T)
    (hn : 1 ≤ n) (hT : (n : ℝ) ≤ T) (u : Space d)
    [IsProbabilityMeasure (law u)]
    (A : Set (Space d)) (hA : MeasurableSet A)
    (hηρ : sparseEta d ≤ unitVolumeRadius d)
    (hmass : ∀ r : ℝ, Real.sqrt n ≤ r →
      volume (cthickening (sparseEta d) A ∩ ball u r) ≤
        ENNReal.ofReal (Real.sqrt (unitBallCoefficient d) * r ^ ((d : ℝ) / 2))) :
    volume (ball (0 : Space d) (sparseEta d)) * transitionLaw law n u A ≤
      sparseOneTimeFactor d * ENNReal.ofReal ((n : ℝ) ^ sparseTimeExponent d) := by
  have hR : 0 < Real.sqrt (n : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hbase := hH1.sparse_one_time_bound hd hn hT u A hA hηρ hR
    (Real.sqrt_nonneg _) hmass
  rw [sparse_sqrt_time_term hn, sparse_sqrt_radial_term hn] at hbase
  apply hbase.trans_eq
  unfold sparseOneTimeFactor
  have hq : 0 ≤ (2 : ℝ) ^ ((d : ℝ) / 2) := by positivity
  have hp : 0 ≤ (n : ℝ) ^ sparseTimeExponent d := by positivity
  rw [ENNReal.ofReal_mul hq]
  ring

def sparseSummationExponent (d : ℕ) : ℝ := (d : ℝ) / 4 - (d : ℝ) / 100

theorem sparseSummationExponent_gt_one {d : ℕ} (hd : 6 ≤ d) :
    1 < sparseSummationExponent d := by
  have hdR : (6 : ℝ) ≤ d := by exact_mod_cast hd
  unfold sparseSummationExponent
  linarith

theorem sparse_time_sum_le {d N M : ℕ} (hd : 6 ≤ d) (hN : 1 ≤ N) :
    (N : ℝ) ^ sparseTimeExponent d +
      ∑ i ∈ Finset.range M, ((N + i + 1 : ℕ) : ℝ) ^ sparseTimeExponent d ≤
        (1 + 1 / (sparseSummationExponent d - 1)) *
          (N : ℝ) ^ (1 - sparseSummationExponent d) := by
  let b := sparseSummationExponent d
  have hb : 1 < b := sparseSummationExponent_gt_one hd
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hexp : sparseTimeExponent d = -b := by
    dsimp [b, sparseTimeExponent, sparseSummationExponent]
    ring
  rw [hexp]
  have hfirst : (N : ℝ) ^ (-b) ≤ (N : ℝ) ^ (1 - b) :=
    Real.rpow_le_rpow_of_exponent_le hNr (by linarith)
  have htail := rpow_tail_sum_le hb hN M
  calc
    _ ≤ (N : ℝ) ^ (1 - b) + (N : ℝ) ^ (1 - b) / (b - 1) := by
      apply add_le_add hfirst
      simpa only [Nat.add_comm N] using htail
    _ = _ := by dsimp [b]; ring

def sparseVisitWindow {d : ℕ} (A : Set (Space d)) (N M : ℕ) :
    Set (Path d) :=
  {v | v N ∈ A ∨ ∃ i ∈ Finset.range M, v (N + i + 1) ∈ A}

theorem mem_sparseVisitWindow_iff {d N M : ℕ}
    {A : Set (Space d)} {v : Path d} :
    v ∈ sparseVisitWindow A N M ↔
      ∃ n : ℕ, N ≤ n ∧ n ≤ N + M ∧ v n ∈ A := by
  constructor
  · intro hv
    rcases hv with hfirst | ⟨i, hi, hmem⟩
    · exact ⟨N, le_rfl, by omega, hfirst⟩
    · have hiM := Finset.mem_range.mp hi
      exact ⟨N + i + 1, by omega, by omega, hmem⟩
  · rintro ⟨n, hnlo, hnhi, hmem⟩
    by_cases heq : n = N
    · exact Or.inl (heq ▸ hmem)
    · refine Or.inr ⟨n - N - 1, Finset.mem_range.mpr (by omega), ?_⟩
      simpa only [show N + (n - N - 1) + 1 = n by omega] using hmem

theorem sparse_sqrt_time_ge {L : ℝ}
    {N n : ℕ} (hLN : L ^ 2 ≤ (N : ℝ)) (hNn : N ≤ n) :
    L ≤ Real.sqrt n := by
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hNnR : (N : ℝ) ≤ n := by exact_mod_cast hNn
  nlinarith [Real.sqrt_nonneg (n : ℝ), Real.sq_sqrt hn0]

/-- The sparse-set avoidance estimate on an arbitrary finite integer window, before dividing by the
positive volume of the averaging ball. -/
theorem H1UnitVolume.sparse_window_mass_bound {d N M : ℕ} (hd : 6 ≤ d)
    {law : Parameters.FreshLaw d} {T L : ℝ} (hH1 : H1UnitVolume law T)
    (hN : 1 ≤ N) (hLN : L ^ 2 ≤ (N : ℝ))
    (hT : ((N + M : ℕ) : ℝ) ≤ T) (u : Space d)
    [IsProbabilityMeasure (law u)]
    (A : Set (Space d)) (hA : MeasurableSet A)
    (hηρ : sparseEta d ≤ unitVolumeRadius d)
    (hmass : ∀ r : ℝ, L ≤ r →
      volume (cthickening (sparseEta d) A ∩ ball u r) ≤
        ENNReal.ofReal (Real.sqrt (unitBallCoefficient d) * r ^ ((d : ℝ) / 2))) :
    volume (ball (0 : Space d) (sparseEta d)) *
        law u (sparseVisitWindow A N M) ≤
      sparseOneTimeFactor d * ENNReal.ofReal
        ((1 + 1 / (sparseSummationExponent d - 1)) *
          (N : ℝ) ^ (1 - sparseSummationExponent d)) := by
  let m := volume (ball (0 : Space d) (sparseEta d))
  let E (n : ℕ) : Set (Path d) := (fun v : Path d => v n) ⁻¹' A
  have hevent : sparseVisitWindow A N M = E N ∪ ⋃ i ∈ Finset.range M, E (N + i + 1) := by
    ext v
    simp [sparseVisitWindow, E]
  have htime (n : ℕ) (hn : N ≤ n) (hnhi : n ≤ N + M) :
      m * law u (E n) ≤
        sparseOneTimeFactor d * ENNReal.ofReal ((n : ℝ) ^ sparseTimeExponent d) := by
    have hn1 : 1 ≤ n := by omega
    have hnT : (n : ℝ) ≤ T :=
      (by exact_mod_cast hnhi : (n : ℝ) ≤ (N + M : ℕ)).trans hT
    have hroot := sparse_sqrt_time_ge hLN hn
    have hgrowth (r : ℝ) (hr : Real.sqrt n ≤ r) := hmass r (hroot.trans hr)
    simpa only [m, E, transitionLaw_apply law n u hA] using
      hH1.sparse_one_time_explicit hd hn1 hnT u A hA hηρ hgrowth
  rw [hevent]
  have hUnion : law u (E N ∪ ⋃ i ∈ Finset.range M, E (N + i + 1)) ≤
      law u (E N) + ∑ i ∈ Finset.range M, law u (E (N + i + 1)) := by
    exact (measure_union_le _ _).trans
      (add_le_add le_rfl (measure_biUnion_finset_le _ _))
  calc
    _ ≤ m * (law u (E N) + ∑ i ∈ Finset.range M, law u (E (N + i + 1))) :=
      mul_le_mul_right hUnion _
    _ = m * law u (E N) + ∑ i ∈ Finset.range M, m * law u (E (N + i + 1)) := by
      rw [mul_add, Finset.mul_sum]
    _ ≤ sparseOneTimeFactor d * ENNReal.ofReal ((N : ℝ) ^ sparseTimeExponent d) +
        ∑ i ∈ Finset.range M,
          sparseOneTimeFactor d * ENNReal.ofReal
            (((N + i + 1 : ℕ) : ℝ) ^ sparseTimeExponent d) := by
      apply add_le_add (htime N le_rfl (by omega))
      apply Finset.sum_le_sum
      intro i hi
      have hiM := Finset.mem_range.mp hi
      exact htime _ (by omega) (by omega)
    _ = sparseOneTimeFactor d * ENNReal.ofReal
        ((N : ℝ) ^ sparseTimeExponent d +
          ∑ i ∈ Finset.range M,
            ((N + i + 1 : ℕ) : ℝ) ^ sparseTimeExponent d) := by
      rw [ENNReal.ofReal_add (by positivity : 0 ≤ (N : ℝ) ^ sparseTimeExponent d)
        (by positivity : 0 ≤ ∑ i ∈ Finset.range M,
          ((N + i + 1 : ℕ) : ℝ) ^ sparseTimeExponent d),
        ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity),
        mul_add, Finset.mul_sum]
    _ ≤ _ := mul_le_mul_right (ENNReal.ofReal_le_ofReal (sparse_time_sum_le hd hN)) _

def sparseAvoidanceExponent (d : ℕ) : ℝ :=
  -((d : ℝ) / 2 - 2 - (d : ℝ) / 50)

def sparseTailFactor (d : ℕ) : ℝ :=
  1 + 1 / (sparseSummationExponent d - 1)

def sparseAvoidanceConstant (d : ℕ) : ℝ≥0∞ :=
  sparseOneTimeFactor d * ENNReal.ofReal (sparseTailFactor d) /
    volume (ball (0 : Space d) (sparseEta d))

def sparseAvoidanceConstantReal (d : ℕ) : ℝ :=
  (Real.sqrt (unitBallCoefficient d) *
    (1 + 2 * (2 : ℝ) ^ ((d : ℝ) / 2)) * sparseTailFactor d) /
      (unitBallCoefficient d * sparseEta d ^ d)

theorem sparseEta_ball_volume {d : ℕ} (hd : 0 < d) :
    volume (ball (0 : Space d) (sparseEta d)) =
      ENNReal.ofReal (unitBallCoefficient d * sparseEta d ^ d) := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [EuclideanSpace.volume_ball, Fintype.card_fin]
  change ENNReal.ofReal (sparseEta d) ^ d *
    ENNReal.ofReal (unitBallCoefficient d) = _
  rw [← ENNReal.ofReal_pow (sparseEta_pos hd).le,
    ← ENNReal.ofReal_mul (pow_nonneg (sparseEta_pos hd).le d)]
  congr 1
  ring

theorem sparseAvoidanceConstant_eq_ofReal {d : ℕ} (hd : 6 ≤ d) :
    sparseAvoidanceConstant d = ENNReal.ofReal (sparseAvoidanceConstantReal d) := by
  have hκ : 0 < unitBallCoefficient d := unitBallCoefficient_pos d
  have hη : 0 < sparseEta d := sparseEta_pos (by omega)
  have hq : 0 ≤ (2 : ℝ) ^ ((d : ℝ) / 2) := by positivity
  have htail : 0 ≤ sparseTailFactor d := by
    have hb := sparseSummationExponent_gt_one hd
    unfold sparseTailFactor
    positivity
  have hnum : 0 ≤ Real.sqrt (unitBallCoefficient d) *
      (1 + 2 * (2 : ℝ) ^ ((d : ℝ) / 2)) := by positivity
  have hden : 0 < unitBallCoefficient d * sparseEta d ^ d := by positivity
  have hfac : (1 : ℝ≥0∞) + 2 * ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) / 2)) =
      ENNReal.ofReal (1 + 2 * (2 : ℝ) ^ ((d : ℝ) / 2)) := by
    rw [ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1) (by positivity),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  unfold sparseAvoidanceConstant sparseAvoidanceConstantReal sparseOneTimeFactor
  rw [sparseEta_ball_volume (by omega), hfac,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_mul hnum,
    ENNReal.ofReal_div_of_pos hden]

theorem sparse_N_power_le_L {d N : ℕ} (hd : 6 ≤ d)
    {L : ℝ} (hL : 0 < L) (hLN : L ^ 2 ≤ (N : ℝ)) :
    (N : ℝ) ^ (1 - sparseSummationExponent d) ≤
      L ^ sparseAvoidanceExponent d := by
  have hb := sparseSummationExponent_gt_one hd
  have hpow := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < L ^ 2)
    hLN (by linarith : 1 - sparseSummationExponent d ≤ 0)
  have he : (2 : ℝ) * (1 - sparseSummationExponent d) =
      sparseAvoidanceExponent d := by
    unfold sparseSummationExponent sparseAvoidanceExponent
    ring
  calc
    _ ≤ (L ^ 2) ^ (1 - sparseSummationExponent d) := hpow
    _ = L ^ sparseAvoidanceExponent d := by
      rw [← Real.rpow_natCast L 2,
        ← Real.rpow_mul hL.le]
      simpa only [Nat.cast_ofNat] using congrArg (fun x : ℝ => L ^ x) he

/-- The sparse-set avoidance estimate for a finite integer window.  The constant is explicit in `d`
and uses no dimensional big-O or existential prefactor. -/
theorem H1UnitVolume.sparse_set_avoidance {d N M : ℕ} (hd : 6 ≤ d)
    {law : Parameters.FreshLaw d} {T L : ℝ} (hH1 : H1UnitVolume law T)
    (hN : 1 ≤ N) (hL : 0 < L) (hLN : L ^ 2 ≤ (N : ℝ))
    (hT : ((N + M : ℕ) : ℝ) ≤ T) (u : Space d)
    [IsProbabilityMeasure (law u)]
    (A : Set (Space d)) (hA : MeasurableSet A)
    (hmass : ∀ r : ℝ, L ≤ r →
      volume (cthickening (sparseEta d) A ∩ ball u r) ≤
        ENNReal.ofReal (Real.sqrt (unitBallCoefficient d) * r ^ ((d : ℝ) / 2))) :
    law u (sparseVisitWindow A N M) ≤
      sparseAvoidanceConstant d * ENNReal.ofReal (L ^ sparseAvoidanceExponent d) := by
  let m := volume (ball (0 : Space d) (sparseEta d))
  have hm0 : m ≠ 0 :=
    (measure_ball_pos volume (0 : Space d) (sparseEta_pos (by omega))).ne'
  have hmTop : m ≠ ∞ := measure_ball_lt_top.ne
  have htail0 : 0 ≤ sparseTailFactor d := by
    have hb := sparseSummationExponent_gt_one hd
    unfold sparseTailFactor
    positivity
  have hpower := sparse_N_power_le_L hd hL hLN
  have hbase := hH1.sparse_window_mass_bound hd hN
    hLN hT u A hA (sparseEta_le_unitVolumeRadius (by omega)) hmass
  have hbound : m * law u (sparseVisitWindow A N M) ≤
      sparseOneTimeFactor d * ENNReal.ofReal
        (sparseTailFactor d * L ^ sparseAvoidanceExponent d) := by
    apply hbase.trans
    apply mul_le_mul_right
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left hpower htail0
  calc
    law u (sparseVisitWindow A N M) ≤
        (sparseOneTimeFactor d * ENNReal.ofReal (sparseTailFactor d) *
          ENNReal.ofReal (L ^ sparseAvoidanceExponent d)) / m := by
      apply (ENNReal.le_div_iff_mul_le (Or.inl hm0) (Or.inl hmTop)).2
      rw [ENNReal.ofReal_mul htail0] at hbound
      simpa only [mul_comm, mul_left_comm, mul_assoc] using hbound
    _ = _ := by
      unfold sparseAvoidanceConstant
      simp only [div_eq_mul_inv]
      ac_rfl

/-- The real-horizon sparse-set avoidance estimate, with `N = ceil(L²)` and all integer
times `n ≤ T`.  The hypothesis is precisely the sparse volume bound on the
`η_d`-neighborhood. -/
theorem H1UnitVolume.sparse_set_avoidance_real_horizon {d : ℕ} (hd : 6 ≤ d)
    {law : Parameters.FreshLaw d} {T L : ℝ} (hH1 : H1UnitVolume law T)
    (hL : (3 / 10 : ℝ) * Real.sqrt d < L) (hLT : L ^ 2 ≤ T) (u : Space d)
    [IsProbabilityMeasure (law u)]
    (A : Set (Space d)) (hA : MeasurableSet A)
    (hmass : ∀ r : ℝ, L ≤ r →
      volume (cthickening (sparseEta d) A ∩ ball u r) ≤
        ENNReal.ofReal (Real.sqrt (unitBallCoefficient d) * r ^ ((d : ℝ) / 2))) :
    law u {v | ∃ n : ℕ, L ^ 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ T ∧ v n ∈ A} ≤
      ENNReal.ofReal (sparseAvoidanceConstantReal d) *
        ENNReal.ofReal (L ^ sparseAvoidanceExponent d) := by
  let N : ℕ := ⌈L ^ 2⌉₊
  let H : ℕ := ⌊T⌋₊
  have hL0 : 0 < L :=
    lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ (3 / 10 : ℝ) * Real.sqrt d) hL
  have hLN : L ^ 2 ≤ (N : ℝ) := Nat.le_ceil _
  have hN1 : 1 ≤ N := Nat.one_le_ceil_iff.mpr (sq_pos_of_pos hL0)
  have hT0 : 0 ≤ T := (sq_nonneg L).trans hLT
  have hHT : (H : ℝ) ≤ T := Nat.floor_le hT0
  have hevent : {v : Path d | ∃ n : ℕ, L ^ 2 ≤ (n : ℝ) ∧
      (n : ℝ) ≤ T ∧ v n ∈ A} =
      {v | ∃ n : ℕ, N ≤ n ∧ n ≤ H ∧ v n ∈ A} := by
    ext v
    constructor
    · rintro ⟨n, hnL, hnT, hnA⟩
      exact ⟨n, Nat.ceil_le.mpr hnL, Nat.le_floor hnT, hnA⟩
    · rintro ⟨n, hnN, hnH, hnA⟩
      refine ⟨n, ?_, ?_, hnA⟩
      · exact hLN.trans (by exact_mod_cast hnN)
      · exact (by exact_mod_cast hnH : (n : ℝ) ≤ (H : ℝ)).trans hHT
  by_cases hNH : N ≤ H
  · have heq : {v : Path d | ∃ n : ℕ, N ≤ n ∧ n ≤ H ∧ v n ∈ A} =
        sparseVisitWindow A N (H - N) := by
      ext v
      simp only [mem_ofPred_eq, mem_sparseVisitWindow_iff, Nat.add_sub_of_le hNH]
    rw [hevent, heq, ← sparseAvoidanceConstant_eq_ofReal hd]
    exact hH1.sparse_set_avoidance hd hN1 hL0 hLN
      (by simpa only [Nat.add_sub_of_le hNH] using hHT) u A hA hmass
  · have hempty : {v : Path d | ∃ n : ℕ, N ≤ n ∧ n ≤ H ∧ v n ∈ A} = ∅ := by
      ext v
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨n, hnN, hnH, _⟩
      exact hNH (hnN.trans hnH)
    rw [hevent, hempty]
    simp

theorem sparseAvoidanceExponent_le_neg_third {d : ℕ} (hd : 6 ≤ d) :
    sparseAvoidanceExponent d ≤ -(1 / 3 : ℝ) := by
  have hdR : (6 : ℝ) ≤ d := by exact_mod_cast hd
  unfold sparseAvoidanceExponent
  linarith

theorem H1UnitVolume.sparse_set_avoidance_one_third {d : ℕ} (hd : 6 ≤ d)
    {law : Parameters.FreshLaw d} {T L : ℝ} (hH1 : H1UnitVolume law T)
    (hL : (3 / 10 : ℝ) * Real.sqrt d < L) (hLT : L ^ 2 ≤ T) (u : Space d)
    [IsProbabilityMeasure (law u)]
    (A : Set (Space d)) (hA : MeasurableSet A)
    (hmass : ∀ r : ℝ, L ≤ r →
      volume (cthickening (sparseEta d) A ∩ ball u r) ≤
        ENNReal.ofReal (Real.sqrt (unitBallCoefficient d) * r ^ ((d : ℝ) / 2))) :
    law u {v | ∃ n : ℕ, L ^ 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ T ∧ v n ∈ A} ≤
      ENNReal.ofReal (sparseAvoidanceConstantReal d) *
        ENNReal.ofReal (L ^ (-(1 / 3 : ℝ))) := by
  have hL0 : 0 < L :=
    lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ (3 / 10 : ℝ) * Real.sqrt d) hL
  by_cases hL1 : 1 ≤ L
  · exact (hH1.sparse_set_avoidance_real_horizon hd hL hLT u A hA hmass).trans
      (mul_le_mul_right (ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_exponent_le hL1
          (sparseAvoidanceExponent_le_neg_third hd))) _)
  · have hLle : L ≤ 1 := (lt_of_not_ge hL1).le
    have hp : 1 ≤ L ^ (-(1 / 3 : ℝ)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hL0 hLle (by norm_num)
    by_cases hT1 : 1 ≤ T
    · let H : ℕ := ⌊T⌋₊
      have hH : 1 ≤ H := Nat.le_floor (by simpa using hT1)
      have hHT : (H : ℝ) ≤ T := Nat.floor_le (by linarith)
      have hsub :
          {v : Path d | ∃ n : ℕ, L ^ 2 ≤ (n : ℝ) ∧
            (n : ℝ) ≤ T ∧ v n ∈ A} ⊆ sparseVisitWindow A 1 (H - 1) := by
        rintro v ⟨n, hnL, hnT, hnA⟩
        have hn0 : 0 < n := by
          exact_mod_cast (sq_pos_of_pos hL0).trans_le hnL
        apply mem_sparseVisitWindow_iff.mpr
        refine ⟨n, hn0, ?_, hnA⟩
        simpa only [Nat.add_sub_of_le hH] using (Nat.le_floor hnT : n ≤ H)
      have hbase := hH1.sparse_set_avoidance (N := 1) (M := H - 1) (L := 1)
        hd (by omega) (by norm_num) (by norm_num)
        (by simpa only [Nat.add_sub_of_le hH] using hHT) u A hA
        (fun r hr => hmass r (hLle.trans hr))
      rw [sparseAvoidanceConstant_eq_ofReal hd] at hbase
      calc
        _ ≤ law u (sparseVisitWindow A 1 (H - 1)) := measure_mono hsub
        _ ≤ ENNReal.ofReal (sparseAvoidanceConstantReal d) := by simpa using hbase
        _ = ENNReal.ofReal (sparseAvoidanceConstantReal d) *
            ENNReal.ofReal (1 : ℝ) := by simp
        _ ≤ _ := mul_le_mul_right (ENNReal.ofReal_le_ofReal hp) _
    · have hempty :
          {v : Path d | ∃ n : ℕ, L ^ 2 ≤ (n : ℝ) ∧
            (n : ℝ) ≤ T ∧ v n ∈ A} = ∅ := by
        ext v
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨n, hnL, hnT, _⟩
        have hn0 : 0 < n := by
          exact_mod_cast (sq_pos_of_pos hL0).trans_le hnL
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
        exact hT1 (hn1.trans hnT)
      rw [hempty]
      simp

/-- Both powers remain probability bounds when the new cutoff allows `L < 1`;
their order reverses there, so the manuscript uses their minimum. -/
theorem H1UnitVolume.sparse_set_avoidance_min {d : ℕ} (hd : 6 ≤ d)
    {law : Parameters.FreshLaw d} {T L : ℝ} (hH1 : H1UnitVolume law T)
    (hL : (3 / 10 : ℝ) * Real.sqrt d < L) (hLT : L ^ 2 ≤ T) (u : Space d)
    [IsProbabilityMeasure (law u)]
    (A : Set (Space d)) (hA : MeasurableSet A)
    (hmass : ∀ r : ℝ, L ≤ r →
      volume (cthickening (sparseEta d) A ∩ ball u r) ≤
        ENNReal.ofReal (Real.sqrt (unitBallCoefficient d) * r ^ ((d : ℝ) / 2))) :
    law u {v | ∃ n : ℕ, L ^ 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ T ∧ v n ∈ A} ≤
      ENNReal.ofReal (sparseAvoidanceConstantReal d) *
        ENNReal.ofReal (min (L ^ sparseAvoidanceExponent d) (L ^ (-(1 / 3 : ℝ)))) := by
  by_cases hp : L ^ sparseAvoidanceExponent d ≤ L ^ (-(1 / 3 : ℝ))
  · rw [min_eq_left hp]
    exact hH1.sparse_set_avoidance_real_horizon hd hL hLT u A hA hmass
  · rw [min_eq_right (le_of_not_ge hp)]
    exact hH1.sparse_set_avoidance_one_third hd hL hLT u A hA hmass

/-- Pointwise form of the conditional random-obstacle assertion: after fixing
an independent obstacle realization, the same deterministic bound applies. -/
theorem H1UnitVolume.sparse_random_set_pointwise {d : ℕ} (hd : 6 ≤ d)
    {law : Parameters.FreshLaw d} {T L : ℝ} (hH1 : H1UnitVolume law T)
    (hL : (3 / 10 : ℝ) * Real.sqrt d < L) (hLT : L ^ 2 ≤ T) (u : Space d)
    [IsProbabilityMeasure (law u)] {Ω : Type*}
    (A : Ω → Set (Space d)) (hA : ∀ ω, MeasurableSet (A ω))
    (hmass : ∀ ω r, L ≤ r →
      volume (cthickening (sparseEta d) (A ω) ∩ ball u r) ≤
        ENNReal.ofReal (Real.sqrt (unitBallCoefficient d) * r ^ ((d : ℝ) / 2)))
    (ω : Ω) :
    law u {v | ∃ n : ℕ, L ^ 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ T ∧ v n ∈ A ω} ≤
      ENNReal.ofReal (sparseAvoidanceConstantReal d) *
      ENNReal.ofReal (L ^ sparseAvoidanceExponent d) :=
  hH1.sparse_set_avoidance_real_horizon hd hL hLT u (A ω) (hA ω) (hmass ω)

/-- Product-law form of the independent random-obstacle extension.  The
independence is represented by the product measure `μ.prod (law u)`. -/
theorem H1UnitVolume.sparse_independent_obstacle_product {d : ℕ} (hd : 6 ≤ d)
    {law : Parameters.FreshLaw d} {T L : ℝ} (hH1 : H1UnitVolume law T)
    (hL : (3 / 10 : ℝ) * Real.sqrt d < L) (hLT : L ^ 2 ≤ T) (u : Space d)
    [IsProbabilityMeasure (law u)]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → Set (Space d))
    (hgraph : MeasurableSet {p : Ω × Space d | p.2 ∈ A p.1})
    (hmass : ∀ ω r, L ≤ r →
      volume (cthickening (sparseEta d) (A ω) ∩ ball u r) ≤
        ENNReal.ofReal (Real.sqrt (unitBallCoefficient d) * r ^ ((d : ℝ) / 2))) :
    (μ.prod (law u))
      {p : Ω × Path d | ∃ n : ℕ, L ^ 2 ≤ (n : ℝ) ∧
        (n : ℝ) ≤ T ∧ p.2 n ∈ A p.1} ≤
      ENNReal.ofReal (sparseAvoidanceConstantReal d) *
        ENNReal.ofReal (L ^ sparseAvoidanceExponent d) := by
  let E (n : ℕ) : Set (Ω × Path d) :=
    {p | p.2 n ∈ A p.1}
  have hE (n : ℕ) : MeasurableSet (E n) :=
    hgraph.preimage (measurable_fst.prodMk
      ((measurable_pi_apply n).comp measurable_snd))
  let B : Set (Ω × Path d) :=
    {p | ∃ n : ℕ, L ^ 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ T ∧ p.2 n ∈ A p.1}
  have hB : MeasurableSet B := by
    have heq : B = ⋃ n : ℕ,
        if L ^ 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ T then E n else ∅ := by
      ext p
      simp only [B, E, mem_ofPred_eq, mem_iUnion]
      constructor
      · rintro ⟨n, hnL, hnT, hnA⟩
        exact ⟨n, by simp [hnL, hnT, hnA]⟩
      · rintro ⟨n, hn⟩
        split_ifs at hn with ht
        · exact ⟨n, ht.1, ht.2, hn⟩
        · exact False.elim hn
    rw [heq]
    apply MeasurableSet.iUnion
    intro n
    split_ifs
    · exact hE n
    · exact MeasurableSet.empty
  have hA (ω : Ω) : MeasurableSet (A ω) :=
    hgraph.preimage measurable_prodMk_left
  calc
    (μ.prod (law u)) B = ∫⁻ ω, law u (Prod.mk ω ⁻¹' B) ∂μ := Measure.prod_apply hB
    _ ≤ ∫⁻ _ω, ENNReal.ofReal (sparseAvoidanceConstantReal d) *
        ENNReal.ofReal (L ^ sparseAvoidanceExponent d) ∂μ := by
      apply lintegral_mono
      intro ω
      change law u {v | ∃ n : ℕ, L ^ 2 ≤ (n : ℝ) ∧
        (n : ℝ) ≤ T ∧ v n ∈ A ω} ≤ _
      exact hH1.sparse_random_set_pointwise hd hL hLT u A hA hmass ω
    _ = _ := by simp

end Capacity
