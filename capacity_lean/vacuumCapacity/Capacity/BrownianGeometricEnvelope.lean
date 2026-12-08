import Capacity.BrownianFamilyBlocks
import Capacity.GeometricBlockProbability
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A linear envelope for the whole vector Brownian path, with an
arbitrarily small power loss. Geometric times and probabilities are derived. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace Capacity

variable {ι Ω : Type*} [Fintype ι] {B : ι → ℝ≥0 → Ω → ℝ}

/-- A squared-radius envelope with a small intercept and a linear slope. -/
def brownianLinearEnvelope (B : ι → ℝ≥0 → Ω → ℝ) (b v : ℝ) (T : ℝ≥0) : Set Ω :=
  {ω | ∀ s ∈ Icc 0 T, (∑ i, (B i s ω) ^ 2) ≤ b + v * s}

/-- The whole-time envelope is measurable from its coordinate observations.
This also applies in the sigma algebra of the complementary future path. -/
theorem brownianLinearEnvelope_measurable [MeasurableSpace Ω]
    (hcont : ∀ i ω, Continuous (fun s ↦ B i s ω)) (T : ℝ≥0)
    (hBm : ∀ i s, s ≤ T → Measurable (B i s)) (b v : ℝ) :
    MeasurableSet (brownianLinearEnvelope B b v T) := by
  let : Nonempty (Icc (0 : ℝ≥0) T) := ⟨⟨0, le_rfl, zero_le⟩⟩
  let Y : Icc (0 : ℝ≥0) T → Ω → ℝ := fun s ω ↦ (∑ i, (B i s ω) ^ 2) - b - v * s
  have heq : brownianLinearEnvelope B b v T =
      ⋂ n : ℕ, {ω | ∃ s, 1 / ((n : ℝ) + 1) ≤ Y s ω}ᶜ := by
    ext ω
    simp only [brownianLinearEnvelope, mem_ofPred_eq, mem_iInter, mem_compl_iff]
    constructor
    · intro h n hn
      obtain ⟨s, hs⟩ := hn
      have hu := h s s.2
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      dsimp [Y] at hs
      linarith
    · intro h s hs
      by_contra hn
      have hpos : 0 < Y ⟨s, hs⟩ ω := by
        dsimp [Y]
        linarith [lt_of_not_ge hn]
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      exact h n ⟨⟨s, hs⟩, hn.le⟩
  rw [heq]
  apply MeasurableSet.iInter
  intro n
  apply MeasurableSet.compl
  apply measurable_exists_ge_compact Y
  · intro ω
    exact ((continuous_finsetSum _ fun i _ ↦
      ((hcont i ω).comp continuous_subtype_val).pow 2).sub continuous_const).sub
      (continuous_const.mul (NNReal.continuous_coe.comp continuous_subtype_val))
  · intro s
    exact ((Finset.measurable_sum _ fun i _ ↦ (hBm i s s.2.2).pow_const 2).sub_const b).sub_const _

theorem brownianFamilyBlocks_mem_iff (t : ℕ → ℝ≥0) (M : ℝ) (k : ℕ) (ω : Ω) :
    ω ∈ brownianFamilyBlocks B t M k ↔ ∀ j < k,
      ω ∉ brownianFamilySquareMaxEvent (fun i s ω ↦ B i (t j + s) ω - B i (t j) ω)
        (t (j + 1) - t j) (M * Fintype.card ι * ((t (j + 1) - t j : ℝ≥0) : ℝ)) := by
  induction k with
  | zero => simp [brownianFamilyBlocks]
  | succ k ih =>
    simp only [brownianFamilyBlocks, mem_inter_iff, mem_compl_iff, ih,
      Nat.lt_succ_iff_lt_or_eq, or_imp, forall_and, forall_eq]

/-- Actual geometric block successes force the complete linear envelope.
This is a deterministic implication, including the first and final times. -/
theorem brownian_geometric_blocks_imply_envelope {a : ℝ≥0} (ha : 0 < a)
    {M : ℝ} (hM : 0 ≤ M) {k : ℕ} {ω : Ω}
    (hzero : ∀ i, B i 0 ω = 0)
    (hω : ω ∈ brownianFamilyBlocks B (geometricBlockTime a) M k)
    {T : ℝ≥0} (hT : T ≤ geometricBlockTime a k) :
    ω ∈ brownianLinearEnvelope B (M * Fintype.card ι * a) (16 * M * Fintype.card ι) T := by
  classical
  let X : ℝ≥0 → EuclideanSpace ℝ ι := fun s ↦ WithLp.toLp 2 (fun i ↦ B i s ω)
  let β : ℝ := M * Fintype.card ι
  let A := Real.sqrt (β * (a : ℝ))
  have hβ : 0 ≤ β := mul_nonneg hM (Nat.cast_nonneg _)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hscale : A ^ 2 = β * (a : ℝ) := Real.sq_sqrt (mul_nonneg hβ a.coe_nonneg)
  have hz : X 0 = 0 := by ext i; simp [X, hzero]
  have hall := (brownianFamilyBlocks_mem_iff (geometricBlockTime a) M k ω).mp hω
  have hblocks : ∀ j < k, ∀ s ≤ a * 4 ^ j,
      ‖X (geometricBlockTime a j + s) - X (geometricBlockTime a j)‖ ≤ A * 2 ^ j := by
    intro j hj s hs
    have hsum : (∑ i, (B i (geometricBlockTime a j + s) ω - B i (geometricBlockTime a j) ω) ^ 2) <
        M * Fintype.card ι * ((geometricBlockTime a (j + 1) - geometricBlockTime a j : ℝ≥0) : ℝ) := by
      apply lt_of_not_ge
      intro hcontra
      apply hall j hj
      exact ⟨s, ⟨zero_le, by simpa only [geometricBlockTime_increment] using hs⟩, hcontra⟩
    rw [geometricBlockTime_increment, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat] at hsum
    have hnorm : ‖X (geometricBlockTime a j + s) - X (geometricBlockTime a j)‖ ^ 2 <
        β * (a : ℝ) * 4 ^ j := by
      simpa [EuclideanSpace.real_norm_sq_eq, X, β, mul_assoc] using hsum
    have hpow : ((2 : ℝ) ^ j) ^ 2 = (4 : ℝ) ^ j := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    have heq : (A * 2 ^ j) ^ 2 = β * (a : ℝ) * 4 ^ j := by
      rw [mul_pow, hscale, hpow]
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hA (pow_nonneg (by norm_num) _))).mp
    rw [heq]
    exact hnorm.le
  intro s hs
  have h := geometric_blocks_envelope ha hA hβ hscale hz hblocks s (hs.2.trans hT)
  simpa [EuclideanSpace.real_norm_sq_eq, X, β, mul_assoc] using h

variable [DecidableEq ι] [Nonempty ι] [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- The linear transverse envelope with an explicit power probability.
The only additional premises are numerical and can be discharged uniformly
for any eta>0 by `geometric_probability_parameter`. -/
theorem brownian_geometric_envelope_lower
    (hB : IsBrownianFamily B P) (hBm : ∀ i s, Measurable (B i s))
    {a : ℝ≥0} (ha : 0 < a) (T : ℝ≥0) {M η : ℝ} (hM : 1 ≤ M) (hη : 0 ≤ η)
    (hq : (4 : ℝ) ^ (-η) ≤ 1 - 1 / M) :
    (4 : ℝ) ^ (-η) * (1 + 3 * (T : ℝ) / a) ^ (-η) ≤
      P.real (brownianLinearEnvelope B (M * Fintype.card ι * a) (16 * M * Fintype.card ι) T) := by
  have : IsProbabilityMeasure P := hB.gaussian.isProbabilityMeasure
  obtain ⟨k, _, hcover, hprob⟩ := geometric_cover_probability ha T hη hq
  have hblocks := brownian_family_blocks_lower_ae hB hBm (geometricBlockTime a)
    (geometricBlockTime_strictMono ha) hM k
  have hz : ∀ᵐ ω ∂P, ∀ i, B i 0 ω = 0 := ae_all_iff.mpr
    (fun i ↦ (hB.coordinate i).toIsPreBrownianReal.eval_zero_ae_eq_zero)
  have hsub : (brownianFamilyBlocks B (geometricBlockTime a) M k : Set Ω) ≤ᵐ[P]
      brownianLinearEnvelope B (M * Fintype.card ι * a) (16 * M * Fintype.card ι) T := by
    filter_upwards [hz] with ω hzero hω
    exact brownian_geometric_blocks_imply_envelope ha (le_trans zero_le_one hM) hzero hω hcover
  have hm : P.real (brownianFamilyBlocks B (geometricBlockTime a) M k) ≤
      P.real (brownianLinearEnvelope B (M * Fintype.card ι * a) (16 * M * Fintype.card ι) T) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  exact hprob.trans (hblocks.trans hm)

universe u v

/-- A fixed, dimension-independent budget gives any prescribed positive
power exponent. No block estimate or independence premise remains. -/
theorem brownian_transverse_envelope_uniform {η : ℝ} (hη : 0 < η) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ {ι : Type u} {Ω : Type v} [Fintype ι] [Nonempty ι]
      [DecidableEq ι] [MeasurableSpace Ω] {P : Measure Ω} {B : ι → ℝ≥0 → Ω → ℝ},
      IsBrownianFamily B P → (∀ i s, Measurable (B i s)) →
      ∀ {a : ℝ≥0}, 0 < a → ∀ T : ℝ≥0,
        (4 : ℝ) ^ (-η) * (1 + 3 * (T : ℝ) / a) ^ (-η) ≤
          P.real (brownianLinearEnvelope B (M * Fintype.card ι * a)
            (16 * M * Fintype.card ι) T) := by
  obtain ⟨M, hM, hq⟩ := geometric_probability_parameter hη
  refine ⟨M, hM, ?_⟩
  intro ι Ω _ _ _ _ P B hB hBm a ha T
  exact brownian_geometric_envelope_lower hB hBm ha T hM hη.le hq

end Capacity
