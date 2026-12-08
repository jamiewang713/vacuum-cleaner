import Capacity.BrownianIntegerOscillation
import Capacity.BrownianCouplingTransfer

/-! The last, variance-replacement step of once.pdf, Lemma 4.6.
Changing the diffusivity costs its absolute error times a Brownian maximum.
The Brownian exceptional probability is proved here, while the cleaner's
variance-stabilization estimate is not assumed or asserted by this file.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Metric
open scoped Classical ENNReal NNReal

namespace Capacity

theorem StandardBrownianMotion.zero_ae {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → Space d}
    (hB : StandardBrownianMotion B P) : ∀ᵐ ω ∂P, B 0 ω = 0 := by
  have hfamily := brownian_family_of_euclidean hB.gaussian hB.mean
    hB.covariance hB.continuous_paths
  have hz : ∀ᵐ ω ∂P, ∀ i : Fin d, B 0 ω i = 0 :=
    ae_all_iff.mpr fun i => (hfamily.coordinate i).toIsPreBrownianReal.eval_zero_ae_eq_zero
  filter_upwards [hz] with ω hω
  ext i
  exact hω i

theorem StandardBrownianMotion.integer_max_tail {d : ℕ} (hd : 0 < d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → Space d} (hB : StandardBrownianMotion B P)
    {H : ℕ} (hH : 0 < H) {M : ℝ} (hM : 0 < M) :
    P {ω | ∃ s : ℕ, s ≤ H ∧ M < ‖B s ω‖} ≤
      ENNReal.ofReal (2 * (d : ℝ) * (H + 1 : ℕ) *
        Real.exp (-((M / d) ^ 2 / (2 * H)))) := by
  apply le_trans (measure_mono_ae ?_) (hB.integer_increment_tail hd 0 hH hM)
  filter_upwards [hB.zero_ae] with ω hω
  rintro ⟨s, hs, h⟩
  exact ⟨s, hs, by simpa only [zero_add, hω, sub_zero] using h⟩

universe u

def BrownianCleanerCoupling.withDiffusivity {d : ℕ}
    {law : Parameters.FreshLaw d} {start : Space d}
    (q : BrownianCleanerCoupling.{u} law start) (σ : ℝ) (hσ : 0 < σ) :
    BrownianCleanerCoupling.{u} law start := {q with σ := σ, sigma_pos := hσ}

/-- Diffusivity replacement on the same coupling space. It neither changes
the cleaner's law nor couples two previously unrelated Brownian motions. -/
theorem BrownianCleanerCoupling.withDiffusivity_bad_le {d : ℕ} (hd : 0 < d)
    {law : Parameters.FreshLaw d} {start : Space d}
    (q : BrownianCleanerCoupling.{u} law start) {σ δ M : ℝ}
    (hσ : 0 < σ) (hδ : |σ - q.σ| ≤ δ) (hM : 0 < M)
    {H : ℕ} (hH : 0 < H) (e : ℕ → ℝ) :
    (q.withDiffusivity σ hσ).μ
      ((q.withDiffusivity σ hσ).bad H (fun s => e s + δ * M)) ≤
      q.μ (q.bad H e) + ENNReal.ofReal (2 * (d : ℝ) * (H + 1 : ℕ) *
        Real.exp (-((M / d) ^ 2 / (2 * H)))) := by
  have hB : StandardBrownianMotion q.B q.μ :=
    ⟨q.brownian_measurable, q.gaussian, q.mean, q.covariance, q.continuous_paths⟩
  have hsub : (q.withDiffusivity σ hσ).bad H (fun s => e s + δ * M) ⊆
      q.bad H e ∪ {ω | ∃ s : ℕ, s ≤ H ∧ M < ‖q.B s ω‖} := by
    rintro ω ⟨s, hs, hbad⟩
    by_cases he : e s < dist (q.W ω s) (start + q.σ • q.B s ω)
    · exact Or.inl ⟨s, hs, he⟩
    by_cases hb : M < ‖q.B s ω‖
    · exact Or.inr ⟨s, hs, hb⟩
    exfalso
    have htri := dist_triangle (q.W ω s) (start + q.σ • q.B s ω)
      (start + σ • q.B s ω)
    have hdist : dist (start + q.σ • q.B s ω) (start + σ • q.B s ω) =
        |σ - q.σ| * ‖q.B s ω‖ := by
      rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul,
        Real.norm_eq_abs, abs_sub_comm]
    rw [hdist] at htri
    have hmul := mul_le_mul hδ (le_of_not_gt hb) (norm_nonneg _)
      ((abs_nonneg _).trans hδ)
    change e s + δ * M < dist (q.W ω s) (start + σ • q.B s ω) at hbad
    linarith [le_of_not_gt he]
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add le_rfl (hB.integer_max_tail hd hH hM)))

theorem abs_diffusivity_sub_le_of_variance_error {σ τ δ a : ℝ}
    (ha : 0 < a) (hsum : a ≤ σ + τ) (hvar : |σ ^ 2 - τ ^ 2| ≤ δ) :
    |σ - τ| ≤ δ / a := by
  have he : |σ ^ 2 - τ ^ 2| = |σ - τ| * (σ + τ) := by
    rw [show σ ^ 2 - τ ^ 2 = (σ - τ) * (σ + τ) by ring,
      abs_mul, abs_of_pos (ha.trans_le hsum)]
  apply (le_div_iff₀ ha).mpr
  exact (mul_le_mul_of_nonneg_left hsum (abs_nonneg _)).trans (by rwa [← he])

end Capacity
