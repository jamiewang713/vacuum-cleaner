import Capacity.IndependentBlockBrownian
import Capacity.H2StrictConcatenation
import Capacity.TruncatedVarianceNondegenerate

/-! Finite-horizon Brownian coupling from strict smaller-scale induction.

This is an explicit quantitative reduction: the concatenation contribution,
KMT contribution, block excursion probability, and Brownian oscillation
contribution are all displayed. The covariance is derived from Poisson
rotation invariance. The scalar normalization `σ² m = v_R(m)` is exact.

This file does not assert the final simplified power-law rate or a uniform
nondegenerate diffusivity. Those require variance stabilization and the
diffusive excursion estimate of once.pdf, Section 4.1--4.2.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped Classical ENNReal Topology

namespace Capacity

theorem brownianCoupling_of_blockConcatenation {d : ℕ} (hd : 0 < d)
    {law : Parameters.FreshLaw d} (ν : Measure (Path d)) [IsProbabilityMeasure ν]
    (hzero : ∀ᵐ w ∂ν, w 0 = 0) (start : Space d)
    (γ : Measure (Path d × (ℕ → Path d))) [IsProbabilityMeasure γ]
    (hactual : γ.map Prod.fst = law start) (hblocks : γ.map Prod.snd = iidPathBlocks ν)
    {K m : ℕ} (hK : 0 < K) (hm : 0 < m)
    {C σ R b x a : ℝ} {ε : ℝ≥0∞} (hKMT : BoundedIsotropicKMT d C)
    (hσ : 0 < σ) (hR : 0 < R) (hb : 0 < b) (hx : 0 ≤ x)
    (hmean : (∫ y, y ∂truncatedEndpointLaw ν m R) = 0)
    (hcov : ∀ i j : Fin d,
      cov[fun y : Space d => y i, fun y : Space d => y j; truncatedEndpointLaw ν m R] =
        if i = j then σ ^ 2 * m else 0)
    (hconcat : γ (blockDiscrepancy start (fun i => i * m) K a) ≤ ε) :
    ∃ w : BrownianCleanerCoupling.{0} law start,
      w.σ = σ ∧ Measurable w.W ∧
      w.μ (w.bad (K * m)
        (fun _ => a + (C * R * (1 + Real.log (K + 1 : ℕ) + x) + R + σ * b))) ≤
        ε + (ENNReal.ofReal (Real.exp (-x)) + (K : ℝ≥0∞) * ν (pathExcursion m R) +
          (K : ℝ≥0∞) * ENNReal.ofReal (2 * (d : ℝ) * (m + 1 : ℕ) *
            Real.exp (-((b / d) ^ 2 / (2 * m))))) := by
  let J := fun U : ℕ → Path d => blockJoin start (fun i => i * m) U K
  have hJ : Measurable J := measurable_blockJoin start _ K
  let F := fun z : Path d × (ℕ → Path d) => (z.1, J z.2)
  have hF : Measurable F := measurable_fst.prodMk (hJ.comp measurable_snd)
  let κ := γ.map F
  let : IsProbabilityMeasure κ := Measure.isProbabilityMeasure_map hF.aemeasurable
  have hκfst : κ.map Prod.fst = law start := by
    rw [Measure.map_map measurable_fst hF]
    exact hactual
  have hκsnd : κ.map Prod.snd = joinedBlockLaw ν start K m := by
    rw [Measure.map_map measurable_snd hF]
    change γ.map (J ∘ Prod.snd) = (iidPathBlocks ν).map J
    rw [← Measure.map_map hJ measurable_snd, hblocks]
  have herr : κ (pathCouplingBad (K * m) (fun _ => a)) ≤ ε := by
    rw [Measure.map_apply hF (measurableSet_pathCouplingBad _ _)]
    exact hconcat
  obtain ⟨q, hqσ, hqW, hq⟩ := independentBlocks_brownian_of_kmt hd hKMT ν hzero start
    hK hm hσ hR hb hx hmean hcov
  obtain ⟨w, hwσ, hwW, hw⟩ := q.transfer hqW κ hκfst hκsnd (K * m) (fun _ => a)
    (fun _ => C * R * (1 + Real.log (K + 1 : ℕ) + x) + R + σ * b)
  exact ⟨w, hwσ.trans hqσ, hwW, hw.trans (add_le_add herr hq)⟩

theorem truncatedEndpointLaw_freeze {d : ℕ} (ν : Measure (Path d)) (m : ℕ) (R : ℝ) :
    truncatedEndpointLaw (ν.map (freezePath m)) m R = truncatedEndpointLaw ν m R := by
  unfold truncatedEndpointLaw
  rw [Measure.map_map (measurable_truncatedEndpoint m R) (measurable_freezePath m)]
  congr 1
  funext w
  simp only [Function.comp_apply, truncatedEndpoint, freezePath, min_self]

theorem pathExcursion_freeze {d : ℕ} (ν : Measure (Path d)) (m : ℕ) (R : ℝ) :
    (ν.map (freezePath m)) (pathExcursion m R) = ν (pathExcursion m R) := by
  rw [Measure.map_apply (measurable_freezePath m) (measurableSet_pathExcursion m R)]
  congr 1
  ext w
  change (∃ s ≤ m, R < ‖w (min s m)‖) ↔ ∃ s ≤ m, R < ‖w s‖
  exact exists_congr fun s => and_congr_right fun hs => by rw [min_eq_left hs]

/-- Actual-model finite-block Brownian coupling. The only induction
assumptions are H1(<H) and the corrected density H2(<H). Every nonzero
split uses a suffix shorter than H. Its covariance and centering conditions
are proved above; only the scalar identity fixing the chosen σ is supplied.

The block-excursion term is deliberately not replaced by an unproved
stretched-log bound. This is the exact place Section 4.2 must be inserted.
-/
theorem UnitPoissonCountLaw.brownianCoupling_of_h1Below_h2Below_kmt
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config)
    {p : H2DensityParameters} {η : ℝ} (hp : H2ConcatenationConditions d p η)
    {C : ℝ} (hKMT : BoundedIsotropicKMT d C) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ H : ℕ in atTop,
      RadialH1Below (poissonGreedyLaw μ config) H → H2DensityBelow μ config p H →
      ∀ (K m : ℕ), 0 < K → p.cutoff ≤ m → K * m = H →
      ∀ (start : Space d) (i₀ : Fin d) (σ R b x : ℝ),
      0 < σ → 0 < R → 0 < b → 0 ≤ x →
      σ ^ 2 * m = ∫ y, (y i₀) ^ 2 ∂truncatedEndpointLaw (poissonGreedyLaw μ config 0) m R →
      ∃ w : BrownianCleanerCoupling.{0} (poissonGreedyLaw μ config) start,
        w.σ = σ ∧ Measurable w.W ∧
        w.μ (w.bad H (fun _ =>
          (K : ℝ) * (32 * A * (Real.log (H : ℝ) ^ 2 + 2) * (H : ℝ) ^ p.exponent) +
          (C * R * (1 + Real.log (K + 1 : ℕ) + x) + R + σ * b))) ≤
          (K : ℝ≥0∞) * ENNReal.ofReal
            (7 * Real.exp (-p.concatenationRate * Real.log (H : ℝ) ^ 2)) +
          (ENNReal.ofReal (Real.exp (-x)) +
            (K : ℝ≥0∞) * poissonGreedyLaw μ config 0 (pathExcursion m R) +
            (K : ℝ≥0∞) * ENNReal.ofReal (2 * (d : ℝ) * (m + 1 : ℕ) *
              Real.exp (-((b / d) ^ 2 / (2 * m))))) := by
  obtain ⟨A, hA, hevent⟩ := hProcess.multiblock_of_h1Below_h2Below hc hp
  refine ⟨A, hA, ?_⟩
  filter_upwards [hevent] with H hH hH1 hH2 K m hK hmcut heq start i₀ σ R b x hσ hR hb hx hv
  have hd : 0 < d := by have := hp.dimension; omega
  have hm : 0 < m := hp.cutoff_pos.trans_le hmcut
  have hroom : ∀ i < K, 1 ≤ i * m → p.cutoff ≤ H - i * m := by
    intro i hi _
    have h := Nat.mul_le_mul_right m (show i + 1 ≤ K by omega)
    rw [Nat.add_mul, one_mul, heq] at h
    omega
  obtain ⟨hlaw, herror⟩ := hH hH1 hH2 start (fun i => i * m) K
    (fun _ _ h => Nat.mul_le_mul_right m h) (by simp) hK heq hroom
  let γ := Demon.cleanerBlockCoupling μ config univ start (fun i => i * m)
  let := hlaw.probability
  let ν := (poissonGreedyLaw μ config 0).map (freezePath m)
  let := hProcess.greedyLaw_isProbabilityMeasure 0
  let : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (measurable_freezePath m).aemeasurable
  have hzero : ∀ᵐ w ∂ν, w 0 = 0 := by
    apply (ae_map_iff (measurable_freezePath m).aemeasurable
      (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)).mpr
    simpa only [freezePath, zero_min] using hProcess.greedyLaw_starts_ae 0
  have hblocks : γ.map Prod.snd = iidPathBlocks ν := by
    simpa only [noiseWindowLength_regular, iidPathBlocks] using hlaw.blocks_law
  obtain ⟨hmean, hcov⟩ := hProcess.truncatedEndpoint_mean_covariance hd m hR.le i₀
  have htrunc : truncatedEndpointLaw ν m R =
      truncatedEndpointLaw (poissonGreedyLaw μ config 0) m R := truncatedEndpointLaw_freeze _ m R
  have hcov' : ∀ i j : Fin d,
      cov[fun y : Space d => y i, fun y : Space d => y j; truncatedEndpointLaw ν m R] =
        if i = j then σ ^ 2 * m else 0 := by
    intro i j
    rw [htrunc, hcov, hv]
  have hc' : γ (blockDiscrepancy start (fun i => i * m) K
      ((K : ℝ) * (32 * A * (Real.log (H : ℝ) ^ 2 + 2) * (H : ℝ) ^ p.exponent))) ≤
      (K : ℝ≥0∞) * ENNReal.ofReal
        (7 * Real.exp (-p.concatenationRate * Real.log (H : ℝ) ^ 2)) := by
    apply (measure_mono ?_).trans herror
    rintro q ⟨t, ht, hdist⟩
    exact ⟨t, by simpa only [heq] using ht, hdist.le⟩
  obtain ⟨w, hwσ, hwW, hw⟩ := brownianCoupling_of_blockConcatenation hd ν hzero start γ
    hlaw.actual_law hblocks hK hm hKMT hσ hR hb hx (by rwa [htrunc]) hcov' hc'
  refine ⟨w, hwσ, hwW, ?_⟩
  simpa only [heq, ν, pathExcursion_freeze] using hw

/-- The four deterministic contributions to the finite-block error:
concatenation, KMT, cleaner oscillation, and Brownian oscillation. -/
def blockBrownianError (p : H2DensityParameters) (A C σ R b x : ℝ) (H K : ℕ) : ℝ :=
  (K : ℝ) * (32 * A * (Real.log (H : ℝ) ^ 2 + 2) * (H : ℝ) ^ p.exponent) +
    (C * R * (1 + Real.log (K + 1 : ℕ) + x) + R + σ * b)

/-- The four exceptional-event costs. The cleaner excursion remains an
actual probability, not a hidden hypothesis that it has already been bounded. -/
def blockBrownianFailure {d : ℕ} (ν : Measure (Path d)) (p : H2DensityParameters)
    (H K m : ℕ) (R b x : ℝ) : ℝ≥0∞ :=
  (K : ℝ≥0∞) * ENNReal.ofReal (7 * Real.exp (-p.concatenationRate * Real.log (H : ℝ) ^ 2)) +
    (ENNReal.ofReal (Real.exp (-x)) + (K : ℝ≥0∞) * ν (pathExcursion m R) +
      (K : ℝ≥0∞) * ENNReal.ofReal (2 * (d : ℝ) * (m + 1 : ℕ) *
        Real.exp (-((b / d) ^ 2 / (2 * m)))))

/-- Existential version with no additional centering, covariance, or
nondegeneracy hypotheses. The truncation radius and positive diffusivity
are constructed from the Poisson model. This does not control their size
uniformly in the horizon, so it is not yet `BrownianCleanerEstimate`. -/
theorem UnitPoissonCountLaw.exists_brownianCoupling_of_h1Below_h2Below_kmt
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config)
    {p : H2DensityParameters} {η : ℝ} (hp : H2ConcatenationConditions d p η)
    {C : ℝ} (hKMT : BoundedIsotropicKMT d C) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ H : ℕ in atTop,
      RadialH1Below (poissonGreedyLaw μ config) H → H2DensityBelow μ config p H →
      ∀ (K m : ℕ), 0 < K → p.cutoff ≤ m → K * m = H →
      ∀ (start : Space d) (i₀ : Fin d) (b x : ℝ), 0 < b → 0 ≤ x →
      ∃ (R : ℝ) (w : BrownianCleanerCoupling.{0} (poissonGreedyLaw μ config) start),
        0 < R ∧
        w.σ ^ 2 * m = ∫ y, (y i₀) ^ 2 ∂truncatedEndpointLaw (poissonGreedyLaw μ config 0) m R ∧
        Measurable w.W ∧
        w.μ (w.bad H (fun _ => blockBrownianError p A C w.σ R b x H K)) ≤
          blockBrownianFailure (poissonGreedyLaw μ config 0) p H K m R b x := by
  obtain ⟨A, hA, hevent⟩ := hProcess.brownianCoupling_of_h1Below_h2Below_kmt hc hp hKMT
  refine ⟨A, hA, ?_⟩
  filter_upwards [hevent] with H hH hH1 hH2 K m hK hmcut heq start i₀ b x hb hx
  have hd : 0 < d := by have := hp.dimension; omega
  have hm : 0 < m := hp.cutoff_pos.trans_le hmcut
  obtain ⟨R, hR, hv⟩ := hProcess.exists_positive_truncated_secondMoment hd hm i₀
  obtain ⟨σ, hσ, hσv⟩ := exists_truncatedBlock_normalization _ m hm i₀ hv
  obtain ⟨w, hwσ, hwW, hw⟩ := hH hH1 hH2 K m hK hmcut heq start i₀ σ R b x hσ hR hb hx hσv
  refine ⟨R, w, hR, by rwa [hwσ], hwW, ?_⟩
  simpa only [blockBrownianError, blockBrownianFailure, hwσ] using hw

end Capacity
