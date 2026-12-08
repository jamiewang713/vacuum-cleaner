import Capacity.IndependentBlockTruncation
import Capacity.CouplingExtension
import Capacity.BrownianIntegerOscillation
import Capacity.BrownianCouplingTransfer

/-! From a KMT coupling of truncated independent endpoints to a coupling
of their entire concatenated paths. The intermediate space is constructed,
truncation is removed on the block excursion event, and Brownian oscillations
are bounded from the Gaussian law. The excursion probability remains the
actual probability under the single-block law, rather than an extra estimate.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Metric
open scoped Classical ENNReal NNReal

namespace Capacity

def joinedBlockLaw {d : ℕ} (ν : Measure (Path d)) (start : Space d) (K m : ℕ) :
    Measure (Path d) := (iidPathBlocks ν).map (fun U => blockJoin start (fun i => i * m) U K)

def brownianBlocksExcursion {d : ℕ} {Ω : Type*} (B : ℝ≥0 → Ω → Space d)
    (K m : ℕ) (b : ℝ) : Set Ω :=
  {ω | ∃ i < K, ∃ s : ℕ, s ≤ m ∧ b < ‖B ((i * m : ℕ) + s) ω - B (i * m) ω‖}

theorem measurableSet_brownianBlocksExcursion {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {B : ℝ≥0 → Ω → Space d}
    (hBm : ∀ t, Measurable (B t)) (K m : ℕ) (b : ℝ) :
    MeasurableSet (brownianBlocksExcursion B K m b) := by
  unfold brownianBlocksExcursion
  simp only [Set.ofPred_exists, Set.ofPred_and]
  apply MeasurableSet.iUnion
  intro i
  apply (by simp : MeasurableSet {ω : Ω | i < K}).inter
  apply MeasurableSet.iUnion
  intro s
  exact (by simp : MeasurableSet {ω : Ω | s ≤ m}).inter
    (measurableSet_lt measurable_const ((hBm _).sub (hBm _)).norm)

theorem StandardBrownianMotion.blocks_excursion_le {d : ℕ} (hd : 0 < d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → Space d} (hB : StandardBrownianMotion B P)
    (K : ℕ) {m : ℕ} (hm : 0 < m) {b : ℝ} (hb : 0 < b) :
    P (brownianBlocksExcursion B K m b) ≤
      (K : ℝ≥0∞) * ENNReal.ofReal (2 * (d : ℝ) * (m + 1 : ℕ) *
        Real.exp (-((b / d) ^ 2 / (2 * m)))) := by
  let E := fun i => {ω | ∃ s : ℕ, s ≤ m ∧ b < ‖B ((i * m : ℕ) + s) ω - B (i * m) ω‖}
  have heq : brownianBlocksExcursion B K m b = ⋃ i ∈ Finset.range K, E i := by
    ext ω
    simp [brownianBlocksExcursion, E]
  rw [heq]
  apply (measure_biUnion_finset_le _ _).trans
  calc
    _ ≤ ∑ _i ∈ Finset.range K, ENNReal.ofReal (2 * (d : ℝ) * (m + 1 : ℕ) *
        Real.exp (-((b / d) ^ 2 / (2 * m)))) := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [E, Nat.cast_add, Nat.cast_mul] using hB.integer_increment_tail hd (i * m) hm hb
    _ = _ := by simp

theorem EndpointGaussianCoupling.measurableSet_bad {d : ℕ} {ν : Measure (Space d)}
    (q : EndpointGaussianCoupling ν) (K m : ℕ) (σ e : ℝ) :
    MeasurableSet (q.bad K m σ e) := by
  unfold EndpointGaussianCoupling.bad
  simp only [Set.ofPred_exists, Set.ofPred_and]
  apply MeasurableSet.iUnion
  intro i
  exact (by simp : MeasurableSet {ω : q.Ω | i ≤ K}).inter
    (measurableSet_lt measurable_const
      ((Finset.measurable_sum _ (fun j _ => (measurable_pi_apply j).comp q.measurable_X)).dist
        ((q.brownian.measurable _).const_smul σ)))

/-- Precise finite-block version of the interpolation step (4.5)--(4.6).
All probabilities are unconditional; no independence of exceptional events
is claimed or needed. -/
theorem independentBlocks_brownian_of_endpointCoupling {d : ℕ} (hd : 0 < d)
    (ν : Measure (Path d)) [IsProbabilityMeasure ν]
    (hzero : ∀ᵐ w ∂ν, w 0 = 0) (start : Space d)
    {K m : ℕ} (hK : 0 < K) (hm : 0 < m) {σ R b e : ℝ}
    (hσ : 0 < σ) (hb : 0 < b)
    (q : EndpointGaussianCoupling (truncatedEndpointLaw ν m R)) :
    ∃ w : BrownianCleanerCoupling.{0} (fun z => joinedBlockLaw ν z K m) start,
      w.σ = σ ∧ Measurable w.W ∧
      w.μ (w.bad (K * m) (fun _ => e + R + σ * b)) ≤
        q.μ (q.bad K m σ e) + (K : ℝ≥0∞) * ν (pathExcursion m R) +
          (K : ℝ≥0∞) * ENNReal.ofReal (2 * (d : ℝ) * (m + 1 : ℕ) *
            Real.exp (-((b / d) ^ 2 / (2 * m)))) := by
  let := q.probability
  let Q := iidPathBlocks ν
  let F := truncatedEndpoints (d := d) m R
  have hF : Measurable F := measurable_truncatedEndpoints m R
  let γ := Q.map (fun U => (U, F U))
  have hγm : Measurable (fun U : ℕ → Path d => (U, F U)) := measurable_id.prodMk hF
  let : IsProbabilityMeasure γ := Measure.isProbabilityMeasure_map hγm.aemeasurable
  have hγfst : γ.map Prod.fst = Q := by
    rw [Measure.map_map measurable_fst hγm]
    exact Measure.map_id
  have hγsnd : γ.map Prod.snd = Measure.infinitePi (fun _ : ℕ => truncatedEndpointLaw ν m R) := by
    rw [Measure.map_map measurable_snd hγm]
    exact (truncatedEndpoints_law ν m R).map_eq
  let P := couplingExtension γ q.μ q.X q.measurable_X
  have hfst : HasLaw Prod.fst q.μ P := couplingExtension_fst γ q.μ q.X q.measurable_X
  have hjoint : HasLaw (fun a : q.Ω × (ℕ → Path d) => (a.2, q.X a.1)) γ P :=
    couplingExtension_joint γ q.μ q.X q.measurable_X (q.endpoints_law.map_eq.trans hγsnd.symm)
  have hU : HasLaw (Prod.snd : q.Ω × (ℕ → Path d) → (ℕ → Path d)) Q P :=
    (show HasLaw Prod.fst Q γ from ⟨measurable_fst.aemeasurable, hγfst⟩).fun_comp hjoint
  have hgraph : ∀ᵐ z ∂γ, F z.1 = z.2 := by
    apply (ae_map_iff hγm.aemeasurable (measurableSet_eq_fun (hF.comp measurable_fst) measurable_snd)).mpr
    exact Filter.Eventually.of_forall (fun _ => rfl)
  have hequal : ∀ᵐ a ∂P, F a.2 = q.X a.1 :=
    (hjoint.measurePreserving
      (measurable_snd.prodMk (q.measurable_X.comp measurable_fst))).quasiMeasurePreserving.ae hgraph
  have hzeros : ∀ᵐ a ∂P, ∀ i, a.2 i 0 = 0 :=
    (hU.measurePreserving measurable_snd).quasiMeasurePreserving.ae (iidPathBlocks_start_zero ν hzero)
  let J := fun U : ℕ → Path d => blockJoin start (fun i => i * m) U K
  have hJ : Measurable J := measurable_blockJoin start _ K
  have hW : HasLaw (fun a : q.Ω × (ℕ → Path d) => J a.2) (joinedBlockLaw ν start K m) P :=
    (show HasLaw J (joinedBlockLaw ν start K m) Q from ⟨hJ.aemeasurable, rfl⟩).fun_comp hU
  let w := (q.brownian.pullback measurable_fst hfst).toCleanerCoupling
    (law := fun z => joinedBlockLaw ν z K m) (start := start) hW hσ
  refine ⟨w, rfl, hJ.comp measurable_snd, ?_⟩
  have hsub : w.bad (K * m) (fun _ => e + R + σ * b) ≤ᵐ[P]
      (Prod.fst ⁻¹' q.bad K m σ e ∪ Prod.snd ⁻¹' blocksExcursion K m R ∪
        Prod.fst ⁻¹' brownianBlocksExcursion q.B K m b : Set (q.Ω × (ℕ → Path d))) := by
    filter_upwards [hequal, hzeros] with a ha hz
    rintro ⟨t, ht, he⟩
    by_cases hbad : a.1 ∈ q.bad K m σ e
    · exact Or.inl (Or.inl hbad)
    by_cases hblock : a.2 ∈ blocksExcursion K m R
    · exact Or.inl (Or.inr hblock)
    by_cases hbm : a.1 ∈ brownianBlocksExcursion q.B K m b
    · exact Or.inr hbm
    exfalso
    have hclose := blockJoin_dist_le_of_endpoints
      (start := start) (cut := fun i => i * m) (fun _ _ h => Nat.mul_le_mul_right m h) (by simp)
      hK hz (X := q.X a.1) (Z := fun s => start + σ • q.B s a.1)
      (e := e) (r := R) (q := σ * b) ?_ ?_ ?_ ?_ ht
    · exact (not_lt_of_ge hclose) he
    · intro i hi
      rw [← ha]
      have hir : ‖a.2 i m‖ ≤ R := le_of_not_gt (fun h => hblock ⟨i, hi, m, le_rfl, h⟩)
      simp only [F, truncatedEndpoints, truncatedEndpoint, truncateVector, if_pos hir,
        noiseWindowLength_regular]
    · intro i hi
      have hh : dist (∑ j ∈ Finset.range i, q.X a.1 j) (σ • q.B (i * m) a.1) ≤ e :=
        le_of_not_gt (fun h => hbad ⟨i, hi.le, h⟩)
      simpa only [dist_add_left, Nat.cast_mul] using hh
    · intro i hi s hs
      rw [noiseWindowLength_regular] at hs
      exact le_of_not_gt (fun h => hblock ⟨i, hi, s, hs, h⟩)
    · intro i hi s hs
      rw [noiseWindowLength_regular] at hs
      have hh : ‖q.B ((i * m : ℕ) + s) a.1 - q.B (i * m) a.1‖ ≤ b :=
        le_of_not_gt (fun h => hbm ⟨i, hi, s, hs, h⟩)
      rw [dist_add_left, dist_comm, dist_eq_norm, ← smul_sub, norm_smul,
        Real.norm_eq_abs, abs_of_pos hσ]
      simpa only [Nat.cast_add, Nat.cast_mul] using mul_le_mul_of_nonneg_left hh hσ.le
  have h₁ := hfst.measure_eq (q.measurableSet_bad K m σ e)
  have h₂ := hU.measure_eq (measurableSet_blocksExcursion K m R)
  have h₃ := hfst.measure_eq (measurableSet_brownianBlocksExcursion q.brownian.measurable K m b)
  apply (measure_mono_ae hsub).trans
  apply (measure_union_le _ _).trans
  exact add_le_add ((measure_union_le _ _).trans
    (add_le_add h₁.le (h₂.le.trans (iidPathBlocks_excursion_le ν K m R))))
      (h₃.le.trans (q.brownian.blocks_excursion_le hd K hm hb))

/-- The only external probabilistic theorem is the bounded KMT input.
The two displayed moment identities are its explicit, checkable hypotheses
for the truncated single-block endpoint distribution. -/
theorem independentBlocks_brownian_of_kmt {d : ℕ} (hd : 0 < d)
    {C : ℝ} (hKMT : BoundedIsotropicKMT d C)
    (ν : Measure (Path d)) [IsProbabilityMeasure ν]
    (hzero : ∀ᵐ w ∂ν, w 0 = 0) (start : Space d)
    {K m : ℕ} (hK : 0 < K) (hm : 0 < m) {σ R b x : ℝ}
    (hσ : 0 < σ) (hR : 0 < R) (hb : 0 < b) (hx : 0 ≤ x)
    (hmean : (∫ y, y ∂truncatedEndpointLaw ν m R) = 0)
    (hcov : ∀ i j : Fin d,
      cov[fun y : Space d => y i, fun y : Space d => y j; truncatedEndpointLaw ν m R] =
        if i = j then σ ^ 2 * m else 0) :
    ∃ w : BrownianCleanerCoupling.{0} (fun z => joinedBlockLaw ν z K m) start,
      w.σ = σ ∧ Measurable w.W ∧
      w.μ (w.bad (K * m) (fun _ => C * R * (1 + Real.log (K + 1 : ℕ) + x) + R + σ * b)) ≤
        ENNReal.ofReal (Real.exp (-x)) + (K : ℝ≥0∞) * ν (pathExcursion m R) +
          (K : ℝ≥0∞) * ENNReal.ofReal (2 * (d : ℝ) * (m + 1 : ℕ) *
            Real.exp (-((b / d) ^ 2 / (2 * m)))) := by
  obtain ⟨q, hq⟩ := hKMT.2 (truncatedEndpointLaw ν m R) K m σ R x hK hm hσ hR hx
    (truncatedEndpointLaw_bounded ν m hR.le) hmean hcov
  obtain ⟨w, hσw, hW, hw⟩ := independentBlocks_brownian_of_endpointCoupling hd ν hzero start hK hm hσ hb
    (e := C * R * (1 + Real.log (K + 1 : ℕ) + x)) q
  exact ⟨w, hσw, hW, hw.trans (add_le_add (add_le_add hq le_rfl) le_rfl)⟩

end Capacity
