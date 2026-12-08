import Capacity.TruncatedIsotropicMoments
import Capacity.Section4Moments928
import Capacity.Section4Bernstein928

/-! The truncation and block interpolation steps in Once, Lemma 4.5.
Radial truncation preserves centering and decreases each coordinate's
second moment. All path excursions are retained as exceptional events. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory Set Metric
open scoped Classical ENNReal RealInnerProductSpace

namespace Capacity.Draft928

theorem truncateVector_coordinate_sq_le {d : ℕ} (R : ℝ)
    (y : Space d) (i : Fin d) : (truncateVector R y i) ^ 2 ≤ (y i) ^ 2 := by
  unfold truncateVector
  split_ifs with h
  · exact le_rfl
  · simpa using sq_nonneg (y i)

/-- Radial truncation decreases the second moment in every coordinate. -/
theorem truncatedEndpoint_secondMoment_le {d : ℕ} (ν : Measure (Path d))
    [IsProbabilityMeasure ν] (m : ℕ) (R : ℝ) (i : Fin d)
    (hsecond : Integrable (fun w : Path d => (w m i) ^ 2) ν) :
    (∫ y, (y i) ^ 2 ∂truncatedEndpointLaw ν m R) ≤
      ∫ w : Path d, (w m i) ^ 2 ∂ν := by
  have htr : Integrable (fun w : Path d => (truncatedEndpoint m R w i) ^ 2) ν := by
    apply hsecond.mono' (((EuclideanSpace.proj i).continuous.measurable.comp
      (measurable_truncatedEndpoint m R)).pow_const 2).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro w
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact truncateVector_coordinate_sq_le R (w m) i
  rw [truncatedEndpointLaw, integral_map (measurable_truncatedEndpoint m R).aemeasurable
    (show AEStronglyMeasurable (fun y : Space d => (y i) ^ 2)
      (ν.map (truncatedEndpoint m R)) by fun_prop)]
  exact integral_mono htr hsecond (fun w => truncateVector_coordinate_sq_le R (w m) i)

/-- The coordinate form of the cleaner's truncated vector centering. -/
theorem UnitPoissonCountLaw.truncatedEndpoint_coordinate_mean_zero928
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (m : ℕ) {R : ℝ} (hR : 0 ≤ R) (i : Fin d) :
    (∫ y, y i ∂truncatedEndpointLaw (poissonGreedyLaw μ config 0) m R) = 0 := by
  let := hProcess.greedyLaw_isProbabilityMeasure 0
  have hInt : Integrable (fun y : Space d => y)
      (truncatedEndpointLaw (poissonGreedyLaw μ config 0) m R) :=
    (MemLp.of_bound (p := (1 : ℝ≥0∞)) (by fun_prop) R
      (truncatedEndpointLaw_bounded _ m hR)).integrable le_rfl
  change (∫ y, (EuclideanSpace.proj i) y
    ∂truncatedEndpointLaw (poissonGreedyLaw μ config 0) m R) = 0
  rw [(EuclideanSpace.proj i).integral_comp_comm hInt,
    (hProcess.truncatedEndpoint_mean_covariance hd m hR i).1, map_zero]

/-- Actual cleaner coordinate second moments are integrable before truncation. -/
theorem UnitPoissonCountLaw.cleaner_coordinate_second_integrable928
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config)
    (hd : 0 < d) (m : ℕ) (hm : 0 < m) (i : Fin d) :
    Integrable (fun w : Path d => (w m i) ^ 2) (poissonGreedyLaw μ config 0) := by
  have hInt := UnitPoissonCountLaw.cleaner_second_displacement_integrable
    hProcess hc hd 0 m hm
  apply hInt.mono' (((EuclideanSpace.proj i).continuous.measurable.comp
    (measurable_pi_apply m)).pow_const 2).aestronglyMeasurable
  filter_upwards [hProcess.greedyLaw_starts_ae (0 : Space d)] with w hw
  rw [hw, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hcoord : |w m i| ≤ ‖w m‖ := PiLp.norm_apply_le (w m) i
  simpa only [EuclideanSpace.coe_proj, Function.comp_apply, sq_abs] using
    pow_le_pow_left₀ (abs_nonneg (w m i)) hcoord 2

/-- The independent truncated block coordinates satisfy the maximal
Bernstein bound with the untruncated coordinate variance as an upper bound. -/
theorem iid_truncated_coordinate_maximal_bernstein928
    {d : ℕ} (ν : Measure (Path d)) [IsProbabilityMeasure ν]
    (K m : ℕ) {R v x : ℝ} (hR : 0 < R) (hv : 0 ≤ v) (hx : 0 < x)
    (i : Fin d)
    (hmean : (∫ y, y i ∂truncatedEndpointLaw ν m R) = 0)
    (hsecond : Integrable (fun w : Path d => (w m i) ^ 2) ν)
    (hvariance : (∫ w : Path d, (w m i) ^ 2 ∂ν) ≤ v) :
    (iidPathBlocks ν).real
      {U | ∃ k ≤ K, x ≤ |∑ j ∈ Finset.range k, truncatedEndpoint m R (U j) i|} ≤
      2 * (K + 1 : ℕ) * Real.exp (-x ^ 2 / (4 * ((K : ℝ) * v + R * x))) := by
  let F : Path d → ℝ := fun w => truncatedEndpoint m R w i
  have hF : Measurable F := (EuclideanSpace.proj i).continuous.measurable.comp
    (measurable_truncatedEndpoint m R)
  have hX : ∀ j : ℕ, Measurable (fun U : ℕ → Path d => F (U j)) :=
    fun j => hF.comp (measurable_pi_apply j)
  have hind : iIndepFun (fun j (U : ℕ → Path d) => F (U j)) (iidPathBlocks ν) :=
    iIndepFun_infinitePi (X := fun _ => F) (fun _ => hF)
  have hmom (j p : ℕ) :
      (∫ U : ℕ → Path d, F (U j) ^ p ∂iidPathBlocks ν) =
        ∫ y : Space d, (y i) ^ p ∂truncatedEndpointLaw ν m R := by
    calc
      _ = ∫ w : Path d, F w ^ p ∂ν :=
        (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) j).hasLaw.integral_comp
          (hF.pow_const p).aestronglyMeasurable
      _ = _ := (integral_map (measurable_truncatedEndpoint m R).aemeasurable
        (show AEStronglyMeasurable (fun y : Space d => (y i) ^ p)
          (truncatedEndpointLaw ν m R) by fun_prop)).symm
  apply measure_max_abs_partialSum_ge_le_bernstein K hX hind
  · intro j _
    apply Filter.Eventually.of_forall
    intro U
    exact (PiLp.norm_apply_le (truncatedEndpoint m R (U j)) i).trans
      (norm_truncateVector_le hR.le _)
  · intro j _
    simpa only [pow_one, hmean] using hmom j 1
  · exact hR
  · positivity
  · exact hx
  · calc
      _ = (K : ℝ) * (∫ y : Space d, (y i) ^ 2 ∂truncatedEndpointLaw ν m R) := by
        simp only [hmom, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (K : ℝ) * v := mul_le_mul_of_nonneg_left
        ((truncatedEndpoint_secondMoment_le ν m R i hsecond).trans hvariance)
        (Nat.cast_nonneg K)

/-- Coordinate control implies a norm bound with a fixed dimensional cost. -/
theorem norm_le_dim_mul_of_coordinates928 {d : ℕ} (hd : 0 < d)
    (y : Space d) {x : ℝ} (hx : 0 ≤ x) (hcoord : ∀ i, |y i| ≤ x) :
    ‖y‖ ≤ (d : ℝ) * x := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : ‖y‖ ^ 2 ≤ (d : ℝ) * x ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      ∑ i : Fin d, (y i) ^ 2 ≤ ∑ _i : Fin d, x ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (y i)) (hcoord i) 2
      _ = _ := by simp
  have hs' : (d : ℝ) * x ^ 2 ≤ ((d : ℝ) * x) ^ 2 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ (d : ℝ) - 1) (sq_nonneg ((d : ℝ) * x))]
  exact (sq_le_sq₀ (norm_nonneg y) (mul_nonneg (Nat.cast_nonneg d) hx)).mp (hs.trans hs')

/-- Endpoint partial sums and the unfinished block control the joined path. -/
theorem blockJoin_range_le_of_truncated_coordinates928
    {d : ℕ} (hd : 0 < d) {K m : ℕ} (hK : 0 < K)
    {U : ℕ → Path d} (hzero : ∀ j, U j 0 = 0)
    {R x : ℝ} (hx : 0 ≤ x)
    (hblocks : U ∉ blocksExcursion K m R)
    (hsums : ∀ i : Fin d, ∀ k ≤ K,
      |∑ j ∈ Finset.range k, truncatedEndpoint m R (U j) i| ≤ x) :
    ∀ t ≤ K * m, ‖blockJoin 0 (fun j => j * m) U K t‖ ≤ (d : ℝ) * x + R := by
  intro t ht
  obtain ⟨k, hk, hkt, htk⟩ := exists_block_at (cut := fun j => j * m) (by simp) hK ht
  have hgood : ∀ j < K, ∀ s ≤ m, ‖U j s‖ ≤ R := by
    intro j hj s hs
    exact le_of_not_gt (fun h => hblocks ⟨j, hj, s, hs, h⟩)
  have hend : ∀ j < K, truncatedEndpoint m R (U j) = U j m := by
    intro j hj
    exact if_pos (hgood j hj m le_rfl)
  have hnorm : ‖∑ j ∈ Finset.range k, U j m‖ ≤ (d : ℝ) * x := by
    apply norm_le_dim_mul_of_coordinates928 hd _ hx
    intro i
    have hs := hsums i k (by omega)
    convert hs using 2
    simp only [WithLp.ofLp_sum, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hend j ((Finset.mem_range.mp hj).trans hk)]
  rw [blockJoin_eq_partial_sum 0
    (fun _ _ h => Nat.mul_le_mul_right m h) hzero hk hkt htk]
  simp only [zero_add, noiseWindowLength_regular]
  exact (norm_add_le _ _).trans (add_le_add hnorm
    (hgood k hk (t - k * m) (by rw [Nat.add_mul, one_mul] at htk; omega)))

/-- The full independent-block path estimate: coordinate concentration
and within-block excursions are charged separately. -/
theorem iid_blocks_range_le_bernstein928
    {d : ℕ} (hd : 0 < d) (ν : Measure (Path d)) [IsProbabilityMeasure ν]
    (K m : ℕ) (hK : 0 < K) (hzero : ∀ᵐ w ∂ν, w 0 = 0)
    {R v x : ℝ} (hR : 0 < R) (hv : 0 ≤ v) (hx : 0 < x)
    (hmean : ∀ i : Fin d, (∫ y, y i ∂truncatedEndpointLaw ν m R) = 0)
    (hsecond : ∀ i : Fin d, Integrable (fun w : Path d => (w m i) ^ 2) ν)
    (hvariance : ∀ i : Fin d, (∫ w : Path d, (w m i) ^ 2 ∂ν) ≤ v) :
    (iidPathBlocks ν).real
      {U | ∃ t ≤ K * m, (d : ℝ) * x + R < ‖blockJoin 0 (fun j => j * m) U K t‖} ≤
      (iidPathBlocks ν).real (blocksExcursion K m R) +
        2 * (d : ℝ) * (K + 1 : ℕ) *
          Real.exp (-x ^ 2 / (4 * ((K : ℝ) * v + R * x))) := by
  let E : Fin d → Set (ℕ → Path d) := fun i =>
    {U | ∃ k ≤ K, x ≤ |∑ j ∈ Finset.range k, truncatedEndpoint m R (U j) i|}
  have hsub :
      {U | ∃ t ≤ K * m, (d : ℝ) * x + R < ‖blockJoin 0 (fun j => j * m) U K t‖}
        ≤ᵐ[iidPathBlocks ν] (blocksExcursion K m R ∪ ⋃ i, E i : Set (ℕ → Path d)) := by
    filter_upwards [iidPathBlocks_start_zero ν hzero] with U hU hfar
    by_contra hout
    have hb : U ∉ blocksExcursion K m R := fun h => hout (Or.inl h)
    have hs : ∀ i : Fin d, ∀ k ≤ K,
        |∑ j ∈ Finset.range k, truncatedEndpoint m R (U j) i| ≤ x := by
      intro i k hk
      by_contra h
      exact hout (Or.inr (mem_iUnion.mpr ⟨i, k, hk, (lt_of_not_ge h).le⟩))
    obtain ⟨t, ht, hfar⟩ := hfar
    exact not_lt_of_ge (blockJoin_range_le_of_truncated_coordinates928 hd hK hU hx.le hb hs t ht) hfar
  have hmono := ENNReal.toReal_mono
    (measure_ne_top (iidPathBlocks ν) (blocksExcursion K m R ∪ ⋃ i, E i))
    (measure_mono_ae hsub)
  apply hmono.trans ((measureReal_union_le _ _).trans ?_)
  apply add_le_add le_rfl
  apply (measureReal_iUnion_fintype_le E).trans
  calc
    ∑ i : Fin d, (iidPathBlocks ν).real (E i) ≤
        ∑ _i : Fin d, 2 * (K + 1 : ℕ) *
          Real.exp (-x ^ 2 / (4 * ((K : ℝ) * v + R * x))) := by
      apply Finset.sum_le_sum
      intro i _
      exact iid_truncated_coordinate_maximal_bernstein928 ν K m hR hv hx i
        (hmean i) (hsecond i) (hvariance i)
    _ = _ := by simp; ring

/-- The block-excursion union bound in real-valued probability form. -/
theorem iid_blocks_excursion_real_le928 {d : ℕ}
    (ν : Measure (Path d)) [IsProbabilityMeasure ν] (K m : ℕ) (R : ℝ) :
    (iidPathBlocks ν).real (blocksExcursion K m R) ≤
      (K : ℝ) * ν.real (pathExcursion m R) := by
  have h := ENNReal.toReal_mono (by finiteness)
    (iidPathBlocks_excursion_le ν K m R)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, measureReal_def] using h

/-- Transfer the independent-block range estimate to any coupling with the
actual path. The concatenation event is needed only through `H`, even when
the final independent block extends past that time. -/
theorem range_probability_of_block_coupling928
    {d : ℕ} (hd : 0 < d) (law ν : Measure (Path d))
    [IsProbabilityMeasure ν]
    (γ : Measure (Path d × (ℕ → Path d))) [IsProbabilityMeasure γ]
    (hactual : γ.map Prod.fst = law) (hblocks : γ.map Prod.snd = iidPathBlocks ν)
    (H K m : ℕ) (hK : 0 < K) (hH : H ≤ K * m)
    (hzero : ∀ᵐ w ∂ν, w 0 = 0) {a R v x : ℝ}
    (hR : 0 < R) (hv : 0 ≤ v) (hx : 0 < x)
    (hmean : ∀ i : Fin d, (∫ y, y i ∂truncatedEndpointLaw ν m R) = 0)
    (hsecond : ∀ i : Fin d, Integrable (fun w : Path d => (w m i) ^ 2) ν)
    (hvariance : ∀ i : Fin d, (∫ w : Path d, (w m i) ^ 2 ∂ν) ≤ v) :
    law.real (pathExcursion H (a + (d : ℝ) * x + R)) ≤
      γ.real {p | ∃ t ≤ H, a < dist (p.1 t) (blockJoin 0 (fun j => j * m) p.2 K t)} +
        (K : ℝ) * ν.real (pathExcursion m R) +
        2 * (d : ℝ) * (K + 1 : ℕ) *
          Real.exp (-x ^ 2 / (4 * ((K : ℝ) * v + R * x))) := by
  let E : Set (ℕ → Path d) :=
    {U | ∃ t ≤ K * m, (d : ℝ) * x + R < ‖blockJoin 0 (fun j => j * m) U K t‖}
  have hE : MeasurableSet E := by
    exact (measurableSet_pathExcursion (K * m) ((d : ℝ) * x + R)).preimage
      (measurable_blockJoin 0 (fun j => j * m) K)
  let D : Set (Path d × (ℕ → Path d)) :=
    {p | ∃ t ≤ H, a < dist (p.1 t) (blockJoin 0 (fun j => j * m) p.2 K t)}
  have hsub : Prod.fst ⁻¹' pathExcursion H (a + (d : ℝ) * x + R) ⊆
      D ∪ Prod.snd ⁻¹' E := by
    rintro p ⟨t, ht, hfar⟩
    by_cases hD : p ∈ D
    · exact Or.inl hD
    · apply Or.inr
      refine ⟨t, ht.trans hH, ?_⟩
      have hdist : dist (p.1 t) (blockJoin 0 (fun j => j * m) p.2 K t) ≤ a :=
        le_of_not_gt (fun h => hD ⟨t, ht, h⟩)
      have htri := dist_triangle (p.1 t) (blockJoin 0 (fun j => j * m) p.2 K t) 0
      simp only [dist_zero_right] at htri
      linarith
  have hmono := (measureReal_mono (μ := γ) hsub).trans (measureReal_union_le _ _)
  rw [← map_measureReal_apply measurable_fst (measurableSet_pathExcursion H _), hactual,
    ← map_measureReal_apply measurable_snd hE, hblocks] at hmono
  have hjoined := iid_blocks_range_le_bernstein928 hd ν K m hK hzero hR hv hx
    hmean hsecond hvariance
  have hexc := iid_blocks_excursion_real_le928 ν K m R
  change law.real (pathExcursion H (a + (d : ℝ) * x + R)) ≤ γ.real D + _ + _
  linarith

end Capacity.Draft928
