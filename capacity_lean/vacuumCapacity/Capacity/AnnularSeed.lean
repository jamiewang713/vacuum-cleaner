import Capacity.FirstInwardJump
import Capacity.SymmetricEndpointTail

/-! Assembly of the initial reference scores and their finite-coupling
transfer. The radius cap is paid for by comparisonBad, exactly once. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal RealInnerProductSpace

namespace Capacity

def seedScoreEvent {d : ℕ} (e start : Space d) (ρ δ b : ℝ)
    (F : Set (Space d)) (n : ℕ) : Set (Path d) :=
  {v | v 1 - start ∈ firstInwardJumpEvent e start ρ δ F ∧
    referenceAfterFirst v ∈ inwardPartialSumEvent (innerSL ℝ e) n b}

theorem measurableSet_seedScoreEvent {d : ℕ} (e start : Space d) (ρ δ b : ℝ)
    {F : Set (Space d)} (hF : MeasurableSet F) (n : ℕ) :
    MeasurableSet (seedScoreEvent e start ρ δ b F n) :=
  ((measurableSet_firstInwardJumpEvent e start ρ δ hF).preimage
    ((measurable_pi_apply 1).sub measurable_const)).inter
      ((measurableSet_inwardPartialSumEvent (innerSL ℝ e) n b).preimage
        measurable_referenceAfterFirst)

theorem UnitPoissonCountLaw.seedScoreEvent_lower {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 4 ≤ d)
    {e : Space d} (he : ‖e‖ = 1) (start : Space d)
    {ρ : ℝ} (hρ : 0 < ρ) (hvol : volume (ball (0 : Space d) ρ) = d)
    {F : Set (Space d)} (hF : MeasurableSet F) (hvF : volume F ≤ (1 / 4 : ℝ≥0∞))
    {n : ℕ} (hn : 0 < n) :
    ENNReal.ofReal (1 / 8 : ℝ) * (ENNReal.ofReal (1 / 536 : ℝ) / n) ≤
      iidReferencePathLaw (poissonFirstJumpLaw μ config) start (n + 1)
        (seedScoreEvent e start ρ (ρ / (16 * (d : ℝ) ^ 2))
          (Real.sqrt ((n : ℝ) * poissonDirectionalMoment μ config e 2 / 2)) F n) := by
  have := hProcess.firstJumpLaw_probability
  have hi := iidReferencePathLaw_first_inward_lower (poissonFirstJumpLaw μ config)
    start (innerSL ℝ e) hn
    (Real.sqrt_nonneg ((n : ℝ) * poissonDirectionalMoment μ config e 2 / 2))
    (measurableSet_firstInwardJumpEvent e start ρ (ρ / (16 * (d : ℝ) ^ 2)) hF)
  apply le_trans _ hi
  exact mul_le_mul' (hProcess.firstInwardJump_lower hd he start hρ hvol hF hvF)
    (ENNReal.div_le_div_right (hProcess.reference_endpoint_lower hd he hn) _)

theorem iidReferencePathLaw_initial_ae {d : ℕ} (ν : Measure (Space d))
    [IsProbabilityMeasure ν] (start : Space d) (n : ℕ) :
    ∀ᵐ v ∂iidReferencePathLaw ν start n, v 0 = start := by
  rw [iidReferencePathLaw_eq_product_map]
  apply (ae_map_iff (measurable_finiteIncrementPath start n).aemeasurable
    (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)).mpr
  apply Filter.Eventually.of_forall
  intro x
  simp [finiteIncrementPath, finitePartialSum]

/-- General finite transfer with a deterministic radius-capped implication.
The cap is already charged by the original-model comparison error. -/
theorem UnitPoissonCountLaw.capped_reference_event_lower {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (start : Space d) (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    {A S : Set (Path d)} (hA : MeasurableSet A) (hS : MeasurableSet S)
    (hprefix : ∀ v, freezePath n v ∈ S ↔ v ∈ S)
    (htransfer : ∀ v, v 0 = start → v ∈ cappedPath n ρ → v ∈ A → v ∈ S) :
    iidReferencePathLaw (poissonFirstJumpLaw μ config) start n A - finiteComparisonError d n ρ ≤
      poissonGreedyLaw μ config start S := by
  have := hProcess.firstJumpLaw_probability
  obtain ⟨γ, hprob, ha, hr, he⟩ := hProcess.exists_finite_reference_coupling hd start n hρ
  have hz : ∀ᵐ p ∂γ, p.2 0 = start := by
    apply (ae_map_iff measurable_snd.aemeasurable
      (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)).mp
    rw [hr]
    exact iidReferencePathLaw_initial_ae _ start n
  have hAeq : γ (Prod.snd ⁻¹' A) = iidReferencePathLaw (poissonFirstJumpLaw μ config) start n A := by
    rw [← hr, Measure.map_apply measurable_snd hA]
  have hSeq : γ (Prod.fst ⁻¹' S) = poissonGreedyLaw μ config start S := by
    rw [← Measure.map_apply measurable_fst hS, ha, Measure.map_apply (measurable_freezePath n) hS]
    congr 1
    ext v
    exact hprefix v
  have hsub : (Prod.snd ⁻¹' A : Set (Path d × Path d)) ≤ᵐ[γ]
      (Prod.fst ⁻¹' S ∪ comparisonBad n ρ : Set (Path d × Path d)) := by
    filter_upwards [hz] with p hp0
    intro hp
    by_cases hb : p ∈ comparisonBad n ρ
    · exact Or.inr hb
    left
    have hagree (k : ℕ) (hk : k ≤ n) : p.1 k = p.2 k :=
      not_not.mp (fun h => hb (Or.inl ⟨k, hk, h⟩))
    have hcap : p.2 ∈ cappedPath n ρ := by
      intro k hk
      exact le_of_lt (lt_of_not_ge (fun h =>
        hb ((comparisonBad_reference_iff n ρ p).mpr (Or.inr ⟨k, hk, h⟩))))
    have hvS := htransfer p.2 hp0 hcap hp
    have hfrozen : freezePath n p.1 = freezePath n p.2 := by
      funext k
      exact hagree (min k n) (min_le_right _ _)
    exact (hprefix p.1).mp (hfrozen ▸ (hprefix p.2).mpr hvS)
  apply tsub_le_iff_right.mpr
  rw [← hAeq]
  exact (measure_mono_ae hsub).trans ((measure_union_le _ _).trans
    (by rw [hSeq]; exact add_le_add le_rfl he))

theorem cappedPath_displacement {d n : ℕ} {ρ : ℝ} {v : Path d} {start : Space d}
    (h0 : v 0 = start) (hcap : v ∈ cappedPath n ρ) :
    ∀ k ≤ n, ‖v k - start‖ ≤ (k : ℝ) * ρ := by
  intro k hk
  induction k with
  | zero => simp [h0]
  | succ k ih =>
      have hstep := hcap k (by omega)
      have hp := ih (by omega)
      have ht := dist_triangle (v (k + 1)) (v k) start
      rw [dist_comm (v (k + 1)) (v k)] at ht
      simp only [dist_eq_norm] at hstep ht
      push_cast
      linarith

theorem seedScoreEvent_geometry {d n : ℕ} {e start : Space d} {L ρ δ h b : ℝ}
    (hρ : 0 ≤ ρ) (hδ : 0 < δ) (hh : 0 ≤ h) (hhL : h < L) (hb : 2 * h ≤ b)
    (halign : start = (-‖start‖) • e) (hzlo : L / 2 ≤ ‖start‖) (hzhi : ‖start‖ ≤ L)
    (hcurve : ((n + 1 : ℕ) : ℝ) ^ 2 * ρ ^ 2 ≤ L * δ / 4)
    {F : Set (Space d)} {v : Path d} (h0 : v 0 = start)
    (hcap : v ∈ cappedPath (n + 1) ρ) (hs : v ∈ seedScoreEvent e start ρ δ b F n) :
    v ∈ annularSeedCandidate L F (n + 1) h := by
  have hL : 0 < L := hh.trans_lt hhL
  have hfirst : δ ≤ ⟪e, v 1 - start⟫ := hs.1.1
  have hscore (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n + 1) : δ ≤ ⟪e, v k - start⟫ := by
    have ht := hs.2.1 (k - 1) (by omega)
    change 0 ≤ ⟪e, v (k - 1 + 1) - v 1⟫ at ht
    rw [Nat.sub_add_cancel hk] at ht
    have hid : v k - start = (v k - v 1) + (v 1 - start) := by abel
    rw [hid, inner_add_right]
    linarith
  have hfinal : δ + 2 * h ≤ ⟪e, v (n + 1) - start⟫ := by
    have ht := hs.2.2
    change b ≤ ⟪e, v (n + 1) - v 1⟫ at ht
    have hid : v (n + 1) - start = (v (n + 1) - v 1) + (v 1 - start) := by abel
    rw [hid, inner_add_right]
    linarith
  have hnorm (k : ℕ) (hk : k ≤ n + 1) : ‖v k - start‖ ^ 2 ≤ L * δ / 4 := by
    have hd := cappedPath_displacement h0 hcap k hk
    have hkR : (k : ℝ) ≤ n + 1 := by exact_mod_cast hk
    have hN : ‖v k - start‖ ≤ (n + 1 : ℝ) * ρ :=
      hd.trans (mul_le_mul_of_nonneg_right hkR hρ)
    have ht := pow_le_pow_left₀ (norm_nonneg _) hN 2
    push_cast at hcurve
    nlinarith
  have hexpand (k : ℕ) : ‖v k‖ ^ 2 = ‖start‖ ^ 2 -
      2 * ‖start‖ * ⟪e, v k - start⟫ + ‖v k - start‖ ^ 2 := by
    have hin : ⟪start, v k - start⟫ = -‖start‖ * ⟪e, v k - start⟫ := by
      nth_rw 1 [halign]
      rw [real_inner_smul_left]
    have ht := norm_add_sq_real start (v k - start)
    have hid : start + (v k - start) = v k := by abel
    rw [hid, hin] at ht
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · intro k hk hkn
    have hsco := hscore k hk hkn
    have hmul := mul_le_mul_of_nonneg_left hsco (norm_nonneg start)
    have hn := hnorm k hkn
    have he := hexpand k
    have hlδ : 0 < L * δ := mul_pos hL hδ
    have hzδ := mul_le_mul_of_nonneg_right hzlo hδ.le
    have hv : ‖v k‖ < L := by nlinarith [norm_nonneg (v k)]
    simpa only [mem_ball, dist_zero_right] using hv
  · simpa only [add_sub_cancel] using hs.1.2.2
  · have hmul := mul_le_mul_of_nonneg_left hfinal (norm_nonneg start)
    have hzδ := mul_le_mul_of_nonneg_right hzlo (show 0 ≤ δ + 2 * h by linarith)
    have hn := hnorm (n + 1) le_rfl
    have he := hexpand (n + 1)
    have hlδ : 0 < L * δ := mul_pos hL hδ
    have hv : ‖v (n + 1)‖ < L - h := by nlinarith [norm_nonneg (v (n + 1))]
    simpa only [mem_ball, dist_zero_right] using hv

/-- The finite initial entrance bound with its geometric conditions exposed.
The only stochastic premise is the original Poisson count specification.
Neither a Brownian nor a concatenation hypothesis is used. -/
theorem UnitPoissonCountLaw.annular_seed_lower_of_geometry {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 4 ≤ d)
    {e start : Space d} (he : ‖e‖ = 1) (halign : start = (-‖start‖) • e)
    {n : ℕ} (hn : 0 < n) {L ρ h : ℝ} (hρ : 0 < ρ)
    (hvol : volume (ball (0 : Space d) ρ) = d)
    (hzlo : L / 2 ≤ ‖start‖) (hzhi : ‖start‖ ≤ L) (hh : 0 ≤ h) (hhL : h < L)
    (hb : 2 * h ≤ Real.sqrt ((n : ℝ) * poissonDirectionalMoment μ config e 2 / 2))
    (hcurve : ((n + 1 : ℕ) : ℝ) ^ 2 * ρ ^ 2 ≤ L * (ρ / (16 * (d : ℝ) ^ 2)) / 4)
    {F : Set (Space d)} (hF : MeasurableSet F) (hvF : volume F ≤ (1 / 4 : ℝ≥0∞)) :
    ENNReal.ofReal (1 / 8 : ℝ) * (ENNReal.ofReal (1 / 536 : ℝ) / n) -
      (n : ℝ≥0∞) * referenceSmallSetError d ρ - finiteComparisonError d (n + 1) ρ ≤
        poissonGreedyLaw μ config start (annularRung L F (n + 1) h) := by
  have := hProcess.firstJumpLaw_probability
  let ν := iidReferencePathLaw (poissonFirstJumpLaw μ config) start (n + 1)
  let B := seedScoreEvent e start ρ (ρ / (16 * (d : ℝ) ^ 2))
    (Real.sqrt ((n : ℝ) * poissonDirectionalMoment μ config e 2 / 2)) F n
  let J := referenceLaterVisit F (n + 1)
  have hB : MeasurableSet B := measurableSet_seedScoreEvent e start ρ _ _ hF n
  have hJ : MeasurableSet J := measurableSet_referenceLaterVisit hF (n + 1)
  have hbad : ν J ≤ (n : ℝ≥0∞) * referenceSmallSetError d ρ := by
    simpa only [Nat.add_sub_cancel] using
      hProcess.reference_later_visit_le (by omega) start (n + 1) hρ hF hvF
  have hremove : ν B - (n : ℝ≥0∞) * referenceSmallSetError d ρ ≤ ν (B \ J) := by
    apply tsub_le_iff_right.mpr
    have hsub : B ⊆ (B \ J) ∪ J := by
      intro v hv
      by_cases hj : v ∈ J
      · exact Or.inr hj
      · exact Or.inl ⟨hv, hj⟩
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl hbad))
  have hgood := hProcess.seedScoreEvent_lower hd he start hρ hvol hF hvF hn
  have htrans := hProcess.capped_reference_event_lower (by omega) start (n + 1) hρ
    (hB.diff hJ) (measurableSet_annularRung L hF (n + 1) h)
    (freezePath_mem_annularRung_iff L F (n + 1) h) (fun v h0 hcap hv => by
      have hc := seedScoreEvent_geometry hρ.le (by positivity : 0 < ρ / (16 * (d : ℝ) ^ 2))
        hh hhL hb halign hzlo hzhi hcurve h0 hcap hv.1
      refine ⟨?_, hc.2.2⟩
      intro k hk hkn
      refine ⟨hc.1 k hk hkn, ?_⟩
      by_cases hk1 : k = 1
      · simpa only [hk1] using hc.2.1
      · exact fun hkF => hv.2 ⟨k, by omega, hkn, hkF⟩)
  exact (tsub_le_tsub_right ((tsub_le_tsub_right hgood _).trans hremove) _).trans htrans

/-- At the comparison radius of volume d, the directional second moment
is bounded by rho squared. The normalizing radius is constructed, not assumed. -/
theorem UnitPoissonCountLaw.directional_second_le_comparison_radius {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 2 ≤ d)
    {e : Space d} (he : ‖e‖ = 1) {ρ : ℝ} (_hρ : 0 < ρ)
    (hvol : volume (ball (0 : Space d) ρ) = d) :
    poissonDirectionalMoment μ config e 2 ≤ ρ ^ 2 := by
  obtain ⟨r0, hr0, hv⟩ := exists_ball_radius_of_volume (by omega : 0 < d) (M := 1) zero_lt_one
  rw [ENNReal.ofReal_one] at hv
  have hr0ρ : r0 ≤ ρ := by
    by_contra h
    have hballs : volume (ball (0 : Space d) ρ) ≤ volume (ball (0 : Space d) r0) :=
      measure_mono (ball_subset_ball (le_of_not_ge h))
    rw [hv, hvol] at hballs
    have ht := ENNReal.toReal_mono ENNReal.one_ne_top hballs
    simp only [ENNReal.toReal_natCast, ENNReal.toReal_one] at ht
    have hdr : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hupper := hProcess.firstJump_norm_moment_upper (by omega) hr0 hv hd
  rw [← hProcess.firstJump_directional_second_moment hd he] at hupper
  have hA := (hProcess.firstJump_directional_second_pos hd he).le
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hmult := mul_le_mul_of_nonneg_right hdR hA
  have hrad := pow_le_pow_left₀ hr0.le hr0ρ 2
  nlinarith

/-- The complete finite initial entrance estimate, before the asymptotic
choice N=d^12 and absorption of beta and Gamma. All geometric hypotheses
are the concrete ones in the manuscript; no access or moment premise remains. -/
theorem UnitPoissonCountLaw.annular_seed_finite_lower {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 4 ≤ d)
    {e start : Space d} (he : ‖e‖ = 1) (halign : start = (-‖start‖) • e)
    {n : ℕ} (hn : 0 < n) {L ρ : ℝ} (hρ : 0 < ρ)
    (hvol : volume (ball (0 : Space d) ρ) = d)
    (hzlo : L / 2 ≤ ‖start‖) (hzhi : ‖start‖ ≤ L)
    (hlarge : 64 * (d : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * ρ ≤ L)
    {F : Set (Space d)} (hF : MeasurableSet F) (hvF : volume F ≤ (1 / 4 : ℝ≥0∞)) :
    ENNReal.ofReal (1 / 8 : ℝ) * (ENNReal.ofReal (1 / 536 : ℝ) / n) -
      (n : ℝ≥0∞) * referenceSmallSetError d ρ - finiteComparisonError d (n + 1) ρ ≤
        poissonGreedyLaw μ config start (annularRung L F (n + 1)
          (Real.sqrt ((n : ℝ) * poissonDirectionalMoment μ config e 2 / 2) / 2)) := by
  let b := Real.sqrt ((n : ℝ) * poissonDirectionalMoment μ config e 2 / 2)
  have hdR : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hdim : 0 < (d : ℝ) := by linarith
  have hA := (hProcess.firstJump_directional_second_pos (by omega) he).le
  have hArad := hProcess.directional_second_le_comparison_radius (by omega) he hρ hvol
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hb2 : b ^ 2 = (n : ℝ) * poissonDirectionalMoment μ config e 2 / 2 := Real.sq_sqrt (by positivity)
  have hnum : (n : ℝ) + 1 ≤ (d : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 := by
    have h1 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    have h2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    exact h1.trans (le_mul_of_one_le_left (sq_nonneg _) h2)
  have hbig : 2 * ((n : ℝ) + 1) * ρ ≤ L := by
    have hc : 2 * ((n : ℝ) + 1) ≤ 64 * (d : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 := by nlinarith
    have ht := mul_le_mul_of_nonneg_right hc hρ.le
    push_cast at hlarge
    exact ht.trans hlarge
  have hhN : b / 2 ≤ ((n : ℝ) + 1) * ρ := by
    have ht := mul_le_mul_of_nonneg_left hArad (by positivity : (0 : ℝ) ≤ n)
    have hs := mul_nonneg (show 0 ≤ ((n : ℝ) + 1) ^ 2 - n by nlinarith) (sq_nonneg ρ)
    have hNρ : 0 < ((n : ℝ) + 1) * ρ := by positivity
    nlinarith
  have hhL : b / 2 < L := by
    have hNρ : 0 < ((n : ℝ) + 1) * ρ := by positivity
    linarith
  have hcurve : ((n + 1 : ℕ) : ℝ) ^ 2 * ρ ^ 2 ≤ L * (ρ / (16 * (d : ℝ) ^ 2)) / 4 := by
    have ht := mul_le_mul_of_nonneg_right hlarge hρ.le
    have ht' : ((n + 1 : ℕ) : ℝ) ^ 2 * ρ ^ 2 ≤ L * ρ / (64 * (d : ℝ) ^ 2) := by
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith
    convert ht' using 1
    field_simp
    ring
  exact hProcess.annular_seed_lower_of_geometry hd he halign hn hρ hvol hzlo hzhi
    (by positivity) hhL (by dsimp [b]; linarith) hcurve hF hvF

theorem seed_numerical_factor {n : ℕ} (hn : 0 < n) :
    ENNReal.ofReal (1 / (5000 * ((n + 1 : ℕ) : ℝ))) ≤
      ENNReal.ofReal (1 / 8 : ℝ) * (ENNReal.ofReal (1 / 536 : ℝ) / n) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hdiv : ENNReal.ofReal ((1 / 536 : ℝ) / (n : ℝ)) =
      ENNReal.ofReal (1 / 536 : ℝ) / n := by
    rw [ENNReal.ofReal_div_of_pos hnR, ENNReal.ofReal_natCast]
  rw [← hdiv, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 8)]
  apply ENNReal.ofReal_le_ofReal
  rw [show (1 / 8 : ℝ) * ((1 / 536 : ℝ) / (n : ℝ)) = 1 / (4288 * (n : ℝ)) by ring]
  apply one_div_le_one_div_of_le (by positivity)
  push_cast
  linarith

/-- The manuscript's stated finite seed bound, with N=n+1 and
h=sqrt(n*variance/8). The error terms beta and Gamma are the derived ones. -/
theorem UnitPoissonCountLaw.annular_seed_manuscript_bound {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 4 ≤ d)
    {e start : Space d} (he : ‖e‖ = 1) (halign : start = (-‖start‖) • e)
    {n : ℕ} (hn : 0 < n) {L ρ : ℝ} (hρ : 0 < ρ)
    (hvol : volume (ball (0 : Space d) ρ) = d)
    (hzlo : L / 2 ≤ ‖start‖) (hzhi : ‖start‖ ≤ L)
    (hlarge : 64 * (d : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * ρ ≤ L)
    {F : Set (Space d)} (hF : MeasurableSet F) (hvF : volume F ≤ (1 / 4 : ℝ≥0∞)) :
    ENNReal.ofReal (1 / (5000 * ((n + 1 : ℕ) : ℝ))) -
      ((n + 1 : ℕ) : ℝ≥0∞) * referenceSmallSetError d ρ - finiteComparisonError d (n + 1) ρ ≤
        poissonGreedyLaw μ config start (annularRung L F (n + 1)
          (Real.sqrt ((n : ℝ) * poissonDirectionalMoment μ config e 2 / 8))) := by
  have h := hProcess.annular_seed_finite_lower hd he halign hn hρ hvol hzlo hzhi hlarge hF hvF
  have hdepth : Real.sqrt ((n : ℝ) * poissonDirectionalMoment μ config e 2 / 2) / 2 =
      Real.sqrt ((n : ℝ) * poissonDirectionalMoment μ config e 2 / 8) := by
    rw [show (n : ℝ) * poissonDirectionalMoment μ config e 2 / 8 =
      ((n : ℝ) * poissonDirectionalMoment μ config e 2 / 2) / 4 by ring,
      Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  rw [hdepth] at h
  apply le_trans _ h
  apply tsub_le_tsub_right
  exact tsub_le_tsub (seed_numerical_factor hn)
    (mul_le_mul' (by exact_mod_cast Nat.le_succ n) le_rfl)

def inwardUnitVector {d : ℕ} (z : Space d) : Space d := -(‖z‖⁻¹ • z)

theorem inwardUnitVector_norm {d : ℕ} {z : Space d} (hz : z ≠ 0) :
    ‖inwardUnitVector z‖ = 1 := by
  simp [inwardUnitVector, norm_smul, hz]

theorem inwardUnitVector_align {d : ℕ} {z : Space d} (hz : z ≠ 0) :
    z = (-‖z‖) • inwardUnitVector z := by
  simp [inwardUnitVector, smul_smul, hz]

/-- Original-model finite seed with the inward direction chosen explicitly.
There is no alignment, moment, access, Brownian, or restart assumption. -/
theorem UnitPoissonCountLaw.annular_initial_block {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 4 ≤ d)
    (start : Space d) {n : ℕ} (hn : 0 < n) {L ρ : ℝ} (hρ : 0 < ρ)
    (hvol : volume (ball (0 : Space d) ρ) = d)
    (hzlo : L / 2 ≤ ‖start‖) (hzhi : ‖start‖ ≤ L)
    (hlarge : 64 * (d : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * ρ ≤ L)
    {F : Set (Space d)} (hF : MeasurableSet F) (hvF : volume F ≤ (1 / 4 : ℝ≥0∞)) :
    ENNReal.ofReal (1 / (5000 * ((n + 1 : ℕ) : ℝ))) -
      ((n + 1 : ℕ) : ℝ≥0∞) * referenceSmallSetError d ρ - finiteComparisonError d (n + 1) ρ ≤
        poissonGreedyLaw μ config start (annularRung L F (n + 1)
          (Real.sqrt ((n : ℝ) * poissonDirectionalMoment μ config (inwardUnitVector start) 2 / 8))) := by
  have hL : 0 < L := (by positivity :
    0 < 64 * (d : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * ρ).trans_le hlarge
  have hz : start ≠ 0 := norm_pos_iff.mp (by linarith : 0 < ‖start‖)
  exact hProcess.annular_seed_manuscript_bound hd (inwardUnitVector_norm hz)
    (inwardUnitVector_align hz) hn hρ hvol hzlo hzhi hlarge hF hvF

end Capacity
